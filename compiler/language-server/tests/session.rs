//! Drives the server through a whole session over an in-memory connection.

use std::thread;

use lsp_server::{Connection, Message, Notification, Request, RequestId};
use serde_json::{Value, json};

struct Client(Connection);

impl Client {
    fn request(&self, id: i32, method: &str, params: Value) -> Value {
        let request = Request::new(RequestId::from(id), method.into(), params);
        self.0.sender.send(Message::Request(request)).unwrap();
        match self.0.receiver.recv().unwrap() {
            Message::Response(response) => {
                assert_eq!(response.id, RequestId::from(id));
                response.response_result.unwrap()
            }
            other => panic!("expected a response, got {other:?}"),
        }
    }

    fn notify(&self, method: &str, params: Value) {
        let notification = Notification::new(method.into(), params);
        self.0
            .sender
            .send(Message::Notification(notification))
            .unwrap();
    }
}

#[test]
fn highlights_an_open_document() {
    let (server, client) = Connection::memory();
    let server =
        thread::spawn(move || detour_language_server::run(&server).map_err(|e| e.to_string()));
    let client = Client(client);

    let init = client.request(1, "initialize", json!({ "capabilities": {} }));
    assert_eq!(
        init["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"][0],
        "keyword"
    );
    client.notify("initialized", json!({}));

    let uri = "file:///scratch.detour";
    client.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "detour", "version": 1, "text": "var x := 1;" } }),
    );
    let tokens = client.request(
        2,
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    // var: keyword (0), x: variable (3), := operator (8), 1: number (5).
    assert_eq!(
        tokens["data"],
        json!([0, 0, 3, 0, 0, 0, 4, 1, 3, 0, 0, 2, 2, 8, 0, 0, 3, 1, 5, 0])
    );

    client.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": "-- empty" }]
        }),
    );
    let tokens = client.request(
        3,
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert_eq!(tokens["data"], json!([0, 0, 8, 7, 0]));

    client.request(4, "shutdown", Value::Null);
    client.notify("exit", Value::Null);
    server.join().unwrap().unwrap();
}
