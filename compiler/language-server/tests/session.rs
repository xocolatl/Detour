//! Drives the server through a whole session over an in-memory connection.
//!
//! The server handles messages in the order they arrive, so the replies come back in a
//! predictable order: the diagnostics for a document arrive before the answer to any request
//! sent after opening or changing it.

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

    /// The next message, which must be diagnostics for `uri`.
    fn diagnostics(&self, uri: &str) -> Value {
        match self.0.receiver.recv().unwrap() {
            Message::Notification(n) if n.method == "textDocument/publishDiagnostics" => {
                assert_eq!(n.params["uri"], uri);
                n.params["diagnostics"].clone()
            }
            other => panic!("expected diagnostics, got {other:?}"),
        }
    }
}

#[test]
fn highlights_and_diagnoses_a_document() {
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

    // Opening a correct program publishes an empty list of diagnostics.
    let uri = "file:///hello.detour";
    let hello = "program {const output: WriteStream} [\n    \
                 call write_line{stream: output, line: \"Hello, world!\"};\n];";
    client.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "detour", "version": 1, "text": hello } }),
    );
    assert_eq!(client.diagnostics(uri), json!([]));

    // program, const, and call are keywords (0), WriteStream is a type (1), write_line is a
    // function (2), the parameters are parameters (3), output where it is passed is a variable
    // (4), and the text is a string (6).
    let tokens = client.request(
        2,
        "textDocument/semanticTokens/full",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert_eq!(
        tokens["data"],
        json!([
            0, 0, 7, 0, 0, 0, 9, 5, 0, 0, 0, 6, 6, 3, 0, 0, 8, 11, 1, 0, 1, 4, 4, 0, 0, 0, 5, 10,
            2, 0, 0, 11, 6, 3, 0, 0, 8, 6, 4, 0, 0, 8, 4, 3, 0, 0, 6, 15, 6, 0
        ])
    );

    // A change that breaks the program publishes the checker's error.
    client.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": "program {const output: WriteStream} [ call write_line{stream: output, line: 1}; ];" }]
        }),
    );
    let diagnostics = client.diagnostics(uri);
    assert_eq!(
        diagnostics[0]["message"],
        "`line` takes `Text`, but this argument is `Integer`"
    );
    assert_eq!(
        diagnostics[0]["range"],
        json!({ "start": { "line": 0, "character": 70 }, "end": { "line": 0, "character": 77 } })
    );

    // Closing the document clears its diagnostics.
    client.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": uri } }),
    );
    assert_eq!(client.diagnostics(uri), json!([]));

    client.request(3, "shutdown", Value::Null);
    client.notify("exit", Value::Null);
    server.join().unwrap().unwrap();
}
