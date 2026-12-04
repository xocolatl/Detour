//! A language server for Detour.
//!
//! So far it provides only semantic tokens: syntax highlighting that comes from the compiler's
//! own classification of the source text, so that the editor never needs a grammar of its own.
//!
//! The server is single-threaded and synchronous. It keeps the full text of every open
//! document, replaced wholesale on each change, and recomputes everything a request needs from
//! that text. Documents are small enough for this to be fast, and it means there is no state to
//! get out of step with the editor.

use std::collections::HashMap;
use std::error::Error;

use detour_syntax::highlight::{Highlight, highlight};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument, Notification as _,
};
use lsp_types::request::{Request as _, SemanticTokensFullRequest};
use lsp_types::{
    DidChangeTextDocumentParams, DidCloseTextDocumentParams, DidOpenTextDocumentParams,
    SemanticToken, SemanticTokenType, SemanticTokens, SemanticTokensFullOptions,
    SemanticTokensLegend, SemanticTokensOptions, SemanticTokensParams, SemanticTokensResult,
    SemanticTokensServerCapabilities, ServerCapabilities, TextDocumentSyncCapability,
    TextDocumentSyncKind,
};

/// The text of each open document, by URI.
type Documents = HashMap<String, String>;

/// What the server tells the client it can do.
///
/// The semantic token legend lists the token types in the order of [`Highlight::ALL`], since
/// [`semantic_tokens`] encodes each token's type as its index in that list.
pub fn capabilities() -> ServerCapabilities {
    ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        semantic_tokens_provider: Some(SemanticTokensServerCapabilities::SemanticTokensOptions(
            SemanticTokensOptions {
                legend: SemanticTokensLegend {
                    token_types: Highlight::ALL.iter().map(|&h| token_type(h)).collect(),
                    token_modifiers: Vec::new(),
                },
                full: Some(SemanticTokensFullOptions::Bool(true)),
                ..Default::default()
            },
        )),
        ..Default::default()
    }
}

/// Serves one client over `connection` until it shuts the server down.
pub fn run(connection: &Connection) -> Result<(), Box<dyn Error + Send + Sync>> {
    // The handshake: wait for the client's `initialize`, answer with our capabilities, and
    // wait for its `initialized`.
    connection.initialize(serde_json::to_value(capabilities())?)?;

    // Requests get a response each; notifications only update the open documents. The server
    // never sends requests of its own, so any responses it receives are ignored.
    let mut documents = Documents::new();
    for message in &connection.receiver {
        match message {
            Message::Request(request) => {
                if connection.handle_shutdown(&request)? {
                    return Ok(());
                }

                connection
                    .sender
                    .send(Message::Response(respond(request, &documents)))?;
            }
            Message::Notification(notification) => update(&mut documents, notification),
            Message::Response(_) => {}
        }
    }

    // The client closed the connection without shutting the server down first.
    Ok(())
}

/// Answers one request from the client.
///
/// A request for a document the server doesn't have gets an empty answer rather than an
/// error, since the client may ask about a file while it is still opening.
fn respond(request: Request, documents: &Documents) -> Response {
    match request.method.as_str() {
        SemanticTokensFullRequest::METHOD => {
            match serde_json::from_value::<SemanticTokensParams>(request.params) {
                Ok(params) => {
                    let data = documents
                        .get(params.text_document.uri.as_str())
                        .map(|text| semantic_tokens(text))
                        .unwrap_or_default();
                    let tokens = SemanticTokens {
                        result_id: None,
                        data,
                    };
                    Response::new_ok(request.id, SemanticTokensResult::Tokens(tokens))
                }
                Err(error) => Response::new_err(
                    request.id,
                    ErrorCode::InvalidParams as i32,
                    error.to_string(),
                ),
            }
        }
        _ => Response::new_err(
            request.id,
            ErrorCode::MethodNotFound as i32,
            format!("unsupported request `{}`", request.method),
        ),
    }
}

/// Keeps `documents` in step with the client's open files.
///
/// Notifications get no response, so one the server can't parse is simply dropped.
fn update(documents: &mut Documents, notification: Notification) {
    let params = notification.params;
    match notification.method.as_str() {
        DidOpenTextDocument::METHOD => {
            if let Ok(p) = serde_json::from_value::<DidOpenTextDocumentParams>(params) {
                documents.insert(
                    p.text_document.uri.as_str().to_owned(),
                    p.text_document.text,
                );
            }
        }
        DidChangeTextDocument::METHOD => {
            // The server asks for full-text sync, so the last change holds the whole document.
            if let Ok(mut p) = serde_json::from_value::<DidChangeTextDocumentParams>(params)
                && let Some(change) = p.content_changes.pop()
            {
                documents.insert(p.text_document.uri.as_str().to_owned(), change.text);
            }
        }
        DidCloseTextDocument::METHOD => {
            if let Ok(p) = serde_json::from_value::<DidCloseTextDocumentParams>(params) {
                documents.remove(p.text_document.uri.as_str());
            }
        }
        _ => {}
    }
}

/// Encodes the highlighted tokens of `text` as LSP semantic tokens.
///
/// The protocol gives each token's position relative to the token before it: a change of line,
/// then a column that is relative to the previous token's column when both are on the same
/// line. Columns and lengths are in UTF-16 code units, the protocol's default encoding. The
/// encoding assumes no token spans lines, which the lexer guarantees.
pub fn semantic_tokens(text: &str) -> Vec<SemanticToken> {
    let mut result = Vec::new();
    let (mut line, mut line_start, mut scanned) = (0, 0, 0);
    let (mut previous_line, mut previous_start) = (0, 0);
    for (span, class) in highlight(text) {
        // Count the line breaks between the last token and this one. The protocol accepts
        // `\n`, `\r\n` and a lone `\r`; for `\r\n` the line is counted at the `\n`.
        for (offset, c) in text[scanned..span.start].char_indices() {
            let at = scanned + offset;
            if c == '\n' || (c == '\r' && text.as_bytes().get(at + 1) != Some(&b'\n')) {
                line += 1;
                line_start = at + 1;
            }
        }
        scanned = span.start;

        let start = utf16_len(&text[line_start..span.start]);
        result.push(SemanticToken {
            delta_line: line - previous_line,
            delta_start: if line == previous_line {
                start - previous_start
            } else {
                start
            },
            length: utf16_len(&text[span]),
            token_type: Highlight::ALL.iter().position(|&h| h == class).unwrap() as u32,
            token_modifiers_bitset: 0,
        });
        (previous_line, previous_start) = (line, start);
    }

    result
}

/// The length of `s` in UTF-16 code units.
fn utf16_len(s: &str) -> u32 {
    s.encode_utf16().count() as u32
}

/// The protocol's standard token type for each highlight class.
fn token_type(class: Highlight) -> SemanticTokenType {
    match class {
        Highlight::Keyword => SemanticTokenType::KEYWORD,
        Highlight::Type => SemanticTokenType::TYPE,
        Highlight::Function => SemanticTokenType::FUNCTION,
        Highlight::Variable => SemanticTokenType::VARIABLE,
        Highlight::Property => SemanticTokenType::PROPERTY,
        Highlight::Number => SemanticTokenType::NUMBER,
        Highlight::String => SemanticTokenType::STRING,
        Highlight::Comment => SemanticTokenType::COMMENT,
        Highlight::Operator => SemanticTokenType::OPERATOR,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (delta line, delta start, length) for each token.
    fn positions(text: &str) -> Vec<(u32, u32, u32)> {
        semantic_tokens(text)
            .into_iter()
            .map(|t| (t.delta_line, t.delta_start, t.length))
            .collect()
    }

    #[test]
    fn positions_are_relative_to_the_previous_token() {
        assert_eq!(positions("var x\n  y"), [(0, 0, 3), (0, 4, 1), (1, 2, 1)]);
    }

    #[test]
    fn columns_count_utf16_code_units() {
        // é is one UTF-16 unit and 😀 is two, so the literal is 5 units long.
        assert_eq!(positions("\"é😀\" x"), [(0, 0, 5), (0, 6, 1)]);
    }

    #[test]
    fn all_line_endings_start_new_lines() {
        assert_eq!(
            positions("a\r\nb\rc\nd"),
            [(0, 0, 1), (1, 0, 1), (1, 0, 1), (1, 0, 1)]
        );
    }
}
