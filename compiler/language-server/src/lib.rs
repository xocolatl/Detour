//! A language server for Detour.
//!
//! It provides three things so far, all straight from the compiler: semantic tokens from the
//! parser, so that the editor never needs a grammar of its own, refined by the checker where
//! only it can tell what a word is; diagnostics from the parser and the checker, which put the
//! compiler's errors in the editor as you type; and the declarations that names refer to, as
//! the checker resolved them, for going to a definition. The compiler's own prelude is checked
//! as a prelude, since it declares the built-ins that a program may not.
//!
//! The server is single-threaded and synchronous. It keeps the full text of every open
//! document, replaced wholesale on each change, and recomputes everything a request needs from
//! that text. Documents are small enough for this to be fast, and it means there is no state to
//! get out of step with the editor. Diagnostics are published whenever a document is opened or
//! changed, and cleared when it is closed.

use std::collections::HashMap;
use std::error::Error;
use std::fs;

use detour_check::{Checked, PRELUDE, PRELUDE_PATH, Source, check, check_prelude};
use detour_syntax::ast::Span;
use detour_syntax::highlight::{Highlight, highlight};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types::notification::{
    DidChangeTextDocument, DidCloseTextDocument, DidOpenTextDocument, Notification as _,
    PublishDiagnostics,
};
use lsp_types::request::{GotoDefinition, Request as _, SemanticTokensFullRequest};
use lsp_types::{
    Diagnostic, DiagnosticSeverity, DidChangeTextDocumentParams, DidCloseTextDocumentParams,
    DidOpenTextDocumentParams, GotoDefinitionParams, GotoDefinitionResponse, Location, OneOf,
    Position, PublishDiagnosticsParams, Range, SemanticToken, SemanticTokenType, SemanticTokens,
    SemanticTokensFullOptions, SemanticTokensLegend, SemanticTokensOptions, SemanticTokensParams,
    SemanticTokensResult, SemanticTokensServerCapabilities, ServerCapabilities,
    TextDocumentSyncCapability, TextDocumentSyncKind, Uri,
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
        definition_provider: Some(OneOf::Left(true)),
        ..Default::default()
    }
}

/// Serves one client over `connection` until it shuts the server down.
pub fn run(connection: &Connection) -> Result<(), Box<dyn Error + Send + Sync>> {
    // The handshake: wait for the client's `initialize`, answer with our capabilities, and
    // wait for its `initialized`.
    connection.initialize(serde_json::to_value(capabilities())?)?;

    // Requests get a response each. Notifications update the open documents, and any document
    // that changed gets fresh diagnostics. The server never sends requests of its own, so any
    // responses it receives are ignored.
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
            Message::Notification(notification) => {
                if let Some(uri) = update(&mut documents, notification) {
                    let text = documents.get(uri.as_str());
                    let params = PublishDiagnosticsParams {
                        diagnostics: text.map(|text| diagnostics(&uri, text)).unwrap_or_default(),
                        uri,
                        version: None,
                    };
                    connection
                        .sender
                        .send(Message::Notification(Notification::new(
                            PublishDiagnostics::METHOD.to_owned(),
                            params,
                        )))?;
                }
            }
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
                        .map(|text| semantic_tokens(&params.text_document.uri, text))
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
        GotoDefinition::METHOD => {
            match serde_json::from_value::<GotoDefinitionParams>(request.params) {
                Ok(params) => {
                    let at = params.text_document_position_params;
                    let found = documents
                        .get(at.text_document.uri.as_str())
                        .and_then(|text| definition(&at.text_document.uri, text, at.position))
                        .map(GotoDefinitionResponse::Scalar);
                    Response::new_ok(request.id, found)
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

/// Keeps `documents` in step with the client's open files, returning the URI of the document
/// whose diagnostics need publishing again, if any.
///
/// Notifications get no response, so one the server can't parse is simply dropped.
fn update(documents: &mut Documents, notification: Notification) -> Option<Uri> {
    let params = notification.params;
    match notification.method.as_str() {
        DidOpenTextDocument::METHOD => {
            let p = serde_json::from_value::<DidOpenTextDocumentParams>(params).ok()?;
            documents.insert(
                p.text_document.uri.as_str().to_owned(),
                p.text_document.text,
            );
            Some(p.text_document.uri)
        }
        DidChangeTextDocument::METHOD => {
            // The server asks for full-text sync, so the last change holds the whole document.
            let mut p = serde_json::from_value::<DidChangeTextDocumentParams>(params).ok()?;
            let change = p.content_changes.pop()?;
            documents.insert(p.text_document.uri.as_str().to_owned(), change.text);
            Some(p.text_document.uri)
        }
        DidCloseTextDocument::METHOD => {
            // Publishing for a closed document clears its diagnostics.
            let p = serde_json::from_value::<DidCloseTextDocumentParams>(params).ok()?;
            documents.remove(p.text_document.uri.as_str());
            Some(p.text_document.uri)
        }
        _ => None,
    }
}

/// The compiler's errors for `text`, the document at `uri`, from the parser and the checker, as
/// LSP diagnostics.
pub fn diagnostics(uri: &Uri, text: &str) -> Vec<Diagnostic> {
    let lines = LineIndex::new(text);
    checked(uri, text)
        .diagnostics
        .into_iter()
        .map(|d| Diagnostic {
            range: Range::new(lines.position(d.span.start), lines.position(d.span.end)),
            severity: Some(DiagnosticSeverity::ERROR),
            source: Some("detour".to_owned()),
            message: d.message,
            ..Default::default()
        })
        .collect()
}

/// `text`, the document at `uri`, checked: as a prelude if it is the compiler's own, and as a
/// program otherwise.
fn checked(uri: &Uri, text: &str) -> Checked {
    if is_prelude(uri) {
        check_prelude(text)
    } else {
        check(text)
    }
}

/// Whether the document at `uri` is the compiler's own prelude. Paths are compared after
/// resolving links and `..`, so any way of naming the file counts; a document that isn't a
/// file on disk, such as one never saved, is not the prelude.
fn is_prelude(uri: &Uri) -> bool {
    let is_file = uri
        .scheme()
        .is_some_and(|scheme| scheme.as_str().eq_ignore_ascii_case("file"));
    let Ok(path) = uri.path().as_estr().decode().into_string() else {
        return false;
    };

    match (fs::canonicalize(&*path), fs::canonicalize(PRELUDE_PATH)) {
        (Ok(document), Ok(prelude)) => is_file && document == prelude,
        _ => false,
    }
}

/// Encodes the highlighted tokens of `text`, the document at `uri`, as LSP semantic tokens.
///
/// The parser can't tell a function's name used as a value from a variable's, so the checker
/// says which names stand for functions.
///
/// The protocol gives each token's position relative to the token before it: a change of line,
/// then a column that is relative to the previous token's column when both are on the same
/// line. A token can't span lines, so a block comment that does is sent as one token for each
/// line it is on.
pub fn semantic_tokens(uri: &Uri, text: &str) -> Vec<SemanticToken> {
    let lines = LineIndex::new(text);
    let checked = checked(uri, text);

    let mut result = Vec::new();
    let mut previous = Position::new(0, 0);
    for (span, class) in highlight(text) {
        let class = match class {
            Highlight::Variable if checked.function(&span).is_some() => Highlight::Function,
            _ => class,
        };
        for piece in lines.split(span) {
            let start = lines.position(piece.start);
            result.push(SemanticToken {
                delta_line: start.line - previous.line,
                delta_start: if start.line == previous.line {
                    start.character - previous.character
                } else {
                    start.character
                },
                length: utf16_len(&text[piece]),
                token_type: Highlight::ALL.iter().position(|&h| h == class).unwrap() as u32,
                token_modifiers_bitset: 0,
            });
            previous = start;
        }
    }

    result
}

/// Where the name at `position` in `text`, the document at `uri`, is declared: the type a type
/// name names, the operator a call calls, or the function a function's name used as a value
/// stands for. Nothing, if the name is none of those, or the checker couldn't resolve it.
pub fn definition(uri: &Uri, text: &str, position: Position) -> Option<Location> {
    // The name the position is in, or just after, as the editor puts it at either end.
    let offset = LineIndex::new(text).offset(position);
    let (span, _) = highlight(text)
        .into_iter()
        .find(|(span, _)| span.start <= offset && offset <= span.end)?;

    let checked = checked(uri, text);
    let declaration = checked
        .resolution(span.start)
        .or_else(|| checked.type_declaration(span.start))
        .or_else(|| checked.function(&span))?;

    // A declaration in the prelude is in the prelude's file, unless that is the document, whose
    // text may not have been saved yet.
    let (uri, text) = match declaration.source {
        Source::Prelude if !is_prelude(uri) => (prelude_uri()?, PRELUDE),
        _ => (uri.clone(), text),
    };
    let start = declaration.position;
    let length = text[start..]
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(text.len() - start);
    let lines = LineIndex::new(text);

    Some(Location {
        uri,
        range: Range::new(lines.position(start), lines.position(start + length)),
    })
}

/// The prelude's file, as a URI.
fn prelude_uri() -> Option<Uri> {
    let path = fs::canonicalize(PRELUDE_PATH).ok()?;
    let mut uri = "file://".to_owned();
    for byte in path.to_str()?.bytes() {
        if byte.is_ascii_alphanumeric() || b"/-._~".contains(&byte) {
            uri.push(byte as char);
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    uri.parse().ok()
}

/// Converts between byte offsets in a text and the protocol's positions: a line number, and a
/// column counted in UTF-16 code units, the protocol's default encoding.
struct LineIndex<'t> {
    text: &'t str,
    /// The byte offset at which each line starts. The protocol counts `\n`, `\r\n` and a lone
    /// `\r` as line breaks; for `\r\n` the new line starts after the `\n`.
    starts: Vec<usize>,
}

impl<'t> LineIndex<'t> {
    fn new(text: &'t str) -> Self {
        let bytes = text.as_bytes();
        let mut starts = vec![0];
        for (at, &byte) in bytes.iter().enumerate() {
            if byte == b'\n' || (byte == b'\r' && bytes.get(at + 1) != Some(&b'\n')) {
                starts.push(at + 1);
            }
        }

        LineIndex { text, starts }
    }

    fn position(&self, offset: usize) -> Position {
        let line = self.line(offset);
        let column = utf16_len(&self.text[self.starts[line]..offset]);

        Position::new(line as u32, column)
    }

    /// The byte offset of `position`. A line past the last is the end of the text, and a
    /// column past the end of its line, or inside a character, is where the line ends or the
    /// character starts.
    fn offset(&self, position: Position) -> usize {
        let Some(&start) = self.starts.get(position.line as usize) else {
            return self.text.len();
        };
        let mut column = 0;
        for (at, c) in self.text[start..].char_indices() {
            if c == '\n' || c == '\r' {
                return start + at;
            }
            column += c.len_utf16() as u32;
            if column > position.character {
                return start + at;
            }
        }
        self.text.len()
    }

    /// The line that the byte at `offset` is on, counting from 0.
    fn line(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset) - 1
    }

    /// The parts of `span` on each line it touches, without the line breaks. Empty parts, such
    /// as a blank line inside a comment, are left out.
    fn split(&self, span: Span) -> Vec<Span> {
        (self.line(span.start)..=self.line(span.end))
            .filter_map(|line| {
                // A line ends where the next one starts, less the line break.
                let end = match self.starts.get(line + 1) {
                    Some(&next) if self.text[..next].ends_with("\r\n") => next - 2,
                    Some(&next) => next - 1,
                    None => self.text.len(),
                };
                let part = self.starts[line].max(span.start)..end.min(span.end);
                (!part.is_empty()).then_some(part)
            })
            .collect()
    }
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
        Highlight::Parameter => SemanticTokenType::PARAMETER,
        Highlight::Variable => SemanticTokenType::VARIABLE,
        Highlight::Number => SemanticTokenType::NUMBER,
        Highlight::String => SemanticTokenType::STRING,
        Highlight::Comment => SemanticTokenType::COMMENT,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (delta line, delta start, length) for each token. Numbers are highlighted wherever they
    /// appear, so they make convenient tokens to position.
    fn positions(text: &str) -> Vec<(u32, u32, u32)> {
        semantic_tokens(&"file:///test.detour".parse().unwrap(), text)
            .into_iter()
            .map(|t| (t.delta_line, t.delta_start, t.length))
            .collect()
    }

    #[test]
    fn positions_are_relative_to_the_previous_token() {
        assert_eq!(positions("1 22\n  3"), [(0, 0, 1), (0, 2, 2), (1, 2, 1)]);
    }

    #[test]
    fn columns_count_utf16_code_units() {
        // é is one UTF-16 unit and 😀 is two, so the literal is 5 units long.
        assert_eq!(positions("\"é😀\" 1"), [(0, 0, 5), (0, 6, 1)]);
    }

    #[test]
    fn a_comment_across_lines_is_a_token_per_line() {
        assert_eq!(
            positions("/* 1\r\n\n 2 */ 3"),
            [(0, 0, 4), (2, 0, 5), (0, 6, 1)]
        );
    }

    #[test]
    fn all_line_endings_start_new_lines() {
        assert_eq!(
            positions("1\r\n2\r3\n4"),
            [(0, 0, 1), (1, 0, 1), (1, 0, 1), (1, 0, 1)]
        );
    }

    #[test]
    fn a_functions_name_used_as_a_value_is_a_function() {
        // The parser takes `area` alone for a variable, as it takes `sizes`; the checker knows
        // better.
        let text = "function area{width: Integer, height: Integer} -> Integer [ width * height ];\n\
                    program {} [ const sizes = Relation{ {width: 2, height: 3} }; \
                    const areas = sizes and area; ];";
        let class = |h: Highlight| Highlight::ALL.iter().position(|&c| c == h).unwrap() as u32;
        let tokens: Vec<(u32, u32)> =
            semantic_tokens(&"file:///test.detour".parse().unwrap(), text)
                .into_iter()
                .map(|t| (t.length, t.token_type))
                .collect();
        // The last three are `sizes`, `and`, and `area`.
        assert_eq!(
            tokens[tokens.len() - 3..],
            [
                (5, class(Highlight::Variable)),
                (3, class(Highlight::Keyword)),
                (4, class(Highlight::Function)),
            ]
        );
    }

    #[test]
    fn diagnostics_come_from_the_checker_and_the_parser() {
        let uri = "file:///test.detour".parse().unwrap();
        let found = diagnostics(&uri, "program {} [\n    call wrïteln{\"x\"};\n    call\n];");
        let [unknown, unfinished] = &found[..] else {
            panic!("expected two diagnostics, got {found:?}");
        };

        // `ï` takes two bytes but one UTF-16 unit, so the name ends in column 16.
        assert_eq!(unknown.message, "there is no procedure named `wrïteln`");
        assert_eq!(
            unknown.range,
            Range::new(Position::new(1, 9), Position::new(1, 16))
        );
        assert_eq!(unknown.severity, Some(DiagnosticSeverity::ERROR));

        assert_eq!(unfinished.message, "expected a procedure name, found `]`");
        assert_eq!(
            unfinished.range,
            Range::new(Position::new(3, 0), Position::new(3, 1))
        );
    }

    #[test]
    fn the_prelude_is_checked_as_a_prelude() {
        // As a program, the prelude would be all built-ins in the wrong place.
        let uri = |path: &str| -> Uri { format!("file://{path}").parse().unwrap() };
        assert!(!diagnostics(&uri("/test.detour"), detour_check::PRELUDE).is_empty());

        // However its path is written: `..` stays in, and an `e` is percent-encoded.
        let prelude = PRELUDE_PATH.replace("prelude.detour", "prelud%65.detour");
        assert!(is_prelude(&uri(&prelude)));
        assert_eq!(diagnostics(&uri(&prelude), detour_check::PRELUDE), []);

        // Only a file can be the prelude.
        let untitled: Uri = "untitled:prelude.detour".parse().unwrap();
        assert!(!is_prelude(&untitled));
    }
    /// Where `definition` goes from the position of `needle`'s `skip`th byte in `text`, the
    /// document at `uri`: the URI, and the text of the range there.
    fn defined(uri: &Uri, text: &str, needle: &str, skip: usize) -> Option<(String, String)> {
        let lines = LineIndex::new(text);
        let at = lines.position(text.find(needle).unwrap() + skip);
        let location = definition(uri, text, at)?;
        let target = if location.uri == *uri { text } else { PRELUDE };
        let target_lines = LineIndex::new(target);
        let range =
            target_lines.offset(location.range.start)..target_lines.offset(location.range.end);
        Some((location.uri.as_str().to_owned(), target[range].to_owned()))
    }

    #[test]
    fn names_go_to_their_declarations() {
        let uri: Uri = "file:///test.detour".parse().unwrap();
        let prelude = prelude_uri().unwrap().as_str().to_owned();
        let text = "program {var exit_code: Integer} [
    call twice{n: 2};
    exit_code := count{halve};
];
procedure twice{n: Integer} [ ];
function halve{n: Integer} -> Integer [ n div 2 ];
";

        // A type, from anywhere in its name or just after it.
        for skip in [0, 3, "Integer".len()] {
            assert_eq!(
                defined(&uri, text, "Integer}", skip),
                Some((prelude.clone(), "Integer".to_owned())),
                "{skip}"
            );
        }

        // A call, in the program, and in the prelude, and a function's name used as a value.
        let own = uri.as_str().to_owned();
        assert_eq!(
            defined(&uri, text, "twice{n: 2}", 1),
            Some((own.clone(), "twice".to_owned()))
        );
        assert_eq!(
            defined(&uri, text, "count{", 0),
            Some((prelude.clone(), "count".to_owned()))
        );
        assert_eq!(
            defined(&uri, text, "halve}", 0),
            Some((own, "halve".to_owned()))
        );

        // Nothing for a keyword, a literal, or a variable.
        assert_eq!(defined(&uri, text, "call", 0), None);
        assert_eq!(defined(&uri, text, "2}", 0), None);
        assert_eq!(defined(&uri, text, "exit_code :=", 0), None);
    }

    #[test]
    fn names_in_the_prelude_go_to_its_own_text() {
        // The prelude's own declarations are in the document, saved or not.
        let uri: Uri = prelude_uri().unwrap();
        let text = format!("{PRELUDE}\nfunction unsaved{{n: Integer}} -> Integer;\n");
        let lines = LineIndex::new(&text);
        let at = lines.position(text.find("n: Integer} -> Integer;").unwrap() + "n: ".len());
        let location = definition(&uri, &text, at).unwrap();
        assert_eq!(location.uri, uri);
        let target = lines.offset(location.range.start)..lines.offset(location.range.end);
        assert_eq!(&text[target.clone()], "Integer");
        assert!(text[..target.start].ends_with("type "));
    }
}
