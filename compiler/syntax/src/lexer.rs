//! Splitting Detour source text into tokens.
//!
//! The lexer never fails. Every character other than whitespace ends up in exactly one token,
//! and a character that can't start any token becomes a token of its own, so that later stages
//! can report it with an accurate position. Comments are kept as tokens because the editor
//! needs to highlight them.
//!
//! No token spans more than one line. Comments and text literals stop at the end of their line
//! even when unterminated, which keeps one bad line from swallowing the rest of the file and
//! lets the language server report positions line by line.
//!
//! Keywords are contextual, so the lexer doesn't recognise them: every name, keyword or not,
//! is a [`TokenKind::Word`]. Words follow Unicode's identifier syntax (UAX #31): a character
//! with the XID_Start property, or `_`, followed by characters with the XID_Continue property.
//! Which words may be names, and how names compare, is up to the parser.

use std::ops::Range;

use unicode_ident::{is_xid_continue, is_xid_start};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    /// A name or a keyword. Detour's keywords are contextual, so the lexer doesn't tell them
    /// apart.
    Word,
    Integer,
    Approximate,
    /// A text literal, including its quotes.
    Text,
    /// A text literal with no closing quote before the end of the line.
    UnterminatedText,
    /// From `--` to the end of the line.
    Comment,
    /// Punctuation or an operator, such as `{`, `:=` or `<>`.
    Symbol,
    /// A character that can't start any token.
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    /// Byte offsets into the source text.
    pub span: Range<usize>,
}

/// Longer symbols come first so that, for example, `:=` isn't read as `:` then `=`.
const SYMBOLS: [&str; 22] = [
    ":=", "->", "<=", ">=", "<>", "{", "}", "[", "]", "(", ")", ",", ";", ":", ".", "=", "<", ">",
    "+", "-", "*", "/",
];

/// Splits `src` into tokens, skipping whitespace.
pub fn lex(src: &str) -> Vec<Token> {
    let mut tokens = Vec::new();
    let mut pos = 0;
    while let Some(c) = src[pos..].chars().next() {
        let start = pos;
        let rest = &src[pos..];

        // The first character decides what kind of token this is. `--` is checked before the
        // symbols, so that it always starts a comment rather than being read as two minuses.
        let kind = if c.is_whitespace() {
            pos += c.len_utf8();
            continue;
        } else if rest.starts_with("--") {
            pos += rest.find(['\n', '\r']).unwrap_or(rest.len());
            TokenKind::Comment
        } else if is_xid_start(c) || c == '_' {
            pos += len_while(rest, is_xid_continue);
            TokenKind::Word
        } else if c.is_ascii_digit() {
            // A point makes a rational only if a digit follows it. Otherwise the point is a
            // separate token, as in `3.x`.
            pos += len_while(rest, |c| c.is_ascii_digit());
            let fraction = src[pos..]
                .strip_prefix('.')
                .map_or(0, |after| len_while(after, |c| c.is_ascii_digit()));
            if fraction > 0 {
                pos += 1 + fraction;
                TokenKind::Approximate
            } else {
                TokenKind::Integer
            }
        } else if c == '"' {
            let (len, closed) = text_len(rest);
            pos += len;
            if closed {
                TokenKind::Text
            } else {
                TokenKind::UnterminatedText
            }
        } else if let Some(symbol) = SYMBOLS.iter().find(|s| rest.starts_with(*s)) {
            pos += symbol.len();
            TokenKind::Symbol
        } else {
            pos += c.len_utf8();
            TokenKind::Unknown
        };

        tokens.push(Token {
            kind,
            span: start..pos,
        });
    }

    tokens
}

/// The length in bytes of the start of `s` whose characters all satisfy `pred`.
fn len_while(s: &str, pred: impl Fn(char) -> bool) -> usize {
    s.find(|c| !pred(c)).unwrap_or(s.len())
}

/// The length of the text literal at the start of `rest`, and whether it has a closing quote.
///
/// `rest` must begin with `"`. A backslash escapes the next character, but not a line break:
/// a literal never runs past the end of its line.
fn text_len(rest: &str) -> (usize, bool) {
    let mut chars = rest.char_indices().skip(1);
    while let Some((i, c)) = chars.next() {
        match c {
            '"' => return (i + 1, true),
            '\n' | '\r' => return (i, false),
            '\\' => {
                if let Some((j, '\n' | '\r')) = chars.next() {
                    return (j, false);
                }
            }
            _ => {}
        }
    }

    // The text ended inside the literal.
    (rest.len(), false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use TokenKind::*;

    fn kinds(src: &str) -> Vec<(TokenKind, &str)> {
        lex(src)
            .into_iter()
            .map(|t| (t.kind, &src[t.span]))
            .collect()
    }

    #[test]
    fn words_numbers_and_symbols() {
        assert_eq!(
            kinds("port := Port{8080};"),
            [
                (Word, "port"),
                (Symbol, ":="),
                (Word, "Port"),
                (Symbol, "{"),
                (Integer, "8080"),
                (Symbol, "}"),
                (Symbol, ";"),
            ]
        );
    }

    #[test]
    fn rationals_need_digits_after_the_point() {
        assert_eq!(kinds("3.0"), [(Approximate, "3.0")]);
        assert_eq!(kinds("3.x"), [(Integer, "3"), (Symbol, "."), (Word, "x")]);
    }

    #[test]
    fn comments_run_to_the_end_of_the_line() {
        assert_eq!(
            kinds("a -- note\r\nb"),
            [(Word, "a"), (Comment, "-- note"), (Word, "b")]
        );
    }

    #[test]
    fn text_literals() {
        assert_eq!(kinds(r#""a \" b""#), [(Text, r#""a \" b""#)]);
        assert_eq!(
            kinds("\"open\nx"),
            [(UnterminatedText, "\"open"), (Word, "x")]
        );
    }

    #[test]
    fn unicode_words_and_unknown_characters() {
        assert_eq!(kinds("café @"), [(Word, "café"), (Unknown, "@")]);
    }

    #[test]
    fn words_follow_unicodes_identifier_syntax() {
        // Greek, CJK, a combining accent after its letter, and underscores anywhere. Whether
        // `__x` may be a name is the parser's business.
        assert_eq!(
            kinds("λόγος 変数 cafe\u{301} _x __x x_1"),
            [
                (Word, "λόγος"),
                (Word, "変数"),
                (Word, "cafe\u{301}"),
                (Word, "_x"),
                (Word, "__x"),
                (Word, "x_1"),
            ]
        );

        // A digit can't start a word, and a combining accent can't either.
        assert_eq!(kinds("1x"), [(Integer, "1"), (Word, "x")]);
        assert_eq!(kinds("\u{301}x"), [(Unknown, "\u{301}"), (Word, "x")]);
    }
}
