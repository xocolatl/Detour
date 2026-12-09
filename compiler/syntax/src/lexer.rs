//! Splitting Detour source text into tokens.
//!
//! The lexer never fails. Every character other than whitespace ends up in exactly one token,
//! and a character that can't start any token becomes a token of its own, so that later stages
//! can report it with an accurate position. Comments are kept as tokens because the editor
//! needs to highlight them.
//!
//! Only block comments can span lines. A block comment runs from `/*` to its matching `*/`, and
//! block comments nest, so each `/*` inside one needs a `*/` of its own; an unclosed block
//! comment runs to the end of the text. Line comments, from `--`, and text literals stop at the
//! end of their line, even when a literal is unterminated, so that one bad line doesn't swallow
//! the rest of the file.
//!
//! A `*/` outside any comment is a token of its own, so that closing one comment too many can
//! be reported as such. The exception is `*/*`, which is a `*` followed by a comment, as in
//! `x*/*note*/y`.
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
    /// A number with a fraction and no exponent, such as `3.0`: a Rational.
    Rational,
    /// A number with an exponent, such as `3e0` or `1.5e-3`: an Approximate.
    Approximate,
    /// A text literal, including its quotes.
    Text,
    /// A text literal with no closing quote before the end of the line.
    UnterminatedText,
    /// A binary literal, `x"…"`, including its `x` and quotes.
    Binary,
    /// A binary literal with no closing quote before the end of the line.
    UnterminatedBinary,
    /// From `--` to the end of the line, or from `/*` to its matching `*/`.
    Comment,
    /// A block comment with no matching `*/`, which runs to the end of the text.
    UnterminatedComment,
    /// A `*/` outside any comment.
    UnmatchedCommentEnd,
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
const SYMBOLS: [&str; 24] = [
    "...", ":=", "->", "<=", ">=", "<>", "||", "{", "}", "[", "]", "(", ")", ",", ";", ":", "=",
    "<", ">", "+", "-", "*", "/", ".",
];

/// Splits `src` into tokens, skipping whitespace.
pub fn lex(src: &str) -> Vec<Token> {
    let mut tokens = Vec::new();
    let mut pos = 0;
    while let Some(c) = src[pos..].chars().next() {
        let start = pos;
        let rest = &src[pos..];

        // The first character decides what kind of token this is. `--` and `/*` are checked
        // before the symbols, so that they always start comments rather than being read as
        // symbols.
        let kind = if c.is_whitespace() {
            pos += c.len_utf8();
            continue;
        } else if rest.starts_with("--") {
            pos += rest.find(['\n', '\r']).unwrap_or(rest.len());
            TokenKind::Comment
        } else if rest.starts_with("/*") {
            let (len, closed) = block_comment_len(rest);
            pos += len;
            if closed {
                TokenKind::Comment
            } else {
                TokenKind::UnterminatedComment
            }
        } else if rest.starts_with("*/") && !rest.starts_with("*/*") {
            pos += "*/".len();
            TokenKind::UnmatchedCommentEnd
        } else if rest.starts_with("x\"") || rest.starts_with("X\"") {
            // A binary literal, whose `x` the parser requires in lower case. It has no escapes,
            // so it ends at the next quote, or else at the end of the line.
            let inner = &rest[2..];
            match inner.find(['"', '\n', '\r']) {
                Some(end) if inner[end..].starts_with('"') => {
                    pos += 2 + end + 1;
                    TokenKind::Binary
                }
                end => {
                    pos += 2 + end.unwrap_or(inner.len());
                    TokenKind::UnterminatedBinary
                }
            }
        } else if is_xid_start(c) || c == '_' {
            pos += len_while(rest, is_xid_continue);
            TokenKind::Word
        } else if c == '0' && rest[1..].starts_with(['x', 'X', 'o', 'O', 'b', 'B', 'd', 'D']) {
            // An Integer in the base its prefix names. Every letter, digit, and underscore after
            // the prefix is part of it, so that one that isn't a digit of the base, or is in the
            // wrong place, is reported as part of the number, as is a prefix in upper case.
            pos += 2 + len_while(&rest[2..], |c| c.is_ascii_alphanumeric() || c == '_');
            TokenKind::Integer
        } else if c.is_ascii_digit() {
            // A point is part of the number only if a digit follows it, and so is an exponent:
            // otherwise the number ends before the point or the `e`, as in `3.x` or `3e`.
            // Underscores among the digits are part of it, wherever they are.
            pos += digits_len(rest);
            let fraction = src[pos..]
                .strip_prefix('.')
                .filter(|after| after.starts_with(|c: char| c.is_ascii_digit()))
                .map_or(0, digits_len);
            if fraction > 0 {
                pos += 1 + fraction;
            }
            let exponent = exponent_len(&src[pos..]);
            pos += exponent;
            match (fraction > 0, exponent > 0) {
                (_, true) => TokenKind::Approximate,
                (true, false) => TokenKind::Rational,
                (false, false) => TokenKind::Integer,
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

/// The length of the decimal digits at the start of `s`, with any underscores among them.
fn digits_len(s: &str) -> usize {
    len_while(s, |c| c.is_ascii_digit() || c == '_')
}

/// The length of the exponent at the start of `rest`, such as `e3` or `E-12`, or 0 if there is
/// none: an `e` or `E`, an optional sign, and a digit, with any more digits and underscores.
fn exponent_len(rest: &str) -> usize {
    let Some(after) = rest.strip_prefix(['e', 'E']) else {
        return 0;
    };
    let signed = after.strip_prefix(['+', '-']).unwrap_or(after);
    if !signed.starts_with(|c: char| c.is_ascii_digit()) {
        return 0;
    }

    rest.len() - signed.len() + digits_len(signed)
}

/// The length of the block comment at the start of `rest`, and whether it is closed.
///
/// `rest` must begin with `/*`. Each `/*` opens a comment and each `*/` closes the innermost
/// open one, so the comment ends at the `*/` that closes the first `/*`. The `*` of a `/*` can't
/// also be part of a `*/`: `/*/` opens a comment without closing it.
fn block_comment_len(rest: &str) -> (usize, bool) {
    // Both delimiters are ASCII, and no byte of a longer UTF-8 character is, so scanning bytes
    // finds them exactly, and the comment always ends on a character boundary.
    let bytes = rest.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        match &bytes[i..] {
            [b'/', b'*', ..] => {
                depth += 1;
                i += 2;
            }
            [b'*', b'/', ..] => {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    return (i, true);
                }
            }
            _ => i += 1,
        }
    }

    // The text ended inside the comment.
    (rest.len(), false)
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
    fn integers_in_other_bases_and_with_underscores() {
        assert_eq!(kinds("0xDeaD_Beef"), [(Integer, "0xDeaD_Beef")]);
        assert_eq!(
            kinds("0b1010 0o17 0d42 1_000"),
            [
                (Integer, "0b1010"),
                (Integer, "0o17"),
                (Integer, "0d42"),
                (Integer, "1_000")
            ]
        );

        // Everything that could be a digit after a prefix is part of the number, even what the
        // parser rejects, and so is an upper-case prefix.
        assert_eq!(kinds("0b102;"), [(Integer, "0b102"), (Symbol, ";")]);
        assert_eq!(kinds("0XFF"), [(Integer, "0XFF")]);
        assert_eq!(kinds("0x"), [(Integer, "0x")]);
        assert_eq!(kinds("1__0_"), [(Integer, "1__0_")]);
        assert_eq!(kinds("1_000.5_0e1_0"), [(Approximate, "1_000.5_0e1_0")]);
        assert_eq!(kinds("0e0"), [(Approximate, "0e0")]);
    }

    #[test]
    fn binary_literals_are_quoted_after_an_x() {
        assert_eq!(
            kinds(r#"x"0020_f8" x"" X"ff""#),
            [
                (Binary, r#"x"0020_f8""#),
                (Binary, r#"x"""#),
                (Binary, r#"X"ff""#)
            ]
        );
        assert_eq!(
            kinds("x\"00\nx"),
            [(UnterminatedBinary, "x\"00"), (Word, "x")]
        );
        // `x` followed by anything but a quote is a name.
        assert_eq!(kinds("x \"a\""), [(Word, "x"), (Text, "\"a\"")]);
    }

    #[test]
    fn rationals_need_digits_after_the_point() {
        assert_eq!(kinds("3.0"), [(Rational, "3.0")]);
        assert_eq!(kinds("3.x"), [(Integer, "3"), (Symbol, "."), (Word, "x")]);
    }

    #[test]
    fn approximates_have_an_exponent() {
        assert_eq!(kinds("3e0"), [(Approximate, "3e0")]);
        assert_eq!(kinds("1.5E-3"), [(Approximate, "1.5E-3")]);
        assert_eq!(kinds("2e+10"), [(Approximate, "2e+10")]);

        // Without digits, the `e` is a name, and the sign an operator.
        assert_eq!(kinds("3e"), [(Integer, "3"), (Word, "e")]);
        assert_eq!(
            kinds("3e-x"),
            [(Integer, "3"), (Word, "e"), (Symbol, "-"), (Word, "x")]
        );
    }

    #[test]
    fn comments_run_to_the_end_of_the_line() {
        assert_eq!(
            kinds("a -- note\r\nb"),
            [(Word, "a"), (Comment, "-- note"), (Word, "b")]
        );
    }

    #[test]
    fn block_comments_nest_and_may_span_lines() {
        assert_eq!(
            kinds("a/*b*/c"),
            [(Word, "a"), (Comment, "/*b*/"), (Word, "c")]
        );
        assert_eq!(kinds("/**/"), [(Comment, "/**/")]);
        assert_eq!(
            kinds("/* one\n/* two */\nstill one */ x"),
            [(Comment, "/* one\n/* two */\nstill one */"), (Word, "x")]
        );

        // An unclosed comment runs to the end, and the `*` that opens one can't also close it.
        assert_eq!(kinds("/* /* */ x"), [(UnterminatedComment, "/* /* */ x")]);
        assert_eq!(kinds("/*/ x"), [(UnterminatedComment, "/*/ x")]);

        // A `*/` outside a comment closes nothing, unless its `/` opens a comment.
        assert_eq!(
            kinds("/* a */ */ x"),
            [
                (Comment, "/* a */"),
                (UnmatchedCommentEnd, "*/"),
                (Word, "x")
            ]
        );
        assert_eq!(
            kinds("x*/*c*/y"),
            [(Word, "x"), (Symbol, "*"), (Comment, "/*c*/"), (Word, "y")]
        );

        // A line comment hides a `/*`, and a block comment hides a `--`.
        assert_eq!(kinds("-- /*\nx"), [(Comment, "-- /*"), (Word, "x")]);
        assert_eq!(kinds("/* -- */ x"), [(Comment, "/* -- */"), (Word, "x")]);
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
