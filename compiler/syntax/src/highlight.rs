//! Classifying tokens for syntax highlighting.
//!
//! Detour's keywords are contextual: a word is a keyword only where the grammar expects one, so
//! `key` is a keyword in `r: Relation {a: Integer} key {a}` but a variable in `key := 1;`.
//! Until there is a parser, the context is judged from the neighbouring tokens, and types are
//! recognised by their initial capital letter. Both are stand-ins for what the parser and name
//! resolution will provide; callers won't need to change when they arrive.

use std::ops::Range;

use crate::lexer::{Token, TokenKind, lex};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Highlight {
    Keyword,
    Type,
    Function,
    Variable,
    Property,
    Number,
    String,
    Comment,
    Operator,
}

impl Highlight {
    pub const ALL: [Highlight; 9] = [
        Highlight::Keyword,
        Highlight::Type,
        Highlight::Function,
        Highlight::Variable,
        Highlight::Property,
        Highlight::Number,
        Highlight::String,
        Highlight::Comment,
        Highlight::Operator,
    ];
}

const OPERATORS: [&str; 11] = [":=", "=", "<>", "<", ">", "<=", ">=", "+", "-", "*", "/"];

/// The highlighted tokens of `src`, in source order, as byte ranges.
///
/// Punctuation and unrecognised characters aren't highlighted, so the ranges don't cover the
/// whole text.
pub fn highlight(src: &str) -> Vec<(Range<usize>, Highlight)> {
    // Comments can appear anywhere, so they are left out when looking at a word's neighbours.
    let tokens = lex(src);
    let code: Vec<&Token> = tokens
        .iter()
        .filter(|t| t.kind != TokenKind::Comment)
        .collect();
    let words = classify_words(src, &code);

    // Everything but a word can be classified from the token alone. `index` tracks each
    // token's position in `code`, where the word classes are.
    let mut result = Vec::new();
    let mut index = 0;
    for token in &tokens {
        let class = match token.kind {
            TokenKind::Comment => Some(Highlight::Comment),
            TokenKind::Integer | TokenKind::Approximate => Some(Highlight::Number),
            TokenKind::Text | TokenKind::UnterminatedText => Some(Highlight::String),
            TokenKind::Symbol if OPERATORS.contains(&&src[token.span.clone()]) => {
                Some(Highlight::Operator)
            }
            TokenKind::Word => words[index],
            TokenKind::Symbol | TokenKind::Unknown => None,
        };

        if token.kind != TokenKind::Comment {
            index += 1;
        }
        if let Some(class) = class {
            result.push((token.span.clone(), class));
        }
    }

    result
}

/// Classifies each word in `code`, the tokens other than comments. Entries for tokens that
/// aren't words are `None`.
///
/// Words are classified from left to right, and some rules look at the class already given to
/// the word before, so that, for example, `else if` makes `if` a keyword.
fn classify_words(src: &str, code: &[&Token]) -> Vec<Option<Highlight>> {
    // Helpers for looking at a token by its index in `code`. Neighbours are passed as
    // `Option`s so that the first and last tokens need no special cases.
    let text = |i: usize| &src[code[i].span.clone()];
    let kind = |i: usize| code[i].kind;
    let symbol =
        |i: Option<usize>, s: &str| i.is_some_and(|i| kind(i) == TokenKind::Symbol && text(i) == s);
    let word = |i: Option<usize>| i.is_some_and(|i| kind(i) == TokenKind::Word);
    let literal = |i: usize| {
        matches!(
            kind(i),
            TokenKind::Integer
                | TokenKind::Approximate
                | TokenKind::Text
                | TokenKind::UnterminatedText
        )
    };
    let begins_operand = |i: Option<usize>| {
        i.is_some_and(|i| kind(i) == TokenKind::Word || literal(i))
            || ["(", "[", "{", "-"].iter().any(|s| symbol(i, s))
    };

    let mut class: Vec<Option<Highlight>> = vec![None; code.len()];
    for i in 0..code.len() {
        if kind(i) != TokenKind::Word {
            continue;
        }

        // Describe the context: the previous and next tokens, and what the previous token
        // implies about where this word stands. A statement or definition starts after `;`,
        // after a block opens or closes, or at the very beginning. An item of a braced list
        // (a parameter, a possrep, a constraint) starts after `{` or `,`.
        let p = i.checked_sub(1);
        let n = (i + 1 < code.len()).then_some(i + 1);
        let is_keyword = |j: Option<usize>, w: &str| {
            j.is_some_and(|j| text(j) == w && class[j] == Some(Highlight::Keyword))
        };
        let ends_operand = p.is_some_and(|p| {
            (kind(p) == TokenKind::Word && class[p] != Some(Highlight::Keyword)) || literal(p)
        }) || ["]", "}", ")"].iter().any(|s| symbol(p, s));
        let at_statement = p.is_none() || [";", "[", "]", "}"].iter().any(|s| symbol(p, s));
        let at_item = symbol(p, "{") || symbol(p, ",");

        // A word is a keyword only where the grammar expects that keyword. Otherwise the same
        // word is an ordinary name, as in `key := 1;`.
        let keyword = match text(i) {
            "type" | "function" | "procedure" => at_statement && word(n),
            "var" | "const" => (at_statement || at_item) && word(n),
            "out" | "constraint" => at_item && word(n),
            "is" => is_keyword(i.checked_sub(2), "type"),
            "key" => symbol(p, "}") && symbol(n, "{"),
            "transaction" => at_statement && (word(n) || symbol(n, "[")),
            "if" => (at_statement || is_keyword(p, "else")) && begins_operand(n),
            "else" => symbol(p, "]") && (symbol(n, "[") || n.is_some_and(|n| text(n) == "if")),
            "return" => at_statement && !symbol(n, ":=") && !symbol(n, "."),
            "call" => at_statement && word(n),
            "and" | "or" => ends_operand && begins_operand(n),
            "not" => !ends_operand && begins_operand(n),
            _ => false,
        };

        // Names are told apart by position and spelling until names can be resolved: after
        // `.` is a component, a capital letter means a type, and a name directly before `{` is
        // being called.
        class[i] = Some(if keyword {
            Highlight::Keyword
        } else if symbol(p, ".") {
            Highlight::Property
        } else if text(i).starts_with(char::is_uppercase) {
            Highlight::Type
        } else if symbol(n, "{") {
            Highlight::Function
        } else {
            Highlight::Variable
        });
    }

    class
}

#[cfg(test)]
mod tests {
    use super::*;
    use Highlight::*;

    /// The class of each occurrence of `word` in `src`.
    fn classes_of(src: &str, word: &str) -> Vec<Highlight> {
        highlight(src)
            .into_iter()
            .filter(|(span, _)| &src[span.clone()] == word)
            .map(|(_, class)| class)
            .collect()
    }

    #[test]
    fn keywords_depend_on_context() {
        assert_eq!(classes_of("key := 1;", "key"), [Variable]);
        assert_eq!(
            classes_of("r: Relation {a: Integer} key {a},", "key"),
            [Keyword]
        );
        assert_eq!(classes_of("type := 1;", "type"), [Variable]);
    }

    #[test]
    fn type_definitions() {
        let src =
            "type Square is Rectangle { {side: Approximate := width}, constraint width = height, }";
        assert_eq!(classes_of(src, "type"), [Keyword]);
        assert_eq!(classes_of(src, "Square"), [Type]);
        assert_eq!(classes_of(src, "is"), [Keyword]);
        assert_eq!(classes_of(src, "Rectangle"), [Type]);
        assert_eq!(classes_of(src, "constraint"), [Keyword]);
        assert_eq!(classes_of(src, "side"), [Variable]);
    }

    #[test]
    fn procedures_and_parameter_modes() {
        let src = "procedure get_port{out port: Port, var n: Integer, const t: Text} [ call f{out port}; ]";
        assert_eq!(classes_of(src, "procedure"), [Keyword]);
        assert_eq!(classes_of(src, "get_port"), [Function]);
        assert_eq!(classes_of(src, "out"), [Keyword, Keyword]);
        assert_eq!(classes_of(src, "var"), [Keyword]);
        assert_eq!(classes_of(src, "const"), [Keyword]);
        assert_eq!(classes_of(src, "call"), [Keyword]);
        assert_eq!(classes_of(src, "f"), [Function]);
    }

    #[test]
    fn statements() {
        let src = "transaction server [ if count{r: server.config} <> 0 [ p := tuple_from{r: server.config}.port; ] else [ return 0; ] ]";
        assert_eq!(classes_of(src, "transaction"), [Keyword]);
        assert_eq!(classes_of(src, "server"), [Variable, Variable, Variable]);
        assert_eq!(classes_of(src, "if"), [Keyword]);
        assert_eq!(classes_of(src, "count"), [Function]);
        assert_eq!(classes_of(src, "config"), [Property, Property]);
        assert_eq!(classes_of(src, "port"), [Property]);
        assert_eq!(classes_of(src, "else"), [Keyword]);
        assert_eq!(classes_of(src, "return"), [Keyword]);
    }

    #[test]
    fn logical_operators() {
        let src = "constraint number > 0 and not number = 7 or x,";
        assert_eq!(classes_of(src, "and"), [Keyword]);
        assert_eq!(classes_of(src, "not"), [Keyword]);
        assert_eq!(classes_of(src, "or"), [Keyword]);
        assert_eq!(classes_of("and := or;", "and"), [Variable]);
    }

    #[test]
    fn literals_comments_and_operators() {
        let src = "x := \"a\" -- note\ny <= 3.0";
        let all: Vec<(&str, Highlight)> = highlight(src)
            .into_iter()
            .map(|(span, class)| (&src[span], class))
            .collect();
        assert_eq!(
            all,
            [
                ("x", Variable),
                (":=", Operator),
                ("\"a\"", String),
                ("-- note", Comment),
                ("y", Variable),
                ("<=", Operator),
                ("3.0", Number),
            ]
        );
    }
}
