//! Classifying tokens for syntax highlighting.
//!
//! Highlighting comes from the parser, which knows the role of every word it understands:
//! whether it is a keyword in that position, or names a type, an operator, a parameter, or a
//! variable. Detour's keywords are contextual, so the same word can be a keyword in one place
//! and a name in another, and only the parser can tell which. Comments and literals are
//! highlighted wherever they appear.
//!
//! Words in code the parser doesn't handle yet are left plain, which makes it easy to see what
//! is still missing.

use std::ops::Range;

use crate::parser::parse;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Highlight {
    Keyword,
    Type,
    Function,
    Parameter,
    Variable,
    Number,
    String,
    Comment,
}

impl Highlight {
    pub const ALL: [Highlight; 8] = [
        Highlight::Keyword,
        Highlight::Type,
        Highlight::Function,
        Highlight::Parameter,
        Highlight::Variable,
        Highlight::Number,
        Highlight::String,
        Highlight::Comment,
    ];
}

/// The highlighted tokens of `src`, in source order, as byte ranges.
///
/// Punctuation, operators, and the words of code the parser doesn't handle yet aren't
/// highlighted, so the ranges don't cover the whole text.
pub fn highlight(src: &str) -> Vec<(Range<usize>, Highlight)> {
    parse(src).highlights
}

#[cfg(test)]
mod tests {
    use super::*;
    use Highlight::*;

    fn classes(src: &str) -> Vec<(&str, Highlight)> {
        highlight(src)
            .into_iter()
            .map(|(span, class)| (&src[span], class))
            .collect()
    }

    #[test]
    fn hello_world() {
        assert_eq!(
            classes(
                "-- greet\nprogram {const output: WriteStream} [ \
                 call write_line{stream: output, line: \"Hi\"}; ];"
            ),
            [
                ("-- greet", Comment),
                ("program", Keyword),
                ("const", Keyword),
                ("output", Parameter),
                ("WriteStream", Type),
                ("call", Keyword),
                ("write_line", Function),
                ("stream", Parameter),
                ("output", Variable),
                ("line", Parameter),
                ("\"Hi\"", String),
            ]
        );
    }

    #[test]
    fn comments_of_both_kinds() {
        assert_eq!(
            classes("/* a /* nested */\nnote */ type T; -- done"),
            [
                ("/* a /* nested */\nnote */", Comment),
                ("type", Keyword),
                ("T", Type),
                ("-- done", Comment),
            ]
        );
    }

    #[test]
    fn the_operators_on_relations_are_keywords() {
        let src = "program {} [ const x = not r or s xor t implies u; \
                   const y = r union s d_union t xunion u tclose; \
                   const z = union{r, s} join xor{r, s} compose r; \
                   const w = r extend {n := count{image s}} where n > 1; \
                   const v = sum{n per r}; ];";
        let keywords: Vec<&str> = classes(src)
            .into_iter()
            .filter(|(_, class)| *class == Keyword)
            .map(|(text, _)| text)
            .collect();
        assert_eq!(
            keywords,
            [
                "program", "const", "not", "or", "xor", "implies", "const", "union", "d_union",
                "xunion", "tclose", "const", "union", "join", "xor", "compose", "const", "extend",
                "image", "where", "const", "per",
            ]
        );
    }

    #[test]
    fn unhandled_code_keeps_only_its_comments_and_literals() {
        assert_eq!(
            classes("type Square is Rectangle { constraint side = 1, }; -- later"),
            [
                ("type", Keyword),
                ("Square", Type),
                ("is", Keyword),
                ("Rectangle", Type),
                ("1", Number),
                ("-- later", Comment),
            ]
        );
    }
}
