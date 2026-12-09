//! Parsing Detour source text into a syntax tree.
//!
//! The parser is hand-written recursive descent over the lexer's tokens, with one function per
//! construct. It covers only part of the language so far: type declarations without a
//! definition, functions, procedures, the `program` declaration, blocks of `call` statements,
//! assignments, local variables, local constants, `if` statements, and loops, with the value a
//! function's body ends with, and expressions, function calls among them. Valid Detour that it
//! doesn't handle yet is reported as not supported yet, rather than as a mistake, so the
//! diagnostics double as a list of what is still to do.
//!
//! Keywords are contextual: a word is a keyword only where the grammar expects that keyword,
//! and anywhere else it is an ordinary name. Where a keyword is optional and a name could
//! appear in the same place, the parser looks one token ahead to decide: `out` is a mode in
//! `{out port: Port}` but the parameter's name in `{out: Text}`.
//!
//! Names are compared after Unicode normalization to NFC, so the parser stores each name in
//! that form. Names starting with `__` are reserved for the compiler and the runtime, and a
//! lone `_`, `true`, and `false` are reserved too; all are reported wherever a name is
//! expected. `true` and `false` are the Boolean literals, the only words that are keywords
//! everywhere.
//!
//! As it goes, the parser records how each word it understands should be highlighted, since it
//! is the only part of the compiler that knows what role a word plays. Comments and literals
//! are highlighted wherever they appear, so that only the words of unhandled code stay plain.
//!
//! The parser never stops at the first error. When a declaration or statement goes wrong, it
//! reports the problem, then starts again just after the construct's first token and skips
//! ahead to where the next one plausibly starts. It keeps track of brackets and braces while
//! skipping, so that it doesn't stop inside a nested block. Parentheses never hold a `;`, so an
//! unclosed one doesn't stop it at the end of the statement. Everything understood before the
//! error is kept, both in the tree and in the highlighting.

use unicode_normalization::{UnicodeNormalization, is_nfc};

use crate::ast::{
    Alias, Argument, Assignment, AttributeType, BinaryOperator, Block, Call, Combiner,
    ComponentDefinition, Computed, Constant, Expression, File, Generator, IfStatement,
    Implementation, Item, Jump, Key, Local, Loop, Mode, Name, Operator, OperatorKind, Parameter,
    Program, ProgramParameter, Renaming, Representation, Restrictor, Shorthand, ShorthandKind,
    Span, Statement, Test, Transaction, TupleAttribute, TupleLiteral, TypeDeclaration,
    TypeDefinition, TypeExpression, UnaryOperator,
};

/// What a block holds: a statement, or the value it ends with.
enum Element {
    Statement(Statement),
    Value(Expression),
}
use crate::highlight::Highlight;
use crate::lexer::{Token, TokenKind, lex};

/// A problem found in the source text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}

/// What parsing produces. The tree holds everything that parsed; the diagnostics say what
/// didn't. The highlights are in source order.
#[derive(Clone, Debug, Default)]
pub struct Parse {
    pub file: File,
    pub diagnostics: Vec<Diagnostic>,
    pub highlights: Vec<(Span, Highlight)>,
}

pub fn parse(src: &str) -> Parse {
    let mut parser = Parser::new(src);
    let file = parser.file();
    parser.highlights.sort_by_key(|(span, _)| span.start);

    Parse {
        file,
        diagnostics: parser.diagnostics,
        highlights: parser.highlights,
    }
}

/// The type that `src` is, if it is exactly a type, such as the canonical text of one (see
/// [`TypeExpression::text`]).
pub fn parse_type(src: &str) -> Option<TypeExpression> {
    let mut parser = Parser::new(src);
    let ty = parser.type_expression()?;
    (parser.diagnostics.is_empty() && parser.peek().is_none()).then_some(ty)
}

/// Words that start a top-level declaration. Skipping past a broken declaration stops at one.
const DECLARATION_STARTS: [&str; 7] = [
    "type",
    "function",
    "procedure",
    "program",
    "var",
    "const",
    "implementation",
];

/// Words that start statements the parser doesn't handle yet.
const UNSUPPORTED_STATEMENTS: [&str; 1] = ["return"];

/// The keywords of Date's shorthands for assignments of relations, which start a statement, or
/// an attribute's new value in `replace`'s braces, where a name follows them.
const SHORTHANDS: [&str; 5] = ["insert", "d_insert", "delete", "i_delete", "update"];

/// The shorthand whose keyword is `word`, one of [`SHORTHANDS`].
fn shorthand_kind(word: &str) -> ShorthandKind {
    match word {
        "insert" => ShorthandKind::Insert,
        "d_insert" => ShorthandKind::DisjointInsert,
        "delete" => ShorthandKind::Delete,
        "i_delete" => ShorthandKind::IncludedDelete,
        _ => ShorthandKind::Update,
    }
}

/// The loosest operators but `implies`, which share their precedence: `or` and `xor`.
const DISJUNCTIONS: &[BinaryOperator] = &[BinaryOperator::Or, BinaryOperator::Xor];

/// Whether a heading can have `...` among its attributes, for any others: only a relation type's
/// own heading can, which the checker allows only in the prelude's functions' parameters, and not
/// an attribute's relation type, a relation literal's heading, a procedure type, a tuple type, or
/// a type's possible representation.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Others {
    Allowed,
    Nested,
    Literal,
    Procedure,
    Tuple,
    Representation,
}

/// Whether an attribute that a relational operator names can be given a new name with `as`.
#[derive(Clone, Copy)]
enum As {
    Never,
    Optional,
    Always,
}

struct Parser<'s> {
    src: &'s str,
    /// Every token but comments and unknown characters, which are dealt with up front.
    tokens: Vec<Token>,
    pos: usize,
    diagnostics: Vec<Diagnostic>,
    highlights: Vec<(Span, Highlight)>,
    /// The loops around the statement being parsed, innermost last, with their names if they
    /// have them. `break` and `continue` can only be in a loop, and can name only these.
    loops: Vec<Option<String>>,
    /// How many of `loops` are outside the innermost transaction around the statement being
    /// parsed, if it is in one: a `break` or `continue` can't leave a transaction, and only a
    /// `commit` in one can.
    transaction: Option<usize>,
    /// Whether an operation on relations can follow an operand here. It can't at the top of a
    /// `where`'s condition, which it ends, though it can inside any brackets there.
    chain: bool,
}

impl<'s> Parser<'s> {
    fn new(src: &'s str) -> Self {
        let mut parser = Parser {
            src,
            tokens: Vec::new(),
            pos: 0,
            diagnostics: Vec::new(),
            highlights: Vec::new(),
            loops: Vec::new(),
            transaction: None,
            chain: true,
        };

        // Deal first with what doesn't depend on the grammar. Comments and literals are
        // highlighted wherever they are. A character that can't start a token, or a `*/` that
        // closes no comment, is reported once and then left out, so that it doesn't also
        // derail the parse around it.
        for token in lex(src) {
            let span = token.span.clone();
            match token.kind {
                TokenKind::Comment => {
                    parser.mark(&span, Highlight::Comment);
                    continue;
                }
                TokenKind::UnterminatedComment => {
                    parser.mark(&span, Highlight::Comment);
                    let opening = span.start..span.start + "/*".len();
                    parser.error(opening, "this comment has no closing `*/`".to_owned());
                    continue;
                }
                TokenKind::UnmatchedCommentEnd => {
                    parser.error(span, "this `*/` closes no comment".to_owned());
                    continue;
                }
                TokenKind::Unknown => {
                    let message = format!("`{}` isn't part of Detour's syntax", &src[span.clone()]);
                    parser.error(span, message);
                    continue;
                }
                TokenKind::Integer | TokenKind::Rational | TokenKind::Approximate => {
                    parser.mark(&span, Highlight::Number)
                }
                TokenKind::Text | TokenKind::Binary => parser.mark(&span, Highlight::String),
                TokenKind::UnterminatedText => {
                    parser.mark(&span, Highlight::String);
                    parser.error(span, "this text has no closing quote".to_owned());
                }
                TokenKind::UnterminatedBinary => {
                    parser.mark(&span, Highlight::String);
                    parser.error(span, "this binary literal has no closing quote".to_owned());
                }
                TokenKind::Word | TokenKind::Symbol => {}
            }

            parser.tokens.push(token);
        }

        parser
    }

    // Looking at tokens. `n` counts tokens ahead of the current one.

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn text(&self, token: &Token) -> &'s str {
        &self.src[token.span.clone()]
    }

    /// The text of the token `n` ahead, if it is a word.
    fn word_at(&self, n: usize) -> Option<&'s str> {
        let token = self.tokens.get(self.pos + n)?;
        (token.kind == TokenKind::Word).then(|| self.text(token))
    }

    fn symbol_at(&self, n: usize, symbol: &str) -> bool {
        self.tokens
            .get(self.pos + n)
            .is_some_and(|t| t.kind == TokenKind::Symbol && self.text(t) == symbol)
    }

    fn at_symbol(&self, symbol: &str) -> bool {
        self.symbol_at(0, symbol)
    }

    /// The span of the current token, or an empty span at the end of the text.
    fn here(&self) -> Span {
        self.peek()
            .map_or(self.src.len()..self.src.len(), |t| t.span.clone())
    }

    /// Describes the current token for an error message.
    fn found(&self) -> String {
        match self.peek() {
            None => "the end of the file".to_owned(),
            Some(t) if matches!(t.kind, TokenKind::Text | TokenKind::UnterminatedText) => {
                "a text literal".to_owned()
            }
            Some(t) if matches!(t.kind, TokenKind::Binary | TokenKind::UnterminatedBinary) => {
                "a binary literal".to_owned()
            }
            Some(t) => format!("`{}`", self.text(t)),
        }
    }

    // Consuming tokens and recording what was found.

    /// Moves past the current token, which must exist, and returns its span.
    fn bump(&mut self) -> Span {
        let span = self.here();
        self.pos += 1;
        span
    }

    fn keyword(&mut self) -> Span {
        let span = self.bump();
        self.mark(&span, Highlight::Keyword);
        span
    }

    fn eat_symbol(&mut self, symbol: &str) -> bool {
        let found = self.at_symbol(symbol);
        if found {
            self.bump();
        }
        found
    }

    fn expect_symbol(&mut self, symbol: &str) -> Option<Span> {
        if self.at_symbol(symbol) {
            Some(self.bump())
        } else {
            self.expected(&format!("`{symbol}`"));
            None
        }
    }

    /// A name, highlighted as `class`. `what` describes it for the error if there is none.
    fn name(&mut self, what: &str, class: Highlight) -> Option<Name> {
        let Some(text) = self.word_at(0) else {
            self.expected(what);
            return None;
        };

        let span = self.bump();
        self.mark(&span, class);
        let text = self.name_text(text, &span);
        Some(Name { text, span })
    }

    /// The text of a name as names are compared: normalized to NFC, so that names that look
    /// alike are alike however they were typed.
    ///
    /// Names starting with `__` are reserved for the compiler and the runtime, and a lone `_`
    /// isn't a name at all. Both are reported, but the name is still used, so that one mistake
    /// doesn't cause others further on.
    fn name_text(&mut self, text: &str, span: &Span) -> String {
        if matches!(text, "_" | "true" | "false") {
            self.error(span.clone(), format!("`{text}` can't be used as a name"));
        } else if text.starts_with("__") {
            let message = "names starting with `__` are reserved for the compiler".to_owned();
            self.error(span.clone(), message);
        }

        if is_nfc(text) {
            text.to_owned()
        } else {
            text.nfc().collect()
        }
    }

    fn mark(&mut self, span: &Span, class: Highlight) {
        self.highlights.push((span.clone(), class));
    }

    fn error(&mut self, span: Span, message: String) {
        self.diagnostics.push(Diagnostic { span, message });
    }

    /// Reports that the current token isn't what the grammar needs.
    fn expected(&mut self, what: &str) {
        let message = format!("expected {what}, found {}", self.found());
        self.error(self.here(), message);
    }

    /// Reports valid Detour that the parser doesn't handle yet.
    fn unsupported(&mut self, span: Span, what: &str) {
        self.error(span, format!("{what} aren't supported yet"));
    }

    // The grammar.

    fn file(&mut self) -> File {
        let mut items = Vec::new();
        while self.peek().is_some() {
            let start = self.pos;
            match self.item() {
                Some(item) => items.push(item),
                None => self.recover_declaration(start),
            }
        }

        File { items }
    }

    /// One top-level declaration. Nothing but a declaration can start at the top level, so the
    /// words that start one are always keywords here.
    fn item(&mut self) -> Option<Item> {
        match self.word_at(0) {
            Some("type") => self.type_declaration(),
            Some("function" | "procedure") => self.operator(),
            Some("program") => self.program(),
            Some("var") => self.local().map(Item::Global),
            Some("const") => self.constant().map(Item::Constant),
            Some("implementation") => self.implementation(),
            _ => {
                self.expected(
                    "a type, function, procedure, global, implementation, or program declaration",
                );
                None
            }
        }
    }

    /// `type Name;`, `type Name is Supertype;`, or `type Name is {Supertype, ...};`, or an alias,
    /// `type alias Name = Type;`, where `alias` is a keyword only before a name.
    fn type_declaration(&mut self) -> Option<Item> {
        let start = self.keyword().start;

        // `type alias Name = Type;` is another name for the type.
        if self.word_at(0) == Some("alias")
            && self.tokens.get(self.pos + 1).map(|t| t.kind) == Some(TokenKind::Word)
        {
            self.keyword();
            let name = self.name("a type name", Highlight::Type)?;
            self.expect_symbol("=")?;
            let target = self.type_expression()?;
            let end = self.expect_symbol(";")?.end;
            return Some(Item::Alias(Alias {
                name,
                target,
                span: start..end,
            }));
        }

        let name = self.name("a type name", Highlight::Type)?;

        // The types it is an immediate subtype of: one, or a set of them in braces, which has
        // no order, as braces never do.
        let mut supertypes = Vec::new();
        if self.word_at(0) == Some("is") {
            self.keyword();
            if self.eat_symbol("{") {
                loop {
                    let supertype = self.name("a type name", Highlight::Type)?;
                    if supertypes
                        .iter()
                        .any(|other: &Name| other.text == supertype.text)
                    {
                        self.error(
                            supertype.span.clone(),
                            format!(
                                "`{}` is named as a supertype more than once",
                                supertype.text
                            ),
                        );
                    }
                    supertypes.push(supertype);
                    if !self.eat_symbol(",") || self.at_symbol("}") {
                        break;
                    }
                }
                self.expect_symbol("}")?;
            } else {
                supertypes.push(self.name("a type name", Highlight::Type)?);
            }
        }

        let definition = if self.at_symbol("{") {
            Some(self.type_definition()?)
        } else {
            None
        };
        let end = self.expect_symbol(";")?.end;

        Some(Item::Type(TypeDeclaration {
            name,
            supertypes,
            definition,
            span: start..end,
        }))
    }

    /// `{ {name: Type, ...} constraint condition, ... }`: a type's possible representations, each
    /// followed by its constraint, if it has one, the condition its components must meet, where
    /// `constraint` is a keyword. A constraint on its own, after a comma, is a subtype's, on its
    /// supertypes' representations; there is at most one. A trailing comma is allowed.
    fn type_definition(&mut self) -> Option<TypeDefinition> {
        let start = self.expect_symbol("{")?.start;
        let mut representations: Vec<Representation> = Vec::new();
        let mut own: Option<Expression> = None;
        loop {
            if self.word_at(0) == Some("constraint") {
                let span = self.keyword();
                let condition = self.expression()?;
                if own.is_some() {
                    self.error(
                        span,
                        "a type has one constraint of its own, whose conditions are joined with \
                         `and`"
                            .to_owned(),
                    );
                    return None;
                }
                own = Some(condition);
                if !self.eat_symbol(",") {
                    break;
                }
                continue;
            }
            if !self.at_symbol("{") {
                if representations.is_empty() && own.is_none() {
                    self.expected("a possible representation or a constraint");
                    return None;
                }
                break;
            }
            let first = self.here().start;
            let (components, _, mut end) = self.attribute_types(Others::Representation)?;
            let constraint = if self.word_at(0) == Some("constraint") {
                self.keyword();
                let condition = self.expression()?;
                end = condition.span().end;
                if self.word_at(0) == Some("constraint") {
                    let span = self.here();
                    self.error(
                        span,
                        "a possible representation has one constraint, whose conditions are \
                         joined with `and`"
                            .to_owned(),
                    );
                    return None;
                }
                Some(condition)
            } else {
                None
            };
            representations.push(Representation {
                components,
                constraint,
                span: first..end,
            });
            if !self.eat_symbol(",") {
                break;
            }
        }
        let end = self.expect_symbol("}")?.end;

        Some(TypeDefinition {
            representations,
            constraint: own,
            span: start..end,
        })
    }

    /// `implementation for type T { name = value, ... } canonical {name, ...};`, where
    /// `implementation`, `for`, and `type` are keywords, as is `canonical` where it follows the
    /// definitions, which a subtype's implementation can leave out, with the names after it. A
    /// trailing comma is allowed in either list.
    fn implementation(&mut self) -> Option<Item> {
        let start = self.keyword().start;
        for word in ["for", "type"] {
            if self.word_at(0) != Some(word) {
                self.expected(&format!("`{word}`"));
                return None;
            }
            self.keyword();
        }
        let ty = self.name("a type name", Highlight::Type)?;

        // How components are worked out from others, which have no order.
        self.expect_symbol("{")?;
        let mut definitions = Vec::new();
        while !self.at_symbol("}") {
            let name = self.name("a component name", Highlight::Parameter)?;
            self.expect_symbol("=")?;
            let value = self.expression()?;
            let span = name.span.start..value.span().end;
            definitions.push(ComponentDefinition { name, value, span });
            if !self.eat_symbol(",") {
                break;
            }
        }
        self.expect_symbol("}")?;

        // The canonical components, a set of names, if they are named.
        let canonical = if self.word_at(0) == Some("canonical") {
            self.keyword();
            self.expect_symbol("{")?;
            let mut canonical: Vec<Name> = Vec::new();
            loop {
                let name = self.name("a component name", Highlight::Parameter)?;
                if canonical.iter().any(|other| other.text == name.text) {
                    self.error(
                        name.span.clone(),
                        format!("`{}` is named as canonical more than once", name.text),
                    );
                }
                canonical.push(name);
                if !self.eat_symbol(",") || self.at_symbol("}") {
                    break;
                }
            }
            self.expect_symbol("}")?;
            Some(canonical)
        } else {
            None
        };
        let end = self.expect_symbol(";")?.end;

        Some(Item::Implementation(Implementation {
            ty,
            definitions,
            canonical,
            span: start..end,
        }))
    }

    /// `function name{heading} -> Type [ ... ];` or `procedure name{heading} [ ... ];`. Like
    /// every declaration, it ends with `;`. With nothing before the `;` but the heading, the
    /// operator has no body and is built in.
    fn operator(&mut self) -> Option<Item> {
        let kind = match self.word_at(0) {
            Some("function") => OperatorKind::Function,
            _ => OperatorKind::Procedure,
        };
        let start = self.keyword().start;
        let name = self.name("a name", Highlight::Function)?;
        let parameters = self.heading()?;
        let result = if self.eat_symbol("->") {
            Some(self.type_expression()?)
        } else {
            None
        };

        // Only functions return a value. A mistake here doesn't stop the parse, since the rest
        // of the declaration is still worth checking.
        match (kind, &result) {
            (OperatorKind::Function, None) => self.error(
                name.span.clone(),
                "a function must say what type it returns, as in `-> Integer`".to_owned(),
            ),
            (OperatorKind::Procedure, Some(ty)) => self.error(
                ty.span(),
                "a procedure doesn't return a value, so it can't have `->`".to_owned(),
            ),
            _ => {}
        }

        // A function's body ends with its result.
        let body = self.body(kind == OperatorKind::Function)?;
        let end = self.expect_symbol(";")?.end;

        Some(Item::Operator(Operator {
            kind,
            name,
            parameters,
            result,
            body,
            span: start..end,
        }))
    }

    /// `program {heading} [ ... ];`, or in the prelude, `program {heading};`.
    fn program(&mut self) -> Option<Item> {
        let keyword = self.keyword();
        let parameters = self.program_heading()?;
        let body = self.body(false)?;
        let end = self.expect_symbol(";")?.end;

        Some(Item::Program(Program {
            keyword: keyword.clone(),
            parameters,
            body,
            span: keyword.start..end,
        }))
    }

    /// What follows a heading: a block, or nothing when the declaration ends there. Returns
    /// `None` when neither follows, and `Some(None)` when there is no block. A function's block
    /// is `valued`: it ends with the function's result.
    fn body(&mut self, valued: bool) -> Option<Option<Block>> {
        if self.at_symbol("[") {
            Some(Some(self.block(valued)?))
        } else if self.at_symbol(";") {
            Some(None)
        } else {
            self.expected("`[` or `;`");
            None
        }
    }

    /// `{mode name: Type key {…}, ...}`, where a trailing comma is allowed.
    fn heading(&mut self) -> Option<Vec<Parameter>> {
        self.expect_symbol("{")?;

        let mut parameters = Vec::new();
        while !self.at_symbol("}") {
            let start = self.here().start;
            let mode = self.mode(false);
            let name = self.name("a parameter name", Highlight::Parameter)?;
            self.expect_symbol(":")?;
            let ty = self.type_expression()?;
            let keys = self.keys()?;

            let span = start..keys.last().map_or(ty.span().end, |key| key.span.end);
            parameters.push(Parameter {
                mode,
                name,
                ty,
                keys,
                span,
            });
            if !self.eat_symbol(",") {
                break;
            }
        }
        self.expect_symbol("}")?;

        Some(parameters)
    }

    /// `{mode name: Type, ...}`, a `program` declaration's heading, where a parameter's type can
    /// be left out, as in `{var exit_code, environment}`, and a trailing comma is allowed.
    fn program_heading(&mut self) -> Option<Vec<ProgramParameter>> {
        self.expect_symbol("{")?;

        let mut parameters = Vec::new();
        while !self.at_symbol("}") {
            let start = self.here().start;
            let mode = self.mode(false);
            let name = self.name("a parameter name", Highlight::Parameter)?;
            let ty = if self.eat_symbol(":") {
                Some(self.type_expression()?)
            } else {
                None
            };
            let keys = self.keys()?;

            let end = match (keys.last(), &ty) {
                (Some(key), _) => key.span.end,
                (None, Some(ty)) => ty.span().end,
                (None, None) => name.span.end,
            };
            parameters.push(ProgramParameter {
                mode,
                name,
                ty,
                keys,
                span: start..end,
            });
            if !self.eat_symbol(",") {
                break;
            }
        }
        self.expect_symbol("}")?;

        Some(parameters)
    }

    /// A type: a declared type's name, or `Relation` followed by a heading, which can have `...`
    /// among its attributes. `Relation` is a keyword wherever a type is.
    fn type_expression(&mut self) -> Option<TypeExpression> {
        self.type_with(Others::Allowed)
    }

    /// A type, where `others` says whether its heading can have `...` and `_`. `type` is a
    /// keyword only before a name, as in `type T`, a type variable.
    fn type_with(&mut self, others: Others) -> Option<TypeExpression> {
        if self.word_at(0) == Some("type")
            && self.tokens.get(self.pos + 1).map(|t| t.kind) == Some(TokenKind::Word)
        {
            let start = self.keyword().start;
            let name = self.name("a type variable", Highlight::Type)?;
            return Some(TypeExpression::Variable {
                span: start..name.span.end,
                name,
            });
        }
        if self.word_at(0) == Some("Procedure") && self.symbol_at(1, "{") {
            let start = self.keyword().start;
            let (heading, _, end) = self.attribute_types(Others::Procedure)?;
            return Some(TypeExpression::Procedure {
                heading,
                span: start..end,
            });
        }
        let heading_follows = |parser: &Self| {
            parser.word_at(1) == Some("heading")
                && parser.word_at(2) == Some("of")
                && parser.tokens.get(parser.pos + 3).map(|t| t.kind) == Some(TokenKind::Word)
        };
        if self.word_at(0) == Some("Tuple") && heading_follows(self) {
            return self.headed(Generator::Tuple);
        }
        if self.word_at(0) == Some("Tuple") && self.symbol_at(1, "{") {
            let start = self.keyword().start;
            let (heading, _, end) = self.attribute_types(Others::Tuple)?;
            return Some(TypeExpression::Tuple {
                heading,
                span: start..end,
            });
        }
        if self.word_at(0) != Some("Relation") {
            return self
                .name("a type", Highlight::Type)
                .map(TypeExpression::Named);
        }
        if heading_follows(self) {
            return self.headed(Generator::Relation);
        }

        let keyword = self.keyword();
        if !self.at_symbol("{") {
            self.error(
                keyword.clone(),
                "a relation type needs its heading: `Relation {...}` for any relation type, or \
                 one such as `Relation {name: Text}`"
                    .to_owned(),
            );
            // Taken as a relation with no attributes, which says nothing more about it.
            return Some(TypeExpression::Relation {
                heading: Vec::new(),
                others: None,
                span: keyword,
            });
        }
        let (heading, rest, end) = self.attribute_types(others)?;
        Some(TypeExpression::Relation {
            heading,
            others: rest,
            span: keyword.start..end,
        })
    }

    /// `Relation heading of p` or `Tuple heading of p`, as `generator` says, where `heading` and
    /// `of` are keywords only before `of` and a name.
    fn headed(&mut self, generator: Generator) -> Option<TypeExpression> {
        let start = self.keyword().start;
        self.keyword();
        self.keyword();
        let parameter = self.name("a parameter name", Highlight::Parameter)?;
        Some(TypeExpression::HeadingOf {
            generator,
            span: start..parameter.span.end,
            parameter,
        })
    }

    /// `{name: Type, ...}`, the heading of a relation type, where a trailing comma is allowed,
    /// and where its closing `}` ends. Where `others` allows it, one of its attributes can be
    /// `...`, for any others, or its only attribute can be named `_`, for an attribute of any
    /// name. An attribute's type can be a relation type, whose heading has every attribute,
    /// named, since an attribute holds relations of one type. Returns the attributes, where the
    /// `...` is, and where the heading ends.
    fn attribute_types(
        &mut self,
        others: Others,
    ) -> Option<(Vec<AttributeType>, Option<Span>, usize)> {
        self.expect_symbol("{")?;

        let mut attributes: Vec<AttributeType> = Vec::new();
        let mut rest: Option<Span> = None;
        while !self.at_symbol("}") {
            if self.at_symbol("...") {
                let at = self.bump();
                match (others, &rest) {
                    (Others::Allowed, None) => rest = Some(at),
                    (Others::Allowed, Some(_)) => self.error(
                        at,
                        "this heading already has `...`; it can have only one".to_owned(),
                    ),
                    (Others::Nested, _) => self.error(
                        at,
                        "an attribute's relation type has every attribute, so it can't have \
                         `...`"
                            .to_owned(),
                    ),
                    (Others::Literal, _) => self.error(
                        at,
                        "a relation literal's heading has every attribute, so it can't have \
                         `...`"
                            .to_owned(),
                    ),
                    (Others::Procedure, _) => self.error(
                        at,
                        "a procedure type names every parameter, so it can't have `...`".to_owned(),
                    ),
                    (Others::Tuple, _) => self.error(
                        at,
                        "a tuple type names every attribute, so it can't have `...`".to_owned(),
                    ),
                    (Others::Representation, _) => self.error(
                        at,
                        "a possible representation names every component, so it can't have \
                         `...`"
                            .to_owned(),
                    ),
                }
                if !self.eat_symbol(",") {
                    break;
                }
                continue;
            }
            let name = if self.word_at(0) == Some("_") {
                self.any_name(others)
            } else {
                self.name("an attribute name", Highlight::Parameter)?
            };
            self.expect_symbol(":")?;
            let ty = self.type_with(Others::Nested)?;
            if attributes.iter().any(|other| other.name.text == name.text) {
                self.error(
                    name.span.clone(),
                    format!(
                        "this heading already has an attribute named `{}`",
                        name.text
                    ),
                );
            }

            let keys = if matches!(others, Others::Representation) {
                self.keys()?
            } else {
                Vec::new()
            };
            let span = name.span.start..keys.last().map_or(ty.span().end, |key| key.span.end);
            attributes.push(AttributeType {
                name,
                ty,
                keys,
                span,
            });
            if !self.eat_symbol(",") {
                break;
            }
        }
        let end = self.expect_symbol("}")?.end;

        // `_` is the heading's only attribute, whatever its name, so the heading can't have
        // others, named or `...`.
        if let Some(any) = attributes
            .iter()
            .find(|attribute| attribute.name.text == "_")
            && (attributes.len() > 1 || rest.is_some())
        {
            self.error(
                any.name.span.clone(),
                "`_` stands for a heading's only attribute, so this heading can't have others"
                    .to_owned(),
            );
        }

        Some((attributes, rest, end))
    }

    /// `_` as an attribute's name in a heading, for an attribute of any name, which only a
    /// heading that can have `...` can have.
    fn any_name(&mut self, others: Others) -> Name {
        let span = self.bump();
        self.mark(&span, Highlight::Parameter);
        let message = match others {
            Others::Allowed => None,
            Others::Nested => {
                Some("an attribute's relation type names every attribute, so it can't have `_`")
            }
            Others::Literal => {
                Some("a relation literal's heading names every attribute, so it can't have `_`")
            }
            Others::Procedure => {
                Some("a procedure type names every parameter, so it can't have `_`")
            }
            Others::Tuple => Some("a tuple type names every attribute, so it can't have `_`"),
            Others::Representation => {
                Some("a possible representation names every component, so it can't have `_`")
            }
        };
        if let Some(message) = message {
            self.error(span.clone(), message.to_owned());
        }
        Name {
            text: "_".to_owned(),
            span,
        }
    }

    /// An optional mode. A mode word is a keyword only when what follows it can't be read any
    /// other way: a name, or in a call's arguments, where `literal_may_follow`, a literal. In
    /// `{out: Text}` and in the shorthand `{out}`, `out` is a name.
    fn mode(&mut self, literal_may_follow: bool) -> Mode {
        let mode = match self.word_at(0) {
            Some("out") => Mode::Out,
            Some("var") => Mode::Var,
            Some("const") => Mode::Const,
            _ => return Mode::default(),
        };
        let follows = match self.tokens.get(self.pos + 1).map(|t| t.kind) {
            Some(TokenKind::Word) => true,
            Some(
                TokenKind::Integer
                | TokenKind::Rational
                | TokenKind::Approximate
                | TokenKind::Text
                | TokenKind::UnterminatedText
                | TokenKind::Binary
                | TokenKind::UnterminatedBinary,
            ) => literal_may_follow,
            _ => false,
        };
        if !follows {
            return Mode::default();
        }

        self.keyword();
        mode
    }

    /// `[ statement ... ]`, or where `valued`, as for a function's body, `[ statement ... value ]`,
    /// whose value is an expression with no `;` after it. A value at the end of any other block is
    /// reported, but kept, so that it is still checked.
    fn block(&mut self, valued: bool) -> Option<Block> {
        let start = self.expect_symbol("[")?.start;

        let mut statements = Vec::new();
        let mut value = None;
        while self.peek().is_some() && !self.at_symbol("]") {
            let first = self.pos;
            match self.element() {
                Some(Element::Statement(statement)) => statements.push(statement),
                Some(Element::Value(expression)) if self.at_symbol("]") => {
                    if !valued {
                        self.error(
                            expression.span(),
                            "only a function's body ends with a value".to_owned(),
                        );
                    }
                    value = Some(expression);
                }
                Some(Element::Value(expression)) if self.at_symbol(";") => {
                    self.error(
                        expression.span(),
                        "an expression on its own isn't a statement".to_owned(),
                    );
                    self.bump();
                }
                Some(Element::Value(_)) => {
                    self.expected("`]`");
                    self.recover_statement(first);
                }
                None => self.recover_statement(first),
            }
        }
        let end = self.expect_symbol("]")?.end;

        Some(Block {
            statements,
            value,
            span: start..end,
        })
    }

    /// The next statement of a block, or the value it ends with, which is an expression where no
    /// statement starts. An `if` starts either, which only what follows its `then` tells apart.
    fn element(&mut self) -> Option<Element> {
        // Any word followed by `:=` is an assignment, even one spelled like a keyword.
        let word = self.word_at(0);
        if word.is_some() && self.symbol_at(1, ":=") {
            return self
                .assignment()
                .map(|assignment| Element::Statement(Statement::Assignment(assignment)));
        }

        let statement = match word {
            Some("call") => self.call().map(Statement::Call),
            // Kept in step with `statement_follows`.
            Some("var") => self.local().map(Statement::Local),
            Some("const") => self.constant().map(Statement::Constant),
            Some("if") if self.operand_follows() => return self.if_element(),
            Some("while") => self.while_loop().map(Statement::Loop),
            Some("loop") => self.loop_while().map(Statement::Loop),
            Some(word @ ("break" | "continue")) => self.jump(word),
            Some("transaction") if self.symbol_at(1, "[") => {
                self.transaction().map(Statement::Transaction)
            }
            Some("commit") if self.symbol_at(1, ";") => Some(self.commit()),
            Some(word) if SHORTHANDS.contains(&word) && self.word_follows() => {
                self.shorthand(word).map(Statement::Assignment)
            }
            Some(word) if UNSUPPORTED_STATEMENTS.contains(&word) => {
                let span = self.here();
                self.unsupported(span, &format!("`{word}` statements"));
                None
            }
            _ => return self.expression().map(Element::Value),
        };
        statement.map(Element::Statement)
    }

    /// `target := value;`
    fn assignment(&mut self) -> Option<Assignment> {
        let target = self.name("a variable", Highlight::Variable)?;
        self.bump(); // the `:=`
        let value = self.expression()?;
        let end = self.expect_symbol(";")?.end;

        Some(Assignment {
            span: target.span.start..end,
            target,
            value,
            shorthand: None,
        })
    }

    /// One of Date's shorthands for an assignment of a relation, as a statement, whose keyword,
    /// `word`, starts it, written as the assignment it stands for (see
    /// [`Parser::shorthand_value`]).
    fn shorthand(&mut self, word: &str) -> Option<Assignment> {
        let keyword = self.keyword();
        let start = keyword.start;
        let target = self.name("a variable", Highlight::Variable)?;
        let kind = shorthand_kind(word);
        let value = self.shorthand_value(kind, &keyword, &target)?;
        let end = self.expect_symbol(";")?.end;

        Some(Assignment {
            span: start..end,
            target,
            value,
            shorthand: Some(Shorthand { kind, keyword }),
        })
    }

    /// The rest of one of Date's shorthands for an assignment of a relation to `target`, after
    /// the target, written at `keyword`, as the value it gives the target: `insert T r` as `T
    /// union r`, `d_insert` with `d_union`; `delete T x`, where `x` is a `where`, `matching`, or
    /// `not matching`, which picks the tuples to delete, as `T minus (T x)`, and `delete T` as `T
    /// minus T`; `i_delete T matching r` as that `delete`; and `update T x replace {…}` as `(T
    /// minus (T x)) union (T x replace {…})`, or, without `x`, `T replace {…}`. The nodes it
    /// makes have spans of their own: the shorthand's from its keyword, and, in an `update`, the
    /// `minus`'s, its keyword's.
    fn shorthand_value(
        &mut self,
        kind: ShorthandKind,
        keyword: &Span,
        target: &Name,
    ) -> Option<Expression> {
        let start = keyword.start;
        let name = || Expression::Name(target.clone());
        let picks = |expression: &Expression, matching_only: bool| match expression {
            Expression::Where { operand, .. } => {
                !matching_only
                    && matches!(operand.as_ref(), Expression::Name(n) if n.span == target.span)
            }
            Expression::Restriction { operator, left, .. } => {
                (*operator == Restrictor::Matching
                    || (!matching_only && *operator == Restrictor::NotMatching))
                    && matches!(left.as_ref(), Expression::Name(n) if n.span == target.span)
            }
            _ => false,
        };
        let without = |picked: Expression, keyword: Span, span: Span| Expression::Restriction {
            operator: Restrictor::Minus,
            left: Box::new(name()),
            right: Box::new(picked),
            keyword,
            span,
        };

        Some(match kind {
            ShorthandKind::Insert | ShorthandKind::DisjointInsert => {
                let operand = self.expression()?;
                let end = operand.span().end;
                let relation = Expression::AsRelation {
                    operand: Box::new(operand),
                    shorthand: kind,
                    span: keyword.clone(),
                };
                Expression::Combination {
                    operator: if kind == ShorthandKind::Insert {
                        Combiner::Union
                    } else {
                        Combiner::DisjointUnion
                    },
                    keyword: keyword.clone(),
                    span: start..end,
                    operands: vec![name(), relation],
                }
            }
            ShorthandKind::Delete
                if self.at_symbol(";") || self.at_symbol(",") || self.at_symbol("}") =>
            {
                without(name(), keyword.clone(), start..target.span.end)
            }
            ShorthandKind::Delete | ShorthandKind::IncludedDelete => {
                let picked = self.chain_from(name())?;
                let matching_only = kind == ShorthandKind::IncludedDelete;
                if !picks(&picked, matching_only) {
                    self.error(
                        picked.span(),
                        if matching_only {
                            format!("`i_delete` takes `matching` after `{}`", target.text)
                        } else {
                            format!(
                                "`delete` takes `where`, `matching`, or `not matching` after \
                                 `{}`, or nothing",
                                target.text
                            )
                        },
                    );
                    return None;
                }
                let span = start..picked.span().end;
                let picked = match picked {
                    Expression::Restriction {
                        operator,
                        left,
                        right,
                        keyword: written,
                        span,
                    } => Expression::Restriction {
                        operator,
                        left,
                        right: Box::new(Expression::AsRelation {
                            operand: right,
                            shorthand: kind,
                            span: keyword.clone(),
                        }),
                        keyword: written,
                        span,
                    },
                    other => other,
                };
                without(picked, keyword.clone(), span)
            }
            ShorthandKind::Update => {
                let changed = self.chain_from(name())?;
                let Expression::Replace { operand, .. } = &changed else {
                    self.error(
                        changed.span(),
                        format!("`update` takes `replace` after `{}`", target.text),
                    );
                    return None;
                };
                match operand.as_ref() {
                    Expression::Name(n) if n.span == target.span => changed,
                    picked if picks(picked, false) => {
                        let picked = picked.clone();
                        Expression::Combination {
                            operator: Combiner::Union,
                            keyword: keyword.clone(),
                            span: start..changed.span().end,
                            operands: vec![
                                without(picked, keyword.clone(), keyword.clone()),
                                changed,
                            ],
                        }
                    }
                    other => {
                        self.error(
                            other.span(),
                            format!(
                                "`update` takes `where`, `matching`, or `not matching` after \
                                 `{}`, or nothing, before its `replace`",
                                target.text
                            ),
                        );
                        return None;
                    }
                }
            }
        })
    }

    /// `var name: Type;`, `var name: Type := value;`, or `var name = value;`
    fn local(&mut self) -> Option<Local> {
        let start = self.keyword().start;
        let name = self.name("a variable name", Highlight::Variable)?;
        let ty = if self.eat_symbol(":") {
            Some(self.type_expression()?)
        } else {
            None
        };
        let keys = self.keys()?;
        let value = if self.eat_symbol(":=") {
            Some(self.expression()?)
        } else {
            None
        };

        // A variable with neither a type nor a value could have its type inferred from how it
        // is used, which is valid Detour that isn't handled yet.
        if ty.is_none() && value.is_none() && self.at_symbol(";") {
            self.unsupported(name.span, "variables without a type or a value");
            return None;
        }
        let end = self.expect_symbol(";")?.end;

        Some(Local {
            name,
            ty,
            keys,
            value,
            span: start..end,
        })
    }

    /// The keys after the type of a variable, a constant, or a component, if any: `key {a, b}`,
    /// each naming its attributes once, where `key` is a keyword before `{`.
    fn keys(&mut self) -> Option<Vec<Key>> {
        let mut keys = Vec::new();
        while self.word_at(0) == Some("key") && self.symbol_at(1, "{") {
            let start = self.keyword().start;
            self.expect_symbol("{")?;
            let mut attributes: Vec<Name> = Vec::new();
            while !self.at_symbol("}") {
                let name = self.name("an attribute name", Highlight::Parameter)?;
                if attributes.iter().any(|other| other.text == name.text) {
                    self.error(
                        name.span.clone(),
                        format!("`{}` is named in this key more than once", name.text),
                    );
                }
                attributes.push(name);
                if !self.eat_symbol(",") {
                    break;
                }
            }
            let end = self.expect_symbol("}")?.end;
            keys.push(Key {
                attributes,
                span: start..end,
            });
        }
        Some(keys)
    }

    /// `const name = value;` or `const name: Type = value;`
    fn constant(&mut self) -> Option<Constant> {
        let start = self.keyword().start;
        let name = self.name("a constant name", Highlight::Variable)?;
        let ty = if self.eat_symbol(":") {
            Some(self.type_expression()?)
        } else {
            None
        };
        let keys = self.keys()?;
        self.expect_symbol("=")?;
        let value = self.expression()?;
        let end = self.expect_symbol(";")?.end;

        Some(Constant {
            name,
            ty,
            keys,
            value,
            span: start..end,
        })
    }

    /// `if c then [ ... ] else if d then [ ... ] else [ ... ];`. Each branch is a block, so an
    /// `else` always belongs to the `if` it follows, and only `else if` chains another branch.
    /// An `if` statement, or the `if` expression a block ends with: after the first `then`, a `[`
    /// starts a statement's branch, and so does a statement without its brackets, which is then
    /// reported; anything else starts an expression's.
    fn if_element(&mut self) -> Option<Element> {
        let start = self.keyword().start;
        let condition = self.expression()?;
        self.expect_keyword("then")?;
        if self.at_symbol("[") || self.statement_follows() {
            self.if_statement(start, condition)
                .map(|statement| Element::Statement(Statement::If(statement)))
        } else {
            self.conditional_rest(start, condition).map(Element::Value)
        }
    }

    /// Whether a statement other than `if` starts here, by its first word, as [`Parser::element`]
    /// tells them apart.
    /// Whether the token after the next one is a word, as the target after a shorthand's keyword
    /// is.
    fn word_follows(&self) -> bool {
        self.tokens.get(self.pos + 1).map(|token| token.kind) == Some(TokenKind::Word)
    }

    fn statement_follows(&self) -> bool {
        match self.word_at(0) {
            Some(_) if self.symbol_at(1, ":=") => true,
            Some(word) => {
                matches!(
                    word,
                    "call" | "var" | "const" | "while" | "loop" | "break" | "continue"
                ) || (word == "transaction" && self.symbol_at(1, "["))
                    || (word == "commit" && self.symbol_at(1, ";"))
                    || (SHORTHANDS.contains(&word) && self.word_follows())
                    || UNSUPPORTED_STATEMENTS.contains(&word)
            }
            None => false,
        }
    }

    /// The rest of an `if` statement that starts at `start`, from the block after the `then` of
    /// its first `condition`.
    fn if_statement(&mut self, start: usize, condition: Expression) -> Option<IfStatement> {
        let mut branches = vec![(condition, self.block(false)?)];
        let otherwise = loop {
            if self.word_at(0) != Some("else") {
                break None;
            }
            self.keyword();
            if self.word_at(0) != Some("if") {
                break Some(self.block(false)?);
            }
            self.keyword();
            let condition = self.expression()?;
            self.expect_keyword("then")?;
            branches.push((condition, self.block(false)?));
        };
        let end = self.expect_symbol(";")?.end;

        Some(IfStatement {
            branches,
            otherwise,
            span: start..end,
        })
    }

    /// `while condition loop [ ... ];` or `while condition loop as name [ ... ];`
    fn while_loop(&mut self) -> Option<Loop> {
        let start = self.keyword().start;
        let condition = self.expression()?;
        self.expect_keyword("loop")?;
        let label = self.loop_label()?;
        let body = self.loop_body(&label)?;
        let end = self.expect_symbol(";")?.end;

        Some(Loop {
            label,
            test: Test::First(condition),
            body,
            span: start..end,
        })
    }

    /// `loop [ ... ] while condition;` or `loop as name [ ... ] while condition;`, or the same
    /// without `while condition`, for a loop that only a `break` ends. The condition is outside
    /// the block, so the body's locals aren't in scope in it.
    fn loop_while(&mut self) -> Option<Loop> {
        let start = self.keyword().start;
        let label = self.loop_label()?;
        let body = self.loop_body(&label)?;
        let test = if self.at_symbol(";") {
            Test::Never
        } else {
            self.expect_keyword("while")?;
            Test::Last(self.expression()?)
        };
        let end = self.expect_symbol(";")?.end;

        Some(Loop {
            label,
            test,
            body,
            span: start..end,
        })
    }

    /// `as name` after `loop`, which names the loop, or nothing. A name already given to a loop
    /// around this one would make `break` and `continue` ambiguous, so it is an error.
    fn loop_label(&mut self) -> Option<Option<Name>> {
        let named = self.word_at(0) == Some("as")
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|token| token.kind == TokenKind::Word);
        if !named {
            return Some(None);
        }
        self.keyword();
        let label = self.name("a loop name", Highlight::Variable)?;
        if self.loops.iter().flatten().any(|name| *name == label.text) {
            self.error(
                label.span.clone(),
                format!("a loop around this one is already named `{}`", label.text),
            );
        }

        Some(Some(label))
    }

    /// A loop's block, inside which `break` and `continue` can be used, and can name the loop
    /// by its `label`, if it has one.
    fn loop_body(&mut self, label: &Option<Name>) -> Option<Block> {
        self.loops
            .push(label.as_ref().map(|label| label.text.clone()));
        let body = self.block(false);
        self.loops.pop();

        body
    }

    /// `transaction [ ... ];`. A `break` or `continue` inside can't leave it, since a
    /// transaction ends only at the end of its block, or at a `commit`.
    fn transaction(&mut self) -> Option<Transaction> {
        let keyword = self.keyword();
        let outer = self.transaction.replace(self.loops.len());
        let body = self.block(false);
        self.transaction = outer;
        let body = body?;
        let end = self.expect_symbol(";")?.end;

        Some(Transaction {
            span: keyword.start..end,
            keyword,
            body,
        })
    }

    /// `commit;`, which only a transaction can hold.
    fn commit(&mut self) -> Statement {
        let keyword = self.keyword();
        let end = self.bump().end; // the `;`
        if self.transaction.is_none() {
            self.error(
                keyword.clone(),
                "`commit` can only be used inside a transaction".to_owned(),
            );
        }
        Statement::Commit(keyword.start..end)
    }

    /// `break;`, `continue;`, `break name;`, or `continue name;`, where `word` is `break` or
    /// `continue`. Only a loop can hold one, and only a loop around it can be named, inside the
    /// innermost transaction around it, if any.
    fn jump(&mut self, word: &str) -> Option<Statement> {
        let keyword = self.keyword();
        let inside = self.transaction.unwrap_or(0);
        let leaving = "can't leave a transaction, which ends only at the end of its block or at \
                       a `commit`";
        if self.loops.is_empty() {
            self.error(
                keyword.clone(),
                format!("`{word}` can only be used inside a loop"),
            );
        } else if self.loops.len() == inside {
            self.error(keyword.clone(), format!("`{word}` {leaving}"));
        }

        let label = if self.at_symbol(";") {
            None
        } else {
            let label = self.name("a loop name or `;`", Highlight::Variable)?;
            let named =
                |loops: &[Option<String>]| loops.iter().flatten().any(|name| *name == label.text);
            if named(&self.loops[inside..]) || self.loops.len() == inside {
                // A loop it can reach, or a jump already reported as leaving a transaction.
            } else if named(&self.loops[..inside]) {
                self.error(
                    label.span.clone(),
                    format!("`{word} {}` {leaving}", label.text),
                );
            } else if !self.loops.is_empty() {
                self.error(
                    label.span.clone(),
                    format!(
                        "there is no loop named `{}` around this `{word}`",
                        label.text
                    ),
                );
            }
            Some(label)
        };
        let end = self.expect_symbol(";")?.end;

        let jump = Jump {
            label,
            span: keyword.start..end,
        };
        Some(match word {
            "break" => Statement::Break(jump),
            _ => Statement::Continue(jump),
        })
    }

    /// `call name{arguments};`
    fn call(&mut self) -> Option<Call> {
        let start = self.keyword().start;
        let name = self.name("a procedure name", Highlight::Function)?;
        let (arguments, _) = self.arguments(&name)?;
        let end = self.expect_symbol(";")?.end;

        Some(Call {
            name,
            arguments,
            span: start..end,
        })
    }

    /// `{mode name: value, ...}`, the arguments of a call of `called`, where each name can be left
    /// out and a trailing comma is allowed, and where the closing `}` ends.
    ///
    /// An argument can give a relation's values for each of its tuples, with `per`, which is
    /// short for `extend`: `value per relation` is `relation extend {called := value}`, whose new
    /// attribute is named after what is called, as an aggregate's attribute is. `per` is the
    /// loosest thing in an argument, and a keyword only where an operand follows it.
    fn arguments(&mut self, called: &Name) -> Option<(Vec<Argument>, usize)> {
        self.expect_symbol("{")?;

        let mut arguments = Vec::new();
        while !self.at_symbol("}") {
            let start = self.here().start;
            let mode = self.mode(true);
            let name = if self.word_at(0).is_some() && self.symbol_at(1, ":") {
                let name = self.name("an argument name", Highlight::Parameter)?;
                self.bump(); // the `:`
                Some(name)
            } else {
                None
            };
            let mut value = self.expression()?;
            if self.word_at(0) == Some("per") && self.operand_follows() {
                let keyword = self.keyword();
                let attribute = Name {
                    text: called.text.clone(),
                    span: keyword,
                };
                let relation = self.expression()?;
                value = Expression::Extend {
                    span: start..relation.span().end,
                    operand: Box::new(relation),
                    attributes: vec![Computed {
                        attribute,
                        value,
                        shorthand: None,
                    }],
                };
            }

            let span = start..value.span().end;
            arguments.push(Argument {
                mode,
                name,
                value,
                span,
            });
            if !self.eat_symbol(",") {
                break;
            }
        }
        let end = self.expect_symbol("}")?.end;

        Some((arguments, end))
    }

    /// An expression, with its operators applied by precedence, from tightest to loosest:
    ///
    /// | operators                                   | associativity |
    /// |---------------------------------------------|---------------|
    /// | `.`, an attribute of a tuple                | left          |
    /// | unary `+`, `-`, and `image`                 | right         |
    /// | `*`, `/`, `div`, `mod`                      | left          |
    /// | `+`, `-`                                    | left          |
    /// | `||`                                        | left          |
    /// | `group`, `ungroup`, `where`, the chain      | left          |
    /// | `=`, `<>`, `<`, `<=`, `>`, `>=`, `in`       | none          |
    /// | `not`                                       | right         |
    /// | `and`                                       | left          |
    /// | `or`, `xor`                                 | left          |
    /// | `implies`                                   | none          |
    ///
    /// A comparison takes no other comparison as an operand without parentheses, since
    /// `a < b < c` would compare a Boolean with `c`, and an implication takes no other
    /// implication, since readers group `a implies b implies c` in different ways.
    ///
    /// An `if` expression is looser still: its branches extend as far as they can, so it is an
    /// operand only in parentheses, and `else if` needs no rule of its own.
    ///
    /// Every expression in brackets is parsed from here, so operations on relations can follow
    /// its operands again, even inside a `where`'s condition (see [`Parser::condition`]).
    fn expression(&mut self) -> Option<Expression> {
        self.expression_where_chain_is(true)
    }

    /// A `where`'s condition: an expression up to the next operation on relations, which ends
    /// it, so that the operation applies to the `where`'s result. The comparisons and the
    /// logical operators, which are looser than the operations on relations, are all part of
    /// the condition.
    fn condition(&mut self) -> Option<Expression> {
        self.expression_where_chain_is(false)
    }

    /// An expression, where `chain` says whether operations on relations can follow its
    /// operands outside brackets.
    fn expression_where_chain_is(&mut self, chain: bool) -> Option<Expression> {
        let outer = std::mem::replace(&mut self.chain, chain);
        let expression = self.loosest();
        self.chain = outer;
        expression
    }

    /// An `if` expression, or an implication.
    fn loosest(&mut self) -> Option<Expression> {
        if self.word_at(0) == Some("if") && self.operand_follows() {
            return self.conditional();
        }

        let left = self.logical(DISJUNCTIONS)?;
        let Some(operator) = self.binary_operator(&[BinaryOperator::Implies]) else {
            return Some(left);
        };
        let right = self.logical(DISJUNCTIONS)?;

        if self.word_at(0) == Some("implies") {
            let span = self.here();
            self.error(
                span,
                "`implies` doesn't chain; add parentheses, as in `a implies (b implies c)`"
                    .to_owned(),
            );
            return None;
        }

        Some(Expression::Binary {
            operator,
            span: left.span().start..right.span().end,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    /// `if condition then value else otherwise`, where `then` and `else` are keywords.
    fn conditional(&mut self) -> Option<Expression> {
        let start = self.keyword().start;
        let condition = self.expression()?;
        self.expect_keyword("then")?;
        self.conditional_rest(start, condition)
    }

    /// The rest of an `if` expression that starts at `start`, after the `then` of its
    /// `condition`: `value else otherwise`.
    fn conditional_rest(&mut self, start: usize, condition: Expression) -> Option<Expression> {
        let then = self.expression()?;
        self.expect_keyword("else")?;
        let otherwise = self.expression()?;

        Some(Expression::If {
            span: start..otherwise.span().end,
            condition: Box::new(condition),
            then: Box::new(then),
            otherwise: Box::new(otherwise),
        })
    }

    /// Consumes `word` as a keyword, or reports that it is missing.
    fn expect_keyword(&mut self, word: &str) -> Option<Span> {
        if self.word_at(0) == Some(word) {
            Some(self.keyword())
        } else {
            self.expected(&format!("`{word}`"));
            None
        }
    }

    /// The `or` and `xor` operations, made of `and` operations, or the `and` operations, made of
    /// negations: `operators` is [`DISJUNCTIONS`] or `and`.
    fn logical(&mut self, operators: &[BinaryOperator]) -> Option<Expression> {
        let operand = |parser: &mut Self| {
            if operators == DISJUNCTIONS {
                parser.logical(&[BinaryOperator::And])
            } else {
                parser.negation()
            }
        };

        let mut left = operand(self)?;
        while let Some(operator) = self.binary_operator(operators) {
            let right = operand(self)?;
            let span = left.span().start..right.span().end;
            left = Expression::Binary {
                operator,
                left: Box::new(left),
                right: Box::new(right),
                span,
            };
        }

        Some(left)
    }

    /// `not operand`, or a comparison. `not` is the operator only where an operand follows it,
    /// so that it can still be a name: in `not < 3`, it is the variable `not`.
    fn negation(&mut self) -> Option<Expression> {
        if self.word_at(0) != Some("not") || !self.operand_follows() {
            return self.comparison();
        }
        let start = self.keyword().start;
        let operand = self.negation()?;

        Some(Expression::Unary {
            operator: UnaryOperator::Not,
            span: start..operand.span().end,
            operand: Box::new(operand),
        })
    }

    /// Whether the token after the current one can begin an operand.
    fn operand_follows(&self) -> bool {
        self.operand_at(1)
    }

    /// Whether the token `n` places on can start an operand.
    fn operand_at(&self, n: usize) -> bool {
        match self.tokens.get(self.pos + n) {
            Some(token) => match token.kind {
                TokenKind::Word
                | TokenKind::Integer
                | TokenKind::Rational
                | TokenKind::Approximate
                | TokenKind::Text
                | TokenKind::UnterminatedText
                | TokenKind::Binary
                | TokenKind::UnterminatedBinary => true,
                TokenKind::Symbol => matches!(self.text(token), "(" | "+" | "-" | "{"),
                _ => false,
            },
            None => false,
        }
    }

    /// The comparisons, which don't chain.
    const COMPARISONS: [BinaryOperator; 6] = [
        BinaryOperator::Equal,
        BinaryOperator::NotEqual,
        BinaryOperator::Less,
        BinaryOperator::LessOrEqual,
        BinaryOperator::Greater,
        BinaryOperator::GreaterOrEqual,
    ];

    /// A comparison of two operands, or just one operand.
    fn comparison(&mut self) -> Option<Expression> {
        let left = self.relational()?;
        let compared = if self.membership_follows() {
            let keyword = self.keyword();
            let right = self.relational()?;
            Expression::Membership {
                span: left.span().start..right.span().end,
                element: Box::new(left),
                relation: Box::new(right),
                keyword,
            }
        } else if let Some(operator) = self.binary_operator(&Self::COMPARISONS) {
            let right = self.relational()?;
            Expression::Binary {
                operator,
                span: left.span().start..right.span().end,
                left: Box::new(left),
                right: Box::new(right),
            }
        } else {
            return Some(left);
        };

        let another = self.membership_follows()
            || self.peek().is_some_and(|token| {
                let text = self.text(token);
                Self::COMPARISONS.iter().any(|c| c.symbol() == text)
            });
        if another {
            let span = self.here();
            self.error(
                span,
                "comparisons don't chain; join them with `and`, as in `a < b and b < c`".to_owned(),
            );
            return None;
        }

        Some(compared)
    }

    /// Whether `in` is here as a keyword, which it is only where an operand follows it, as it
    /// follows one.
    fn membership_follows(&self) -> bool {
        self.word_at(0) == Some("in") && self.operand_follows()
    }

    /// The operators below the comparisons at each level of precedence, loosest first.
    const LEVELS: [&'static [BinaryOperator]; 3] = [
        &[BinaryOperator::Concatenate],
        &[BinaryOperator::Add, BinaryOperator::Subtract],
        &[
            BinaryOperator::Multiply,
            BinaryOperator::Quotient,
            BinaryOperator::Divide,
            BinaryOperator::Modulo,
        ],
    ];

    /// The relational chain: operators on relations, applied from left to right, each to
    /// everything before it. Each operator's word is a keyword only where what follows it can
    /// continue the operator: an operand for `join`, `times`, `intersect`, `compose`,
    /// `matching`, `not matching`, `minus`, and `i_minus`, whose right operand is everything up
    /// to the next operator of the chain, a name for `ungroup` and `unwrap`, an operand for
    /// `where`, whose condition is everything up to the next operator of the chain (see
    /// [`Parser::condition`]), and `{` for the others but `tclose`, which takes nothing more, so
    /// it is the operator wherever it follows an operand. Inside a `where`'s condition, outside
    /// brackets, there is no chain, since an operator of the chain ends the condition.
    fn relational(&mut self) -> Option<Expression> {
        let operand = self.binary(0)?;
        if !self.chain {
            return Some(operand);
        }
        self.chain_from(operand)
    }

    /// The relational chain after `operand`, which is its first operand.
    fn chain_from(&mut self, mut operand: Expression) -> Option<Expression> {
        loop {
            let start = operand.span().start;
            let braces = self.symbol_at(1, "{");
            operand = match self.word_at(0) {
                Some(word @ ("group" | "wrap")) if braces => {
                    self.keyword();
                    let verb = if word == "group" {
                        "grouped"
                    } else {
                        "wrapped"
                    };
                    let (attributes, _) = self.attribute_list(verb, As::Never, false)?;
                    self.expect_keyword("as")?;
                    let name = self.name("an attribute name", Highlight::Parameter)?;
                    let span = start..name.span.end;
                    let operand = Box::new(operand);
                    let attributes = attributes.into_iter().map(|a| a.attribute).collect();
                    if word == "group" {
                        Expression::Group {
                            span,
                            operand,
                            attributes,
                            name,
                        }
                    } else {
                        Expression::Wrap {
                            span,
                            operand,
                            attributes,
                            name,
                        }
                    }
                }
                Some(word @ ("ungroup" | "unwrap"))
                    if self.tokens.get(self.pos + 1).map(|t| t.kind) == Some(TokenKind::Word) =>
                {
                    self.keyword();
                    let attribute = self.name("an attribute name", Highlight::Parameter)?;
                    let span = start..attribute.span.end;
                    let operand = Box::new(operand);
                    if word == "ungroup" {
                        Expression::Ungroup {
                            span,
                            operand,
                            attribute,
                        }
                    } else {
                        Expression::Unwrap {
                            span,
                            operand,
                            attribute,
                        }
                    }
                }
                Some("where") if self.operand_follows() => {
                    let keyword = self.keyword();
                    let condition = self.condition()?;
                    Expression::Where {
                        span: start..condition.span().end,
                        keyword,
                        operand: Box::new(operand),
                        condition: Box::new(condition),
                    }
                }
                Some("tclose") => {
                    let keyword = self.keyword();
                    Expression::Tclose {
                        span: start..keyword.end,
                        operand: Box::new(operand),
                    }
                }
                Some("project") if braces => {
                    self.keyword();
                    let (attributes, close) =
                        self.attribute_list("projected", As::Optional, true)?;
                    Expression::Project {
                        span: start..close.end,
                        operand: Box::new(operand),
                        attributes,
                    }
                }
                Some("remove") if braces => {
                    self.keyword();
                    let (attributes, close) = self.attribute_list("removed", As::Never, false)?;
                    Expression::Remove {
                        span: start..close.end,
                        operand: Box::new(operand),
                        attributes: attributes.into_iter().map(|a| a.attribute).collect(),
                    }
                }
                Some("rename") if braces => {
                    self.keyword();
                    let (attributes, close) = self.attribute_list("renamed", As::Always, false)?;
                    Expression::Rename {
                        span: start..close.end,
                        operand: Box::new(operand),
                        attributes,
                    }
                }
                Some(word) if Combiner::written(word).is_some() && self.operand_follows() => {
                    let operator = Combiner::written(word).expect("a combiner's keyword");
                    let keyword = self.keyword();
                    let right = self.binary(0)?;
                    Expression::Combination {
                        operator,
                        keyword,
                        span: start..right.span().end,
                        operands: vec![operand, right],
                    }
                }
                Some(word @ ("matching" | "minus" | "i_minus")) if self.operand_follows() => {
                    let operator = match word {
                        "matching" => Restrictor::Matching,
                        "minus" => Restrictor::Minus,
                        _ => Restrictor::IncludedMinus,
                    };
                    let keyword = self.keyword();
                    self.restriction(operand, operator, keyword)?
                }
                Some("not") if self.word_at(1) == Some("matching") && self.operand_at(2) => {
                    let keyword = self.keyword();
                    let keyword = keyword.start..self.keyword().end;
                    self.restriction(operand, Restrictor::NotMatching, keyword)?
                }
                Some(word @ ("extend" | "replace")) if braces => {
                    self.keyword();
                    let verb = if word == "extend" {
                        "extended"
                    } else {
                        "replaced"
                    };
                    let (attributes, close) = self.computed_list(verb, word == "replace")?;
                    let span = start..close.end;
                    let operand = Box::new(operand);
                    if word == "extend" {
                        Expression::Extend {
                            operand,
                            attributes,
                            span,
                        }
                    } else {
                        Expression::Replace {
                            operand,
                            attributes,
                            span,
                        }
                    }
                }
                _ => return Some(operand),
            };
        }
    }

    /// The rest of `left matching right`, or of `not matching`, `minus`, or `i_minus`, once
    /// the operator, written at `keyword`, has been read: the right operand, up to the next
    /// operator of the relational chain.
    fn restriction(
        &mut self,
        left: Expression,
        operator: Restrictor,
        keyword: Span,
    ) -> Option<Expression> {
        let right = self.binary(0)?;
        Some(Expression::Restriction {
            operator,
            keyword,
            span: left.span().start..right.span().end,
            left: Box::new(left),
            right: Box::new(right),
        })
    }

    /// The braces after `extend` or `replace`, and the attributes they give values, at least
    /// one, each once. `verb` says what the operator does to them, for the error when one is
    /// named twice. In `replace`'s, as `shorthands` says, an attribute's new value can be one of
    /// Date's shorthands, `insert pets r` for `pets := pets union r` (see
    /// [`Parser::shorthand_value`]). Returns the attributes, and the closing brace's span.
    fn computed_list(&mut self, verb: &str, shorthands: bool) -> Option<(Vec<Computed>, Span)> {
        self.expect_symbol("{")?;
        let mut attributes: Vec<Computed> = Vec::new();
        loop {
            let word = self.word_at(0).filter(|word| SHORTHANDS.contains(word));
            let shorthand = match word {
                Some(word) if shorthands && self.word_follows() => Some(Shorthand {
                    kind: shorthand_kind(word),
                    keyword: self.keyword(),
                }),
                _ => None,
            };
            let attribute = self.name("an attribute name", Highlight::Parameter)?;
            if attributes
                .iter()
                .any(|other| other.attribute.text == attribute.text)
            {
                self.error(
                    attribute.span.clone(),
                    format!("`{}` is {verb} more than once", attribute.text),
                );
            }
            let value = match &shorthand {
                Some(shorthand) => {
                    self.shorthand_value(shorthand.kind, &shorthand.keyword, &attribute)?
                }
                None => {
                    self.expect_symbol(":=")?;
                    self.expression()?
                }
            };
            attributes.push(Computed {
                attribute,
                value,
                shorthand,
            });
            if !self.eat_symbol(",") || self.at_symbol("}") {
                break;
            }
        }
        let close = self.expect_symbol("}")?;

        Some((attributes, close))
    }

    /// The braces after a relational operator's keyword, and the attributes they name, each
    /// once, with `as` and a new name where `naming` allows or requires one. `verb` says what the
    /// operator does to them, for the error when one is named twice, and `empty` whether the
    /// braces can name none. Returns the attributes, and the closing brace's span.
    fn attribute_list(
        &mut self,
        verb: &str,
        naming: As,
        empty: bool,
    ) -> Option<(Vec<Renaming>, Span)> {
        self.expect_symbol("{")?;
        let mut attributes: Vec<Renaming> = Vec::new();
        if !(empty && self.at_symbol("}")) {
            loop {
                let attribute = self.name("an attribute name", Highlight::Parameter)?;
                if attributes
                    .iter()
                    .any(|other| other.attribute.text == attribute.text)
                {
                    self.error(
                        attribute.span.clone(),
                        format!("`{}` is {verb} more than once", attribute.text),
                    );
                }
                let name = match naming {
                    As::Never => attribute.clone(),
                    As::Optional if self.word_at(0) != Some("as") => attribute.clone(),
                    As::Optional | As::Always => {
                        self.expect_keyword("as")?;
                        self.name("an attribute name", Highlight::Parameter)?
                    }
                };
                attributes.push(Renaming { attribute, name });
                if !self.eat_symbol(",") || self.at_symbol("}") {
                    break;
                }
            }
        }
        let close = self.expect_symbol("}")?;

        Some((attributes, close))
    }

    /// The operators of precedence `level` and tighter, each level grouping to the left.
    fn binary(&mut self, level: usize) -> Option<Expression> {
        let Some(&operators) = Self::LEVELS.get(level) else {
            return self.unary();
        };

        let mut left = self.binary(level + 1)?;
        while let Some(operator) = self.binary_operator(operators) {
            let right = self.binary(level + 1)?;
            let span = left.span().start..right.span().end;
            left = Expression::Binary {
                operator,
                left: Box::new(left),
                right: Box::new(right),
                span,
            };
        }

        Some(left)
    }

    /// The next token, consumed, if it is one of `operators`. `div` and `mod` are keywords here,
    /// where an operator is expected, and names anywhere else.
    fn binary_operator(&mut self, operators: &[BinaryOperator]) -> Option<BinaryOperator> {
        let token = self.peek()?;
        let text = self.text(token);
        let operator = *operators
            .iter()
            .find(|operator| operator.symbol() == text)?;
        match token.kind {
            TokenKind::Word => {
                self.keyword();
            }
            _ => {
                self.bump();
            }
        }

        Some(operator)
    }

    /// `+operand`, `-operand`, `image operand`, or a primary expression. A `+` followed by `{`
    /// isn't a prefix but the start of a sum of the operands in the braces, which is a primary
    /// expression.
    fn unary(&mut self) -> Option<Expression> {
        // `image` is a keyword only where what follows it can start a relation: a name, which
        // a literal, a call, and an operation in braces start with too, or a parenthesis.
        if self.word_at(0) == Some("image")
            && (self.tokens.get(self.pos + 1).map(|t| t.kind) == Some(TokenKind::Word)
                || self.symbol_at(1, "("))
        {
            let keyword = self.keyword();
            let operand = self.unary()?;
            return Some(Expression::Image {
                span: keyword.start..operand.span().end,
                keyword,
                operand: Box::new(operand),
            });
        }

        let operator = if self.at_symbol("+") && !self.symbol_at(1, "{") {
            UnaryOperator::Plus
        } else if self.at_symbol("-") {
            UnaryOperator::Minus
        } else {
            return self.extraction();
        };
        let start = self.bump().start;
        let operand = self.unary()?;

        Some(Expression::Unary {
            operator,
            span: start..operand.span().end,
            operand: Box::new(operand),
        })
    }

    /// `join{a, b, c}`, or the same with `times` or `intersect`: the operands in the braces,
    /// combined.
    fn braced_combination(&mut self) -> Option<Expression> {
        let keyword = self.keyword();
        let operator = Combiner::written(&self.src[keyword.clone()]).expect("a combiner's keyword");
        let (operands, close) = self.operand_list(operator.keyword(), "{", "}", &keyword)?;

        Some(Expression::Combination {
            operator,
            span: keyword.start..close.end,
            keyword,
            operands,
        })
    }

    /// `and{a, b, c}` or `+{a, b, c}`, an operator that is associative and commutative,
    /// applied to the operands in its braces, or `||[a, b, c]`, one that is only associative,
    /// applied to the operands in its brackets. Which types it is associative on is left to the
    /// checker.
    fn nary(&mut self, operator: BinaryOperator) -> Option<Expression> {
        let keyword = if self
            .peek()
            .is_some_and(|token| token.kind == TokenKind::Word)
        {
            self.keyword()
        } else {
            self.bump()
        };
        let (open, close) = if operator.commutative() {
            ("{", "}")
        } else {
            ("[", "]")
        };
        let (operands, end) = self.operand_list(operator.symbol(), open, close, &keyword)?;

        Some(Expression::Nary {
            operator,
            span: keyword.start..end.end,
            keyword,
            operands,
        })
    }

    /// The operands of `operator` between `open` and `close`, separated by commas, at least two.
    /// `keyword` is where the operator is written, for the error when there are fewer. Returns
    /// the operands and the span of `close`.
    fn operand_list(
        &mut self,
        operator: &str,
        open: &str,
        close: &str,
        keyword: &Span,
    ) -> Option<(Vec<Expression>, Span)> {
        self.expect_symbol(open)?;
        let mut operands: Vec<Expression> = Vec::new();
        while !self.at_symbol(close) {
            operands.push(self.expression()?);
            if !self.eat_symbol(",") {
                break;
            }
        }
        let end = self.expect_symbol(close)?;
        if operands.len() < 2 {
            let around = if open == "{" { "braces" } else { "brackets" };
            self.error(
                keyword.clone(),
                format!("`{operator}` in {around} needs at least two operands"),
            );
        }

        Some((operands, end))
    }

    /// A primary followed by any number of `.name`, each the value of an attribute of the tuple
    /// before it, as in `t.at.x`.
    fn extraction(&mut self) -> Option<Expression> {
        let mut operand = self.primary()?;
        while self.at_symbol(".") {
            self.bump();
            let attribute = self.name("an attribute name", Highlight::Parameter)?;
            operand = Expression::Extract {
                span: operand.span().start..attribute.span.end,
                operand: Box::new(operand),
                attribute,
            };
        }
        Some(operand)
    }

    /// A literal, a name, or an expression in parentheses.
    fn primary(&mut self) -> Option<Expression> {
        if self.eat_symbol("(") {
            let inner = self.expression()?;
            self.expect_symbol(")")?;
            return Some(inner);
        }

        let Some((kind, span)) = self.peek().map(|t| (t.kind, t.span.clone())) else {
            self.expected("an expression");
            return None;
        };

        match kind {
            TokenKind::Integer => {
                self.bump();
                let digits = integer_digits(&self.src[span.clone()]).unwrap_or_else(|message| {
                    self.error(span.clone(), message);
                    "0".to_owned()
                });
                Some(Expression::Integer { digits, span })
            }
            TokenKind::Text | TokenKind::UnterminatedText => {
                self.bump();
                let value = self.text_value(&span, kind == TokenKind::Text);
                Some(Expression::Text { value, span })
            }
            TokenKind::Binary | TokenKind::UnterminatedBinary => {
                self.bump();
                let closed = kind == TokenKind::Binary;
                let written = &self.src[span.clone()];
                let inner = &written[2..written.len() - usize::from(closed)];
                let bytes = if written.starts_with('X') {
                    Err("a binary literal's `x` is in lower case".to_owned())
                } else {
                    binary_bytes(inner)
                };
                let bytes = bytes.unwrap_or_else(|message| {
                    self.error(span.clone(), message);
                    Vec::new()
                });
                Some(Expression::BinaryLiteral { bytes, span })
            }
            TokenKind::Approximate => {
                self.bump();
                let digits =
                    approximate_digits(&self.src[span.clone()]).unwrap_or_else(|message| {
                        self.error(span.clone(), message);
                        "0e0".to_owned()
                    });
                Some(Expression::Approximate { digits, span })
            }
            TokenKind::Rational => {
                self.unsupported(span, "rational numbers");
                None
            }
            // `Relation` followed by `{` starts a relation literal.
            TokenKind::Word if &self.src[span.clone()] == "Relation" && self.symbol_at(1, "{") => {
                self.relation_literal()
            }
            // `and`, `or`, or `xor` followed by `{` applies to the operands in the braces, and
            // `||` followed by `[` to those in the brackets, at least two.
            TokenKind::Word
                if self.symbol_at(1, "{")
                    && matches!(&self.src[span.clone()], "and" | "or" | "xor") =>
            {
                let operator = match &self.src[span.clone()] {
                    "and" => BinaryOperator::And,
                    "or" => BinaryOperator::Or,
                    _ => BinaryOperator::Xor,
                };
                self.nary(operator)
            }
            // `+` or `*` followed by `{` applies to the operands in the braces too.
            TokenKind::Symbol
                if self.symbol_at(1, "{") && matches!(&self.src[span.clone()], "+" | "*") =>
            {
                let operator = if &self.src[span.clone()] == "+" {
                    BinaryOperator::Add
                } else {
                    BinaryOperator::Multiply
                };
                self.nary(operator)
            }
            TokenKind::Symbol if &self.src[span.clone()] == "||" && self.symbol_at(1, "[") => {
                self.nary(BinaryOperator::Concatenate)
            }
            // `join`, `times`, `intersect`, `union`, `d_union`, or `xunion` followed by `{`
            // combines the operands in the braces, at least two.
            TokenKind::Word
                if self.symbol_at(1, "{")
                    && Combiner::written(&self.src[span.clone()])
                        .is_some_and(Combiner::has_braces) =>
            {
                self.braced_combination()
            }
            // `{` starts a tuple literal. One written with `Tuple` is still read as one, so that
            // the rest of it can be checked.
            TokenKind::Symbol if &self.src[span.clone()] == "{" => {
                self.tuple_literal().map(Expression::Tuple)
            }
            TokenKind::Word if &self.src[span.clone()] == "Tuple" && self.symbol_at(1, "{") => {
                self.error(
                    span,
                    "a tuple is written without `Tuple`, as in `{name: value}`".to_owned(),
                );
                self.bump();
                self.tuple_literal().map(Expression::Tuple)
            }
            // A name followed by `{` is a call of a function, such as `area{width: 3, height: 4}`.
            TokenKind::Word if self.symbol_at(1, "{") => {
                let name = self.name("a function name", Highlight::Function)?;
                let (arguments, end) = self.arguments(&name)?;
                Some(Expression::Call(Call {
                    span: name.span.start..end,
                    name,
                    arguments,
                }))
            }
            // An `if` expression's branches extend as far as they can, so as an operand it
            // has to be closed off with parentheses.
            TokenKind::Word if &self.src[span.clone()] == "if" && self.operand_follows() => {
                self.error(
                    span,
                    "an `if` expression used as an operand needs parentheses around it".to_owned(),
                );
                None
            }
            TokenKind::Word if matches!(&self.src[span.clone()], "true" | "false") => {
                let value = &self.src[span.clone()] == "true";
                self.keyword();
                Some(Expression::Boolean { value, span })
            }
            TokenKind::Word => {
                let src = self.src;
                self.bump();
                self.mark(&span, Highlight::Variable);
                let text = self.name_text(&src[span.clone()], &span);
                Some(Expression::Name(Name { text, span }))
            }
            _ => {
                self.expected("an expression");
                None
            }
        }
    }

    /// `Relation{ tuple, ... }`, whose heading is inferred from its tuples, or
    /// `Relation {name: Type, ...} { tuple, ... }`, with its heading given, as a relation with
    /// no tuples needs, since there is nothing to infer it from. Each tuple is an expression,
    /// such as a tuple literal. What a heading starts with, `name:`, or the `}` of one with no
    /// attributes, as in `Relation {} {}`, starts a heading, and anything else the tuples.
    fn relation_literal(&mut self) -> Option<Expression> {
        let start = self.keyword().start;
        let starts_heading = self.symbol_at(1, "}")
            || self.symbol_at(1, "...")
            || (self.word_at(1).is_some() && self.symbol_at(2, ":"));
        let heading = if !starts_heading {
            None
        } else {
            let (heading, _, end) = self.attribute_types(Others::Literal)?;
            if !self.at_symbol("{") {
                self.error(
                    start..end,
                    "a relation with no tuples needs its heading, as in `Relation {name: Text} {}`"
                        .to_owned(),
                );
                return None;
            }
            Some(heading)
        };

        self.expect_symbol("{")?;
        let mut tuples = Vec::new();
        while !self.at_symbol("}") {
            tuples.push(self.expression()?);
            if !self.eat_symbol(",") {
                break;
            }
        }
        let end = self.expect_symbol("}")?.end;

        Some(Expression::Relation {
            heading,
            tuples,
            span: start..end,
        })
    }

    /// `{name: value, ...}`, a tuple literal, on its own or one of a relation literal's, where
    /// `{name}` is short for `{name: name}` and a trailing comma is allowed.
    fn tuple_literal(&mut self) -> Option<TupleLiteral> {
        let start = self.expect_symbol("{")?.start;

        let mut attributes: Vec<TupleAttribute> = Vec::new();
        while !self.at_symbol("}") {
            let attribute = if self.word_at(0).is_some() && self.symbol_at(1, ":") {
                let name = self.name("an attribute name", Highlight::Parameter)?;
                self.bump(); // the `:`
                let value = self.expression()?;
                TupleAttribute {
                    span: name.span.start..value.span().end,
                    name,
                    value,
                }
            } else if self.word_at(0).is_some()
                && (self.symbol_at(1, ",") || self.symbol_at(1, "}"))
            {
                let name = self.name("an attribute name", Highlight::Variable)?;
                TupleAttribute {
                    span: name.span.clone(),
                    value: Expression::Name(name.clone()),
                    name,
                }
            } else {
                let span = self.here();
                self.error(
                    span,
                    "say which attribute this value is for, as in `name: value`".to_owned(),
                );
                return None;
            };

            if attributes
                .iter()
                .any(|other| other.name.text == attribute.name.text)
            {
                self.error(
                    attribute.name.span.clone(),
                    format!(
                        "this tuple already has an attribute named `{}`",
                        attribute.name.text
                    ),
                );
            }
            attributes.push(attribute);
            if !self.eat_symbol(",") {
                break;
            }
        }
        let end = self.expect_symbol("}")?.end;

        Some(TupleLiteral {
            attributes,
            span: start..end,
        })
    }

    /// What a text literal stands for: the text between its quotes, with each escape replaced
    /// by the character it stands for (see [`decode_escape`]). `closed` says whether the literal
    /// has its closing quote. An invalid escape is reported and kept as written.
    fn text_value(&mut self, span: &Span, closed: bool) -> String {
        let src = self.src;
        let inner_start = span.start + 1;
        let inner_end = if closed { span.end - 1 } else { span.end };
        let inner = &src[inner_start..inner_end];

        let mut value = String::with_capacity(inner.len());
        let mut rest = inner;
        while let Some(backslash) = rest.find('\\') {
            value.push_str(&rest[..backslash]);

            let escape = &rest[backslash..];
            let at = inner_start + (inner.len() - rest.len()) + backslash;
            let (len, decoded) = decode_escape(escape);
            match decoded {
                Ok(c) => value.push(c),
                Err(message) => {
                    self.error(at..at + len, message);
                    value.push_str(&escape[..len]);
                }
            }

            rest = &escape[len..];
        }
        value.push_str(rest);

        value
    }

    // Recovering from errors.

    /// Skips the rest of a declaration that failed to parse, starting again just after its
    /// first token. It stops after a `;` at the top level, or before a word that starts a
    /// declaration there.
    fn recover_declaration(&mut self, start: usize) {
        self.pos = start + 1;
        let mut depth = 0usize;
        while let Some(token) = self.peek() {
            let (kind, text) = (token.kind, self.text(token));
            // `type` after `for` is `implementation for type`, not a declaration of its own.
            let after_for = self.pos > 0
                && self.tokens.get(self.pos - 1).is_some_and(|before| {
                    before.kind == TokenKind::Word && self.text(before) == "for"
                });
            if depth == 0
                && kind == TokenKind::Word
                && DECLARATION_STARTS.contains(&text)
                && !(text == "type" && after_for)
            {
                break;
            }

            self.pos += 1;
            match (kind, text) {
                (TokenKind::Symbol, "{" | "[") => depth += 1,
                (TokenKind::Symbol, "}" | "]") => depth = depth.saturating_sub(1),
                (TokenKind::Symbol, ";") if depth == 0 => break,
                _ => {}
            }
        }
    }

    /// Skips the rest of a statement that failed to parse, starting again just after its first
    /// token. Every statement ends with `;`, so it stops after a `;` at the block's own level,
    /// or before the `]` that ends the enclosing block.
    fn recover_statement(&mut self, start: usize) {
        self.pos = start + 1;
        let mut depth = 0usize;
        while let Some(token) = self.peek() {
            let (kind, text) = (token.kind, self.text(token));
            if depth == 0 && kind == TokenKind::Symbol && text == "]" {
                break;
            }

            self.pos += 1;
            match (kind, text) {
                (TokenKind::Symbol, "{" | "[") => depth += 1,
                (TokenKind::Symbol, "}" | "]") => depth = depth.saturating_sub(1),
                (TokenKind::Symbol, ";") if depth == 0 => break,
                _ => {}
            }
        }
    }
}

/// The decimal digits of the Integer that the integer literal `text` writes: in decimal, or in
/// the base its prefix names, `0x`, `0o`, `0b`, or `0d`, in either case for a letter digit, with
/// underscores between its digits. Or what is wrong with it.
fn integer_digits(text: &str) -> Result<String, String> {
    let (base, name, digits) = match text.get(..2) {
        Some("0x") => (16, "a hexadecimal", &text[2..]),
        Some("0o") => (8, "an octal", &text[2..]),
        Some("0b") => (2, "a binary", &text[2..]),
        Some("0d") => (10, "a decimal", &text[2..]),
        Some(prefix @ ("0X" | "0O" | "0B" | "0D")) => {
            return Err(format!(
                "a number's prefix is in lower case: `{}`, not `{prefix}`",
                prefix.to_ascii_lowercase()
            ));
        }
        _ => (10, "a decimal", text),
    };
    if digits.is_empty() {
        return Err(format!("{name} number needs at least one digit"));
    }
    // Every letter or digit is one as far as underscores go: one that isn't a digit of the base
    // is reported as that.
    separated(digits, |c| c.is_ascii_alphanumeric())?;
    let mut values = Vec::new();
    for c in digits.chars().filter(|&c| c != '_') {
        match c.to_digit(base) {
            Some(value) => values.push(value),
            None => return Err(format!("`{c}` isn't {name} digit")),
        }
    }

    // The decimal digits, least significant first, multiplied by the base and added to for each
    // digit written, which works for an Integer of any size.
    let mut decimal: Vec<u32> = vec![0];
    for value in values {
        let mut carry = value;
        for digit in &mut decimal {
            let product = *digit * base + carry;
            *digit = product % 10;
            carry = product / 10;
        }
        while carry > 0 {
            decimal.push(carry % 10);
            carry /= 10;
        }
    }
    while decimal.len() > 1 && decimal.last() == Some(&0) {
        decimal.pop();
    }
    Ok(decimal
        .iter()
        .rev()
        .filter_map(|&digit| char::from_digit(digit, 10))
        .collect())
}

/// The bytes that `inner`, what is between a binary literal's quotes, writes: two hexadecimal
/// digits to a byte, in either case, with underscores between whole bytes. Or what is wrong with
/// it.
fn binary_bytes(inner: &str) -> Result<Vec<u8>, String> {
    if let Some(c) = inner.chars().find(|&c| c != '_' && !c.is_ascii_hexdigit()) {
        return Err(format!("`{c}` isn't a hexadecimal digit"));
    }
    let digits: Vec<u8> = inner
        .chars()
        .filter_map(|c| c.to_digit(16))
        .filter_map(|digit| u8::try_from(digit).ok())
        .collect();
    if !digits.len().is_multiple_of(2) {
        return Err("a binary literal has two digits for each byte".to_owned());
    }

    // An underscore must have a whole byte on each side: an even number of digits, at least two,
    // before it, and a digit, not another underscore or the end, after it.
    let misplaced = || "an underscore in a binary literal goes between two whole bytes".to_owned();
    let mut before: usize = 0;
    let mut previous = None;
    for c in inner.chars() {
        if c == '_' {
            if before == 0 || !before.is_multiple_of(2) || previous == Some('_') {
                return Err(misplaced());
            }
        } else {
            before += 1;
        }
        previous = Some(c);
    }
    if previous == Some('_') {
        return Err(misplaced());
    }

    Ok(digits
        .chunks(2)
        .map(|pair| pair[0] * 16 + pair[1])
        .collect())
}

/// The approximate literal `text` without its underscores, which must each be between two
/// digits, or what is wrong with it.
fn approximate_digits(text: &str) -> Result<String, String> {
    separated(text, |c| c.is_ascii_digit())?;
    Ok(text.chars().filter(|&c| c != '_').collect())
}

/// Whether each underscore in the number `text` is between two of what `digit` says are digits,
/// as it must be.
fn separated(text: &str, digit: fn(char) -> bool) -> Result<(), String> {
    let chars: Vec<char> = text.chars().collect();
    let digit = |i: Option<usize>| i.and_then(|i| chars.get(i)).is_some_and(|&c| digit(c));
    for (i, &c) in chars.iter().enumerate() {
        if c == '_' && !(digit(i.checked_sub(1)) && digit(Some(i + 1))) {
            return Err("an underscore in a number goes between two digits".to_owned());
        }
    }
    Ok(())
}

/// Decodes the escape at the start of `escape`, which begins with a backslash. Returns how many
/// bytes the escape takes up, and either the character it stands for or why it isn't valid.
///
/// The escapes are the ones C and Rust share:
///
/// | escape     | character                                                 |
/// |------------|-----------------------------------------------------------|
/// | `\n`       | line feed                                                 |
/// | `\r`       | carriage return                                           |
/// | `\t`       | tab                                                       |
/// | `\0`       | null                                                      |
/// | `\\`       | backslash                                                 |
/// | `\"`       | double quote                                              |
/// | `\'`       | single quote                                              |
/// | `\a`       | bell                                                      |
/// | `\b`       | backspace                                                 |
/// | `\f`       | form feed                                                 |
/// | `\v`       | vertical tab                                              |
/// | `\xHH`     | the ASCII character with code HH, from `\x00` to `\x7F`   |
/// | `\u{H...}` | the Unicode character with code point H..., in 1–6 digits |
///
/// The digits are hexadecimal. C's octal escapes are left out, since `\012` would be hard to
/// tell from `\0` followed by digits. A lone backslash at the end of an unterminated literal is
/// kept as it is, since the missing quote has already been reported.
fn decode_escape(escape: &str) -> (usize, Result<char, String>) {
    let Some(kind) = escape[1..].chars().next() else {
        return (1, Ok('\\'));
    };

    let simple = match kind {
        'n' => Some('\n'),
        'r' => Some('\r'),
        't' => Some('\t'),
        '0' => Some('\0'),
        '\\' | '"' | '\'' => Some(kind),
        'a' => Some('\u{7}'),
        'b' => Some('\u{8}'),
        'f' => Some('\u{c}'),
        'v' => Some('\u{b}'),
        _ => None,
    };
    if let Some(c) = simple {
        return (2, Ok(c));
    }

    match kind {
        'x' => match escape
            .get(2..4)
            .filter(|digits| digits.bytes().all(|b| b.is_ascii_hexdigit()))
        {
            Some(digits) => {
                let code = u8::from_str_radix(digits, 16).expect("two hexadecimal digits");
                if code <= 0x7F {
                    (4, Ok(char::from(code)))
                } else {
                    let message = format!(
                        "`\\x{digits}` is beyond ASCII; write characters past `\\x7F` as `\\u{{...}}`"
                    );
                    (4, Err(message))
                }
            }
            None => (
                2,
                Err("`\\x` must be followed by two hexadecimal digits".to_owned()),
            ),
        },

        'u' => {
            let braced = "`\\u` must be followed by hexadecimal digits in braces, as in `\\u{e9}`";
            let Some(body) = escape[2..].strip_prefix('{') else {
                return (2, Err(braced.to_owned()));
            };
            let Some(close) = body.find('}') else {
                return (2, Err(braced.to_owned()));
            };

            let digits = &body[..close];
            let len = 2 + 1 + close + 1;
            if digits.is_empty()
                || digits.len() > 6
                || !digits.bytes().all(|b| b.is_ascii_hexdigit())
            {
                let message = format!("`\\u{{{digits}}}` needs one to six hexadecimal digits");
                return (len, Err(message));
            }

            let code = u32::from_str_radix(digits, 16).expect("one to six hexadecimal digits");
            match char::from_u32(code) {
                Some(c) => (len, Ok(c)),
                None => (
                    len,
                    Err(format!("`\\u{{{digits}}}` isn't a Unicode character")),
                ),
            }
        }

        other => (
            1 + other.len_utf8(),
            Err(format!("`\\{other}` isn't an escape")),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PRELUDE: &str = include_str!("../../prelude/prelude.detour");
    const HELLO: &str = include_str!("../../../examples/hello.detour");

    /// Each diagnostic's message, with the text it points at.
    fn problems(src: &str) -> Vec<(String, &str)> {
        parse(src)
            .diagnostics
            .into_iter()
            .map(|d| (d.message, &src[d.span]))
            .collect()
    }

    fn problem(message: &str, at: &'static str) -> (String, &'static str) {
        (message.to_owned(), at)
    }

    fn operators(file: &File) -> Vec<&Operator> {
        file.items
            .iter()
            .filter_map(|item| match item {
                Item::Operator(operator) => Some(operator),
                Item::Type(_)
                | Item::Alias(_)
                | Item::Program(_)
                | Item::Global(_)
                | Item::Constant(_)
                | Item::Implementation(_) => None,
            })
            .collect()
    }

    #[test]
    fn the_prelude_and_hello_world_parse_cleanly() {
        assert_eq!(problems(PRELUDE), []);
        assert_eq!(problems(HELLO), []);
    }

    #[test]
    fn the_hello_world_tree() {
        let file = parse(HELLO).file;
        let [Item::Program(program)] = file.items.as_slice() else {
            panic!("expected only the program, got {file:?}");
        };
        assert_eq!(&HELLO[program.keyword.clone()], "program");
        let [parameter] = program.parameters.as_slice() else {
            panic!("expected one parameter, got {:?}", program.parameters);
        };
        assert_eq!(parameter.name.text, "output");
        assert_eq!(parameter.ty, None, "the prelude gives it its type");

        let statements = &program.body.as_ref().unwrap().statements;
        let [Statement::Call(call)] = statements.as_slice() else {
            panic!("expected one call, got {statements:?}");
        };
        assert_eq!(call.name.text, "write_line");
        let [stream, line] = call.arguments.as_slice() else {
            panic!("expected two arguments, got {:?}", call.arguments);
        };
        assert_eq!(
            stream.name.as_ref().map(|name| name.text.as_str()),
            Some("stream")
        );
        assert!(matches!(&stream.value, Expression::Name(name) if name.text == "output"));
        assert_eq!(
            (line.mode, line.name.as_ref().map(|name| name.text.as_str())),
            (Mode::Const, Some("line"))
        );
        assert!(matches!(&line.value, Expression::Text { value, .. } if value == "Hello, world!"));
    }

    #[test]
    fn the_program_declaration() {
        // With a body in a program, and without one in the prelude.
        for src in [
            "program {var exit_code: Integer} [ ];",
            "program {var exit_code: Integer};",
        ] {
            assert_eq!(problems(src), [], "{src}");
            let file = parse(src).file;
            let [Item::Program(program)] = file.items.as_slice() else {
                panic!("expected only the program, got {file:?}");
            };
            let [parameter] = program.parameters.as_slice() else {
                panic!("expected one parameter");
            };
            assert_eq!(parameter.mode, Mode::Var);
            assert_eq!(
                (
                    parameter.name.text.as_str(),
                    parameter.ty.as_ref().map(TypeExpression::text).as_deref()
                ),
                ("exit_code", Some("Integer"))
            );
            assert_eq!(program.body.is_some(), src.contains('['));
            assert_eq!(program.span, 0..src.len());
        }

        // A program's parameter can leave out its type, and its mode, which is then `const`.
        let src = "program {var exit_code, output, out} [ ];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let [Item::Program(program)] = file.items.as_slice() else {
            panic!("expected only the program, got {file:?}");
        };
        let parameters: Vec<(Mode, &str, bool)> = program
            .parameters
            .iter()
            .map(|p| (p.mode, p.name.text.as_str(), p.ty.is_some()))
            .collect();
        assert_eq!(
            parameters,
            [
                (Mode::Var, "exit_code", false),
                (Mode::Const, "output", false),
                (Mode::Const, "out", false)
            ]
        );

        // The program has no name and returns nothing.
        assert_eq!(
            problems("program main{} [ ];"),
            [problem("expected `{`, found `main`", "main")]
        );
        assert_eq!(
            problems("program {} -> Integer [ ];"),
            [problem("expected `[` or `;`, found `->`", "->")]
        );

        // `program` is a keyword only where a declaration starts.
        let src = "procedure program{program: Text} [ call program{program}; ];";
        assert_eq!(problems(src), []);
        assert_eq!(operators(&parse(src).file)[0].name.text, "program");
    }

    #[test]
    fn assignments() {
        // The target can be any name, even one spelled like a keyword.
        let src = "procedure p{} [ x := 1; call := \"a\"; y := x; ];";
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        let assigned: Vec<(&str, &Expression)> = statements
            .iter()
            .map(|statement| match statement {
                Statement::Assignment(a) => (a.target.text.as_str(), &a.value),
                _ => panic!("expected only assignments"),
            })
            .collect();
        assert!(matches!(
            &assigned[..],
            [
                ("x", Expression::Integer { digits, .. }),
                ("call", Expression::Text { value, .. }),
                ("y", Expression::Name(Name { text, .. })),
            ] if digits == "1" && value == "a" && text == "x"
        ));
        let Statement::Assignment(first) = &statements[0] else {
            unreachable!()
        };
        assert_eq!(&src[first.span.clone()], "x := 1;");

        assert_eq!(
            problems("procedure p{} [ x := ; ];"),
            [problem("expected an expression, found `;`", ";")]
        );
    }

    #[test]
    fn local_variables() {
        let src = "procedure p{} [ var a: Integer; var b: Text := \"x\"; var c := a; var := 1; ];";
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        let locals: Vec<(&str, Option<String>, bool)> = statements
            .iter()
            .filter_map(|statement| match statement {
                Statement::Local(local) => Some((
                    local.name.text.as_str(),
                    local.ty.as_ref().map(TypeExpression::text),
                    local.value.is_some(),
                )),
                _ => None,
            })
            .collect();
        assert_eq!(
            locals,
            [
                ("a", Some("Integer".to_owned()), false),
                ("b", Some("Text".to_owned()), true),
                ("c", None, true),
            ]
        );

        // `var :=` assigns to a variable called `var`.
        assert!(matches!(&statements[3], Statement::Assignment(a) if a.target.text == "var"));

        assert_eq!(
            problems("procedure p{} [ var a; ];"),
            [problem(
                "variables without a type or a value aren't supported yet",
                "a"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ var a = 1; ];"),
            [problem("expected `;`, found `=`", "=")]
        );
    }

    #[test]
    fn local_constants() {
        let src = "procedure p{} [ const a = 1; const b = a; const := 2; ];";
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        assert!(matches!(
            &statements[..],
            [
                Statement::Constant(Constant { name: a, value: Expression::Integer { .. }, .. }),
                Statement::Constant(Constant { name: b, value: Expression::Name(_), .. }),
                // `const :=` assigns to a variable called `const`.
                Statement::Assignment(Assignment { target, .. }),
            ] if a.text == "a" && b.text == "b" && target.text == "const"
        ));

        // A constant always has a value, given with `=`, since it is defined rather than
        // assigned.
        assert_eq!(
            problems("procedure p{} [ const a; ];"),
            [problem("expected `=`, found `;`", ";")]
        );
        assert_eq!(
            problems("procedure p{} [ const a := 1; ];"),
            [problem("expected `=`, found `:=`", ":=")]
        );
    }

    /// The expression assigned in `procedure p{} [ x := <src>; ];`, written back out with
    /// parentheses around every operation, to show how it grouped.
    fn grouped(src: &str) -> String {
        fn renamings(attributes: &[Renaming]) -> String {
            let attributes: Vec<String> = attributes
                .iter()
                .map(|a| {
                    if a.name.text == a.attribute.text {
                        a.attribute.text.clone()
                    } else {
                        format!("{} as {}", a.attribute.text, a.name.text)
                    }
                })
                .collect();
            attributes.join(", ")
        }

        fn computed(attributes: &[Computed]) -> String {
            let attributes: Vec<String> = attributes
                .iter()
                .map(|a| format!("{} := {}", a.attribute.text, show(&a.value)))
                .collect();
            attributes.join(", ")
        }

        fn tuple(literal: &TupleLiteral) -> String {
            let attributes: Vec<String> = literal
                .attributes
                .iter()
                .map(|a| format!("{}: {}", a.name.text, show(&a.value)))
                .collect();
            format!("{{{}}}", attributes.join(", "))
        }

        fn show(expression: &Expression) -> String {
            match expression {
                Expression::Integer { digits, .. } | Expression::Approximate { digits, .. } => {
                    digits.clone()
                }
                Expression::Text { value, .. } => format!("{value:?}"),
                Expression::BinaryLiteral { bytes, .. } => format!("{bytes:?}"),
                Expression::Boolean { value, .. } => value.to_string(),
                Expression::Name(name) => name.text.clone(),
                Expression::Group {
                    operand,
                    attributes,
                    name,
                    ..
                } => {
                    let attributes: Vec<&str> =
                        attributes.iter().map(|a| a.text.as_str()).collect();
                    format!(
                        "({} group {{{}}} as {})",
                        show(operand),
                        attributes.join(", "),
                        name.text
                    )
                }
                Expression::Ungroup {
                    operand, attribute, ..
                } => format!("({} ungroup {})", show(operand), attribute.text),
                Expression::Wrap {
                    operand,
                    attributes,
                    name,
                    ..
                } => {
                    let attributes: Vec<&str> =
                        attributes.iter().map(|a| a.text.as_str()).collect();
                    format!(
                        "({} wrap {{{}}} as {})",
                        show(operand),
                        attributes.join(", "),
                        name.text
                    )
                }
                Expression::Unwrap {
                    operand, attribute, ..
                } => format!("({} unwrap {})", show(operand), attribute.text),
                Expression::Extract {
                    operand, attribute, ..
                } => format!("{}.{}", show(operand), attribute.text),
                Expression::Membership {
                    element, relation, ..
                } => format!("({} in {})", show(element), show(relation)),
                Expression::Tclose { operand, .. } => format!("({} tclose)", show(operand)),
                Expression::Where {
                    operand, condition, ..
                } => format!("({} where {})", show(operand), show(condition)),
                Expression::Image { operand, .. } => format!("(image {})", show(operand)),
                Expression::AsRelation { operand, .. } => show(operand),
                Expression::Project {
                    operand,
                    attributes,
                    ..
                } => format!("({} project {{{}}})", show(operand), renamings(attributes)),
                Expression::Remove {
                    operand,
                    attributes,
                    ..
                } => {
                    let attributes: Vec<&str> =
                        attributes.iter().map(|a| a.text.as_str()).collect();
                    format!("({} remove {{{}}})", show(operand), attributes.join(", "))
                }
                Expression::Rename {
                    operand,
                    attributes,
                    ..
                } => format!("({} rename {{{}}})", show(operand), renamings(attributes)),
                Expression::Extend {
                    operand,
                    attributes,
                    ..
                } => format!("({} extend {{{}}})", show(operand), computed(attributes)),
                Expression::Combination {
                    operator, operands, ..
                } => {
                    let operands: Vec<String> = operands.iter().map(show).collect();
                    format!("({} {})", operator.keyword(), operands.join(", "))
                }
                Expression::Restriction {
                    operator,
                    left,
                    right,
                    ..
                } => format!("({} {} {})", show(left), operator.keyword(), show(right)),
                Expression::Nary {
                    operator, operands, ..
                } => {
                    let operands: Vec<String> = operands.iter().map(show).collect();
                    format!("({} {})", operator.symbol(), operands.join(", "))
                }
                Expression::Replace {
                    operand,
                    attributes,
                    ..
                } => format!("({} replace {{{}}})", show(operand), computed(attributes)),
                Expression::Tuple(literal) => tuple(literal),
                Expression::Relation { tuples, .. } => {
                    let tuples: Vec<String> = tuples.iter().map(show).collect();
                    format!("Relation{{{}}}", tuples.join(", "))
                }
                Expression::Call(call) => {
                    let arguments: Vec<String> = call
                        .arguments
                        .iter()
                        .map(|argument| match &argument.name {
                            Some(name) => format!("{}: {}", name.text, show(&argument.value)),
                            None => show(&argument.value),
                        })
                        .collect();
                    format!("{}{{{}}}", call.name.text, arguments.join(", "))
                }
                Expression::Unary {
                    operator: UnaryOperator::Not,
                    operand,
                    ..
                } => format!("(not {})", show(operand)),
                Expression::Unary {
                    operator, operand, ..
                } => format!("({}{})", operator.symbol(), show(operand)),
                Expression::Binary {
                    operator,
                    left,
                    right,
                    ..
                } => format!("({} {} {})", show(left), operator.symbol(), show(right)),
                Expression::If {
                    condition,
                    then,
                    otherwise,
                    ..
                } => format!(
                    "(if {} then {} else {})",
                    show(condition),
                    show(then),
                    show(otherwise)
                ),
            }
        }

        let program = format!("procedure p{{}} [ x := {src}; ];");
        let parsed = parse(&program);
        assert_eq!(parsed.diagnostics, [], "{src}");
        let file = parsed.file;
        let Statement::Assignment(assignment) =
            &operators(&file)[0].body.as_ref().unwrap().statements[0]
        else {
            panic!("expected an assignment");
        };
        show(&assignment.value)
    }

    #[test]
    fn operators_group_by_precedence() {
        assert_eq!(grouped("1 + 2 * 3"), "(1 + (2 * 3))");
        assert_eq!(grouped("(1 + 2) * 3"), "((1 + 2) * 3)");
        assert_eq!(grouped("10 - 4 - 3"), "((10 - 4) - 3)");
        assert_eq!(grouped("a div b mod c"), "((a div b) mod c)");
        assert_eq!(grouped("a / b * 2.5e0"), "((a / b) * 2.5e0)");
        assert_eq!(grouped("-a * -b"), "((-a) * (-b))");
        assert_eq!(grouped("- - +a"), "(-(-(+a)))");
        assert_eq!(
            grouped(r#""a" || "b" || c + 1"#),
            r#"(("a" || "b") || (c + 1))"#
        );

        // `div` and `mod` are operators only where an operator can go.
        assert_eq!(grouped("div div mod"), "(div div mod)");

        // An operation spans its operands.
        let src = "procedure p{} [ x := 1 + (2 * 3); ];";
        let file = parse(src).file;
        let Statement::Assignment(assignment) =
            &operators(&file)[0].body.as_ref().unwrap().statements[0]
        else {
            panic!("expected an assignment");
        };
        assert_eq!(&src[assignment.value.span()], "1 + (2 * 3");
    }

    #[test]
    fn booleans_group_by_precedence() {
        assert_eq!(grouped("a or b and not c"), "(a or (b and (not c)))");
        assert_eq!(grouped("not a = b"), "(not (a = b))");
        assert_eq!(
            grouped("x + 1 < y * 2 and s || t <> u"),
            "(((x + 1) < (y * 2)) and ((s || t) <> u))"
        );
        assert_eq!(grouped("true or false"), "(true or false)");
        assert_eq!(grouped("(a < b) = c"), "((a < b) = c)");

        // `not` is the operator only where an operand follows it.
        assert_eq!(grouped("not not a"), "(not (not a))");
        assert_eq!(grouped("not < 3"), "(not < 3)");
        assert_eq!(grouped("and and or or or"), "((and and or) or or)");

        // `implies` is the loosest of all.
        assert_eq!(
            grouped("a or b implies c and not d"),
            "((a or b) implies (c and (not d)))"
        );
        assert_eq!(
            grouped("(a implies b) implies c"),
            "((a implies b) implies c)"
        );
    }

    #[test]
    fn if_expressions_take_everything_after_them() {
        assert_eq!(
            grouped("if a < b then a else b + 1"),
            "(if (a < b) then a else (b + 1))"
        );
        assert_eq!(
            grouped("if a then 1 else if b then 2 else 3"),
            "(if a then 1 else (if b then 2 else 3))"
        );
        assert_eq!(
            grouped("if if a then b else c then d else e"),
            "(if (if a then b else c) then d else e)"
        );
        assert_eq!(
            grouped("(if a then 1 else 2) + 3"),
            "((if a then 1 else 2) + 3)"
        );
    }

    #[test]
    fn broken_if_expressions_are_reported() {
        assert_eq!(
            problems("procedure p{} [ x := 1 + if a then 2 else 3; ];"),
            [problem(
                "an `if` expression used as an operand needs parentheses around it",
                "if"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ x := if a then 2; ];"),
            [problem("expected `else`, found `;`", ";")]
        );
        assert_eq!(
            problems("procedure p{} [ x := if a 2 else 3; ];"),
            [problem("expected `then`, found `2`", "2")]
        );
    }

    #[test]
    fn if_statements() {
        let src = "procedure p{} [
            if a then [ call q{}; ];
            if a then [ call q{}; ] else [ call r{}; ];
            if a then [ ] else if b then [ call q{}; ] else if c then [ ] else [ call r{}; ];
        ];";
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let shapes: Vec<(usize, bool)> = operators(&file)[0]
            .body
            .as_ref()
            .unwrap()
            .statements
            .iter()
            .map(|statement| match statement {
                Statement::If(i) => (i.branches.len(), i.otherwise.is_some()),
                _ => panic!("expected only if statements"),
            })
            .collect();
        assert_eq!(shapes, [(1, false), (1, true), (3, true)]);

        // Each branch is a block, so `else` takes a block or `if`.
        assert_eq!(
            problems("procedure p{} [ if a then call q{}; ];"),
            [problem("expected `[`, found `call`", "call")]
        );
        assert_eq!(
            problems("procedure p{} [ if a then [ ] else call q{}; ];"),
            [problem("expected `[`, found `call`", "call")]
        );
    }

    #[test]
    fn procedure_types_name_their_parameters() {
        let src = "procedure p{h: Procedure {timer: Timer, count: Integer}, n: Procedure {}} [ ];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let types: Vec<String> = operators(&file)[0]
            .parameters
            .iter()
            .map(|parameter| parameter.ty.text())
            .collect();
        assert_eq!(
            types,
            ["Procedure {count: Integer, timer: Timer}", "Procedure {}"]
        );

        // A procedure type names every parameter.
        assert_eq!(
            problems("procedure p{h: Procedure {a: Integer, ...}} [ ];"),
            [problem(
                "a procedure type names every parameter, so it can't have `...`",
                "..."
            )]
        );
        assert_eq!(
            problems("procedure p{h: Procedure {_: Integer}} [ ];"),
            [problem(
                "a procedure type names every parameter, so it can't have `_`",
                "_"
            )]
        );
    }

    #[test]
    fn tuple_types_name_their_attributes() {
        let src = "procedure p{t: Tuple {name: Text, legs: Integer}, e: Tuple {}} [ ];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let types: Vec<String> = operators(&file)[0]
            .parameters
            .iter()
            .map(|parameter| parameter.ty.text())
            .collect();
        assert_eq!(types, ["Tuple {legs: Integer, name: Text}", "Tuple {}"]);

        // An attribute can be of a tuple type, and a tuple's attribute of a relation type.
        let src = "procedure p{r: Relation {at: Tuple {pets: Relation {name: Text}}}} [ ];";
        assert_eq!(problems(src), []);
        assert_eq!(
            operators(&parse(src).file)[0].parameters[0].ty.text(),
            "Relation {at: Tuple {pets: Relation {name: Text}}}"
        );

        // A tuple type names every attribute.
        assert_eq!(
            problems("procedure p{t: Tuple {a: Integer, ...}} [ ];"),
            [problem(
                "a tuple type names every attribute, so it can't have `...`",
                "..."
            )]
        );
        assert_eq!(
            problems("procedure p{t: Tuple {_: Integer}} [ ];"),
            [problem(
                "a tuple type names every attribute, so it can't have `_`",
                "_"
            )]
        );
    }

    #[test]
    fn a_heading_is_taken_from_a_parameter() {
        let src = "function f{r: Relation {...}, t: Tuple heading of r} -> Tuple heading of r;";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let operator = &operators(&file)[0];
        assert_eq!(operator.parameters[1].ty.text(), "Tuple heading of r");
        assert_eq!(
            operator
                .result
                .as_ref()
                .map(TypeExpression::text)
                .as_deref(),
            Some("Tuple heading of r")
        );

        // `heading` is the word only before a name: here it is a type's name.
        assert_eq!(
            operators(&parse("function f{heading: heading} -> Integer;").file)[0].parameters[0]
                .ty
                .text(),
            "heading"
        );
    }

    #[test]
    fn tuples_are_written_in_braces() {
        assert_eq!(
            grouped("{name: \"Ann\", legs: 2 + 2}"),
            "{name: \"Ann\", legs: (2 + 2)}"
        );
        assert_eq!(grouped("{legs}"), "{legs: legs}");
        assert_eq!(grouped("{}"), "{}");
        assert_eq!(grouped("{at: {x: 1}} = t"), "({at: {x: 1}} = t)");
        assert_eq!(
            grouped("Relation{ {at: {x: 1, y: 2}} }"),
            "Relation{{at: {x: 1, y: 2}}}"
        );
        assert_eq!(grouped("not {a: 1}"), "(not {a: 1})");

        // In a call, an argument in braces is a tuple, a value per tuple included.
        assert_eq!(grouped("f{t: {a: 1}, {b: 2}}"), "f{t: {a: 1}, {b: 2}}");
        assert_eq!(
            grouped("f{ {a: legs} per pets }"),
            "f{(pets extend {f := {a: legs}})}"
        );

        // A relation literal lists tuples, written as literals or not.
        assert_eq!(
            grouped("Relation{p, {a: 1}, f{x}}"),
            "Relation{p, {a: 1}, f{x}}"
        );
        assert_eq!(grouped("Relation {a: Integer} {p}"), "Relation{p}");

        // `Tuple` is the type's word, not the literal's.
        assert_eq!(
            problems("procedure p{} [ x := Tuple{a: 1}; ];"),
            [problem(
                "a tuple is written without `Tuple`, as in `{name: value}`",
                "Tuple"
            )]
        );
    }

    #[test]
    fn global_variables_are_declared_as_local_ones_are() {
        let src = "var left: Integer := 3; var names: Relation {name: Text}; var flag := true;";
        assert_eq!(problems(src), []);
        let globals: Vec<(String, Option<String>, bool)> = parse(src)
            .file
            .items
            .iter()
            .map(|item| match item {
                Item::Global(global) => (
                    global.name.text.clone(),
                    global.ty.as_ref().map(TypeExpression::text),
                    global.value.is_some(),
                ),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            globals,
            [
                ("left".to_owned(), Some("Integer".to_owned()), true),
                (
                    "names".to_owned(),
                    Some("Relation {name: Text}".to_owned()),
                    false
                ),
                ("flag".to_owned(), None, true),
            ]
        );
    }

    #[test]
    fn constants_are_declared_with_their_types_or_without() {
        let src = "const limit = 3; const name: Text = \"Ann\";\n\
                   program {} [ const local: Relation {n: Integer} = Relation{ {n: limit} }; ];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let mut constants: Vec<(String, Option<String>)> = file
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Constant(constant) => Some(constant),
                _ => None,
            })
            .map(|constant| {
                (
                    constant.name.text.clone(),
                    constant.ty.as_ref().map(TypeExpression::text),
                )
            })
            .collect();
        let Some(Item::Program(program)) = file.items.last() else {
            panic!("the program comes last");
        };
        let Some(Statement::Constant(local)) = program.body.as_ref().unwrap().statements.first()
        else {
            panic!("the program declares a constant");
        };
        constants.push((
            local.name.text.clone(),
            local.ty.as_ref().map(TypeExpression::text),
        ));
        assert_eq!(
            constants,
            [
                ("limit".to_owned(), None),
                ("name".to_owned(), Some("Text".to_owned())),
                ("local".to_owned(), Some("Relation {n: Integer}".to_owned())),
            ]
        );
    }

    #[test]
    fn transactions() {
        let src = "procedure p{} [
            transaction [ call q{}; transaction [ commit; ]; if a then [ commit; ]; ];
            while a loop [ transaction [ loop [ break; ]; commit; ]; ];
            transaction := 1;
            commit := 2;
        ];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        let Statement::Transaction(outer) = &statements[0] else {
            panic!("expected a transaction, got {:?}", statements[0]);
        };
        assert!(matches!(
            outer.body.statements[1],
            Statement::Transaction(_)
        ));
        assert!(matches!(statements[2], Statement::Assignment(_)));
        assert!(matches!(statements[3], Statement::Assignment(_)));

        // Only a transaction holds a `commit`, and a `break` or `continue` can't leave one,
        // which ends only at the end of its block or at a `commit`.
        let leaving = "can't leave a transaction, which ends only at the end of its block or at \
                       a `commit`";
        assert_eq!(
            problems(
                "procedure p{} [
                    commit;
                    while a loop as outer [
                        transaction [ break; ];
                        transaction [ continue; ];
                        transaction [ loop [ break outer; ]; ];
                    ];
                ];"
            ),
            [
                problem("`commit` can only be used inside a transaction", "commit"),
                problem(&format!("`break` {leaving}"), "break"),
                problem(&format!("`continue` {leaving}"), "continue"),
                problem(&format!("`break outer` {leaving}"), "outer"),
            ]
        );
    }

    #[test]
    fn loops() {
        let src = "procedure p{} [
            while a loop [ call q{}; if b then [ break; ]; continue; ];
            loop [ call r{}; ] while c;
            while a loop [ loop [ break; ] while b; continue; ];
            loop [ break; ];
        ];";
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let tests: Vec<&str> = operators(&file)[0]
            .body
            .as_ref()
            .unwrap()
            .statements
            .iter()
            .map(|statement| match statement {
                Statement::Loop(l) => match l.test {
                    Test::First(_) => "first",
                    Test::Last(_) => "last",
                    Test::Never => "never",
                },
                _ => panic!("expected only loops"),
            })
            .collect();
        assert_eq!(tests, ["first", "last", "first", "never"]);

        // After a loop's body, either `while` and a condition or nothing.
        assert_eq!(
            problems("procedure p{} [ loop [ ] until c; ];"),
            [problem("expected `while`, found `until`", "until")]
        );

        // `break` and `continue` belong in loops; an `if` doesn't count.
        assert_eq!(
            problems("procedure p{} [ if a then [ break; ]; continue; ];"),
            [
                problem("`break` can only be used inside a loop", "break"),
                problem("`continue` can only be used inside a loop", "continue"),
            ]
        );
        assert_eq!(
            problems("procedure p{} [ loop [ ] until c; ];"),
            [problem("expected `while`, found `until`", "until")]
        );
    }

    #[test]
    fn named_loops() {
        let src = "procedure p{} [
            while a loop as outer [
                loop as inner [
                    if b then [ break outer; ];
                    if c then [ continue outer; ];
                    continue inner;
                ] while d;
            ];
            while a loop as outer [ break outer; ];
        ];";
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let Statement::Loop(outer) = &operators(&file)[0].body.as_ref().unwrap().statements[0]
        else {
            panic!("expected a loop");
        };
        assert_eq!(outer.label.as_ref().unwrap().text, "outer");

        assert_eq!(
            problems("procedure p{} [ while a loop as outer [ break inner; ]; ];"),
            [problem(
                "there is no loop named `inner` around this `break`",
                "inner"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ while a loop as outer [ while b loop as outer [ ]; ]; ];"),
            [problem(
                "a loop around this one is already named `outer`",
                "outer"
            )]
        );

        // `as` is a name where no loop name follows it.
        assert_eq!(
            problems("procedure p{} [ loop [ call as{}; ] while a; ];"),
            []
        );
    }

    #[test]
    fn implications_dont_chain() {
        assert_eq!(
            problems("procedure p{} [ x := a implies b implies c; ];"),
            [problem(
                "`implies` doesn't chain; add parentheses, as in `a implies (b implies c)`",
                "implies"
            )]
        );
    }

    #[test]
    fn comparisons_dont_chain() {
        assert_eq!(
            problems("procedure p{} [ x := a < b < c; ];"),
            [problem(
                "comparisons don't chain; join them with `and`, as in `a < b and b < c`",
                "<"
            )]
        );
    }

    #[test]
    fn true_and_false_are_reserved() {
        assert_eq!(
            problems("procedure p{true: Integer} [ var false: Text; ];"),
            [
                problem("`true` can't be used as a name", "true"),
                problem("`false` can't be used as a name", "false"),
            ]
        );
        let src = "procedure p{} [ x := true; ];";
        let classes: Vec<(&str, Highlight)> = parse(src)
            .highlights
            .into_iter()
            .map(|(span, class)| (&src[span], class))
            .collect();
        assert!(classes.contains(&("true", Highlight::Keyword)));
    }

    #[test]
    fn broken_expressions_are_reported() {
        assert_eq!(
            problems("procedure p{} [ x := (1 + 2; ];"),
            [problem("expected `)`, found `;`", ";")]
        );
        assert_eq!(
            problems("procedure p{} [ x := 1 +; ];"),
            [problem("expected an expression, found `;`", ";")]
        );
        assert_eq!(
            problems("procedure p{} [ x := 1 div; ];"),
            [problem("expected an expression, found `;`", ";")]
        );
    }

    #[test]
    fn headings_modes_and_results() {
        let src = "function f{a: Integer, out: Text,} -> Boolean;
                   procedure p{out o: Text, var v: Integer, const c: Text};";
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let [f, p] = operators(&file)[..] else {
            panic!("expected two operators");
        };
        let names = |o: &Operator| {
            o.parameters
                .iter()
                .map(|p| p.name.text.clone())
                .collect::<Vec<_>>()
        };
        let modes = |o: &Operator| o.parameters.iter().map(|p| p.mode).collect::<Vec<_>>();
        assert_eq!(names(f), ["a", "out"]);
        assert_eq!(modes(f), [Mode::Const, Mode::Const]);
        assert_eq!(f.result.as_ref().unwrap().text(), "Boolean");
        assert!(f.body.is_none());
        assert_eq!(modes(p), [Mode::Out, Mode::Var, Mode::Const]);
    }

    #[test]
    fn argument_forms() {
        let src = r#"procedure p{} [ call q{x: 1, y}; call r{out z}; call s{"a \"b\" \\"}; ];"#;
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let calls: Vec<&Call> = operators(&file)[0]
            .body
            .as_ref()
            .unwrap()
            .statements
            .iter()
            .filter_map(|statement| match statement {
                Statement::Call(call) => Some(call),
                _ => None,
            })
            .collect();

        let [x, y] = &calls[0].arguments[..] else {
            panic!("expected two arguments");
        };
        assert_eq!(x.name.as_ref().unwrap().text, "x");
        assert!(matches!(&x.value, Expression::Integer { digits, .. } if digits == "1"));
        assert!(y.name.is_none());
        assert!(matches!(&y.value, Expression::Name(name) if name.text == "y"));

        assert_eq!(calls[1].arguments[0].mode, Mode::Out);
        assert!(
            matches!(&calls[2].arguments[0].value, Expression::Text { value, .. } if value == r#"a "b" \"#)
        );
    }

    #[test]
    fn a_mode_in_a_call_can_come_before_a_literal() {
        // `out "a"` can only be a mode and a literal, which the checker then rejects; `{out}`
        // is the shorthand for a variable named `out`.
        let src = r#"procedure p{} [ call q{out "a"}; call r{out}; ];"#;
        assert_eq!(problems(src), []);

        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        let [Statement::Call(q), Statement::Call(r)] = &statements[..] else {
            panic!("expected two calls");
        };
        assert_eq!(q.arguments[0].mode, Mode::Out);
        assert!(matches!(&q.arguments[0].value, Expression::Text { value, .. } if value == "a"));
        assert_eq!(r.arguments[0].mode, Mode::Const);
        assert!(matches!(&r.arguments[0].value, Expression::Name(name) if name.text == "out"));
    }

    #[test]
    fn mistakes_are_reported_where_they_are() {
        assert_eq!(
            problems("type Text"),
            [problem("expected `;`, found the end of the file", "")]
        );
        // The `;` ends a declaration with a body too.
        assert_eq!(
            problems("procedure p{} [ call q{}; ] type Text;"),
            [problem("expected `;`, found `type`", "type")]
        );
        assert_eq!(
            problems("procedure p{a Integer};"),
            [problem("expected `:`, found `Integer`", "Integer")]
        );
        assert_eq!(
            problems("procedure p{} -> Integer;"),
            [problem(
                "a procedure doesn't return a value, so it can't have `->`",
                "Integer"
            )]
        );
        assert_eq!(
            problems("function f{};"),
            [problem(
                "a function must say what type it returns, as in `-> Integer`",
                "f"
            )]
        );
        assert_eq!(
            problems(r#"procedure p{} [ call q{"a\q"}; ];"#),
            [problem(r"`\q` isn't an escape", r"\q")]
        );
        assert_eq!(
            problems("type Text; /* /* nested */\ntype Integer;"),
            [problem("this comment has no closing `*/`", "/*")]
        );
        assert_eq!(
            problems("type Text; /* note */ */\ntype Integer;"),
            [problem("this `*/` closes no comment", "*/")]
        );
        assert_eq!(
            problems("type Text; @"),
            [problem("`@` isn't part of Detour's syntax", "@")]
        );
        assert_eq!(
            problems("procedure p{} [ call q{\"abc}; ];")[0],
            problem("this text has no closing quote", "\"abc}; ];")
        );
    }

    /// The value of a text literal, and the messages of any problems in it.
    fn text_literal(literal: &str) -> (String, Vec<String>) {
        let src = format!("procedure p{{}} [ call q{{{literal}}}; ];");
        let parsed = parse(&src);
        let messages = parsed
            .diagnostics
            .iter()
            .map(|d| d.message.clone())
            .collect();

        let statements = &operators(&parsed.file)[0].body.as_ref().unwrap().statements;
        let [Statement::Call(call)] = &statements[..] else {
            panic!("expected one call in {src}");
        };
        let Expression::Text { value, .. } = &call.arguments[0].value else {
            panic!("expected a text argument in {src}");
        };

        (value.clone(), messages)
    }

    #[test]
    fn every_escape_stands_for_its_character() {
        assert_eq!(
            text_literal(r#""\n\r\t\0\\\"\'\a\b\f\v""#),
            ("\n\r\t\0\\\"'\u{7}\u{8}\u{c}\u{b}".to_owned(), vec![])
        );
        assert_eq!(
            text_literal(r#""\x41\x7f\u{e9}\u{1F600}""#),
            ("A\u{7f}é😀".to_owned(), vec![])
        );
    }

    #[test]
    fn invalid_escapes_are_reported_and_kept() {
        let cases = [
            (r#""\q""#, r"\q", r"`\q` isn't an escape"),
            (
                r#""\x80""#,
                r"\x80",
                r"`\x80` is beyond ASCII; write characters past `\x7F` as `\u{...}`",
            ),
            (
                r#""\x4""#,
                r"\x4",
                r"`\x` must be followed by two hexadecimal digits",
            ),
            (
                r#""\u1F600""#,
                r"\u1F600",
                r"`\u` must be followed by hexadecimal digits in braces, as in `\u{e9}`",
            ),
            (
                r#""\u{}""#,
                r"\u{}",
                r"`\u{}` needs one to six hexadecimal digits",
            ),
            (
                r#""\u{1234567}""#,
                r"\u{1234567}",
                r"`\u{1234567}` needs one to six hexadecimal digits",
            ),
            (
                r#""\u{D800}""#,
                r"\u{D800}",
                r"`\u{D800}` isn't a Unicode character",
            ),
            (
                r#""\u{110000}""#,
                r"\u{110000}",
                r"`\u{110000}` isn't a Unicode character",
            ),
        ];

        for (literal, value, message) in cases {
            assert_eq!(
                text_literal(literal),
                (value.to_owned(), vec![message.to_owned()]),
                "{literal}"
            );
        }
    }

    #[test]
    fn valid_detour_not_handled_yet_is_reported_as_such() {
        assert_eq!(
            problems("procedure p{} [ call q{3.0}; ];"),
            [problem("rational numbers aren't supported yet", "3.0")]
        );

        // The statements around an unsupported one still parse.
        let src = "procedure p{} [ call q{}; return [ call r{}; ]; call t{}; ];";
        assert_eq!(
            problems(src),
            [problem(
                "`return` statements aren't supported yet",
                "return"
            )]
        );
        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        let called: Vec<&str> = statements
            .iter()
            .map(|statement| match statement {
                Statement::Call(call) => call.name.text.as_str(),
                _ => "something else",
            })
            .collect();
        assert_eq!(called, ["q", "t"]);
    }

    #[test]
    fn functions_end_with_their_result() {
        let body = |src: &str| -> Block {
            let file = parse(src).file;
            operators(&file)[0].body.clone().unwrap()
        };

        // The result is an expression after the statements, with no `;` after it.
        let area = body(
            "function area{width: Integer, height: Integer} -> Integer [
                 var a := width;
                 a * height
             ];",
        );
        assert_eq!(area.statements.len(), 1);
        assert!(matches!(area.value, Some(Expression::Binary { .. })));

        // After `then`, a block starts an `if` statement, and anything else an `if` expression.
        let chosen = body("function f{c: Boolean} -> Integer [ if c then 1 else 2 ];");
        assert!(chosen.statements.is_empty());
        assert!(matches!(chosen.value, Some(Expression::If { .. })));
        let both =
            body("function f{c: Boolean} -> Integer [ var n := 1; if c then [ n := 2; ]; n ];");
        assert!(matches!(both.statements[1], Statement::If(_)));
        assert!(matches!(both.value, Some(Expression::Name(_))));
        assert_eq!(
            problems("function f{c: Boolean} -> Integer [ if c then [ 1 ] else [ 2 ]; 3 ];"),
            [
                problem("only a function's body ends with a value", "1"),
                problem("only a function's body ends with a value", "2"),
            ]
        );

        // Only a function's body ends with a value, and an expression isn't a statement.
        assert_eq!(
            problems("procedure p{} [ 1 + 2 ];"),
            [problem("only a function's body ends with a value", "1 + 2")]
        );
        assert_eq!(
            problems("procedure p{} [ 1 + 2; call q{}; ];"),
            [problem(
                "an expression on its own isn't a statement",
                "1 + 2"
            )]
        );
        assert_eq!(
            problems("function f{} -> Integer [ 1 call q{}; ];"),
            [problem("expected `]`, found `call`", "call")]
        );
    }

    #[test]
    fn function_calls_are_expressions() {
        assert_eq!(grouped("f{1} + g{x: 2, y}"), "(f{1} + g{x: 2, y})");
        assert_eq!(grouped("f{g{h{}}}"), "f{g{h{}}}");
        assert_eq!(grouped("-f{1} * 2"), "((-f{1}) * 2)");

        let file = parse("procedure p{} [ x := area{width: 3, height: 4}; ];").file;
        let Statement::Assignment(assignment) =
            &operators(&file)[0].body.as_ref().unwrap().statements[0]
        else {
            panic!("an assignment");
        };
        let Expression::Call(call) = &assignment.value else {
            panic!("a call");
        };
        assert_eq!(call.name.text, "area");
        assert_eq!(call.arguments.len(), 2);
        assert_eq!(
            &"procedure p{} [ x := area{width: 3, height: 4}; ];"[call.span.clone()],
            "area{width: 3, height: 4}"
        );
    }

    #[test]
    fn relation_types() {
        let types = |src: &str| -> Vec<String> {
            let file = parse(src).file;
            operators(&file)[0]
                .parameters
                .iter()
                .map(|p| p.ty.text())
                .collect()
        };

        // A relation type's text puts its attributes in the order of their names, so that
        // headings written in different orders give the same type, and any `...` last. With no
        // attributes, it is Boolean.
        assert_eq!(
            types(
                "procedure p{r: Relation {name: Text, age: Integer}, s: Relation {}, \
                 t: Relation {..., b: Text, a: Integer}, u: Relation {...}};"
            ),
            [
                "Relation {age: Integer, name: Text}",
                "Boolean",
                "Relation {a: Integer, b: Text, ...}",
                "Relation {...}",
            ]
        );
        assert_eq!(
            problems("procedure p{r: Relation};"),
            [problem(
                "a relation type needs its heading: `Relation {...}` for any relation type, or \
                 one such as `Relation {name: Text}`",
                "Relation"
            )]
        );
        assert_eq!(
            problems("procedure p{r: Relation {a: Integer, a: Text}};"),
            [problem(
                "this heading already has an attribute named `a`",
                "a"
            )]
        );
        // An attribute's type can be a relation type, with its heading.
        assert_eq!(
            types("procedure p{r: Relation {b: Relation {d: Text, c: Integer}, a: Integer}};"),
            ["Relation {a: Integer, b: Relation {c: Integer, d: Text}}"]
        );
        assert_eq!(
            problems("procedure p{r: Relation {a: Relation}};"),
            [problem(
                "a relation type needs its heading: `Relation {...}` for any relation type, or \
                 one such as `Relation {name: Text}`",
                "Relation"
            )]
        );

        // A type's canonical text parses back as the type.
        for ty in [
            "Relation {a: Integer, b: Relation {c: Integer, d: Text}}",
            "Relation {a: Integer, ...}",
        ] {
            assert_eq!(parse_type(ty).map(|ty| ty.text()).as_deref(), Some(ty));
        }
        assert_eq!(parse_type("Integer;"), None);
    }

    #[test]
    fn relation_literals() {
        assert_eq!(
            grouped("Relation{ {name: \"Ann\", age: 1 + 2}, {age: 3, name} }"),
            "Relation{{name: \"Ann\", age: (1 + 2)}, {age: 3, name: name}}"
        );
        assert_eq!(grouped("Relation{ {} }"), "Relation{{}}");

        // A heading is given before the tuples, as one with no tuples needs.
        let file =
            parse("procedure p{} [ x := Relation {} {}; y := Relation {a: Integer} {}; ];").file;
        let headings: Vec<Option<usize>> = operators(&file)[0]
            .body
            .as_ref()
            .unwrap()
            .statements
            .iter()
            .map(|statement| match statement {
                Statement::Assignment(Assignment {
                    value:
                        Expression::Relation {
                            heading, tuples, ..
                        },
                    ..
                }) => {
                    assert!(tuples.is_empty());
                    heading.as_ref().map(Vec::len)
                }
                _ => panic!("an assignment of a relation"),
            })
            .collect();
        assert_eq!(headings, [Some(0), Some(1)]);

        assert_eq!(
            problems("procedure p{} [ x := Relation {}; ];"),
            [problem(
                "a relation with no tuples needs its heading, as in `Relation {name: Text} {}`",
                "Relation {}"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ x := Relation{ {a: 1, a: 2} }; ];"),
            [problem(
                "this tuple already has an attribute named `a`",
                "a"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ x := Relation{ {1} }; ];"),
            [problem(
                "say which attribute this value is for, as in `name: value`",
                "1"
            )]
        );
    }

    #[test]
    fn per_is_short_for_extend() {
        // An unnamed value per tuple goes into an attribute named after what is called.
        assert_eq!(
            grouped("sum{qty * price per image orders where qty > 1}"),
            grouped("sum{(image orders where qty > 1) extend {sum := qty * price}}")
        );
        assert_eq!(
            grouped("f{relation: legs per pets}"),
            grouped("f{relation: pets extend {f := legs}}")
        );

        // `per` is a keyword only where an operand follows it.
        assert_eq!(grouped("f{per}"), grouped("f{per}"));
    }

    #[test]
    fn a_wheres_condition_runs_to_the_next_operation_on_relations() {
        // The condition takes the comparisons and the logical operators.
        assert_eq!(
            grouped("r where a = 1 and b = 2"),
            "(r where ((a = 1) and (b = 2)))"
        );
        assert_eq!(grouped("r where a or b"), "(r where (a or b))");
        assert_eq!(grouped("r where not a"), "(r where (not a))");

        // An operation on relations ends it, and applies to the result.
        assert_eq!(
            grouped("pets where legs = 4 project {name}"),
            "((pets where (legs = 4)) project {name})"
        );
        assert_eq!(
            grouped("r where a = 1 where b = 2"),
            "((r where (a = 1)) where (b = 2))"
        );
        assert_eq!(
            grouped("r join s where c or d"),
            "((join r, s) where (c or d))"
        );
        assert_eq!(
            grouped("r where c not matching s"),
            "((r where c) not matching s)"
        );

        // `where` is in the chain, which binds tighter than `and`.
        assert_eq!(
            grouped("r and s where c or d"),
            "(r and (s where (c or d)))"
        );

        // Inside brackets, operations on relations are back.
        assert_eq!(
            grouped("r where count{s join t} = (u join v)"),
            "(r where (count{(join s, t)} = (join u, v)))"
        );

        // `where` is a keyword only where an operand follows it.
        assert_eq!(grouped("where + 1"), "(where + 1)");
    }

    #[test]
    fn image_binds_tightly() {
        assert_eq!(grouped("image r"), "(image r)");
        assert_eq!(grouped("image r join s"), "(join (image r), s)");
        assert_eq!(grouped("image r project {a}"), "((image r) project {a})");
        assert_eq!(
            grouped("count{image (r join s)}"),
            grouped("count{image (r join s)}")
        );

        // `image` is a keyword only where a relation can follow it: a name or a parenthesis.
        assert_eq!(grouped("image - 1"), "(image - 1)");
        assert_eq!(grouped("image + image"), "(image + image)");
    }

    #[test]
    fn unions_and_xor() {
        // The unions are in the relational chain, between two operands or in braces.
        assert_eq!(
            grouped("r union s project {a}"),
            "((union r, s) project {a})"
        );
        assert_eq!(
            grouped("r d_union s xunion t"),
            "(xunion (d_union r, s), t)"
        );
        assert_eq!(grouped("union{r, s, t}"), "(union r, s, t)");
        assert_eq!(grouped("d_union{r, s}"), "(d_union r, s)");
        assert_eq!(grouped("xunion{r, s}"), "(xunion r, s)");

        // `xor` has the precedence of `or`, and its own braces.
        assert_eq!(grouped("a or b xor c and d"), "((a or b) xor (c and d))");
        assert_eq!(grouped("xor{a, b, c}"), "(xor a, b, c)");

        // Each is a keyword only where its operator can be.
        assert_eq!(grouped("union + xor"), "(union + xor)");
    }

    #[test]
    fn tclose_chains_from_left_to_right() {
        assert_eq!(grouped("r tclose"), "(r tclose)");
        assert_eq!(grouped("r join s tclose"), "((join r, s) tclose)");
        assert_eq!(grouped("r tclose join s"), "(join (r tclose), s)");
        assert_eq!(grouped("r tclose tclose = s"), "(((r tclose) tclose) = s)");
        assert_eq!(
            grouped("join{r tclose, s, t}"),
            grouped("join{(r tclose), s, t}")
        );

        // `tclose` takes nothing more, so it is the operator wherever it follows an operand,
        // and a name anywhere else.
        assert_eq!(grouped("tclose + 1"), "(tclose + 1)");
    }

    #[test]
    fn group_and_ungroup_chain_from_left_to_right() {
        assert_eq!(
            grouped("r group {a, b} as c ungroup d"),
            "((r group {a, b} as c) ungroup d)"
        );

        // The chain is looser than `||` and tighter than the comparisons.
        assert_eq!(
            grouped("x || y group {a} as b = s"),
            "(((x || y) group {a} as b) = s)"
        );

        // `group` and `ungroup` are keywords only where their operator can be.
        assert_eq!(grouped("group + ungroup"), "(group + ungroup)");

        assert_eq!(
            problems("procedure p{} [ x := r group {a, a} as b; ];"),
            [problem("`a` is grouped more than once", "a")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r group {a} b; ];"),
            [problem("expected `as`, found `b`", "b")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r group {} as b; ];"),
            [problem("expected an attribute name, found `}`", "}")]
        );
        assert_eq!(grouped("r group {a, b,} as c"), "(r group {a, b} as c)");
    }

    #[test]
    fn in_is_a_comparison() {
        assert_eq!(grouped("p in r"), "(p in r)");
        assert_eq!(grouped("{a: 1} in r join s"), "({a: 1} in (join r, s))");
        assert_eq!(grouped("not p in r and q"), "((not (p in r)) and q)");
        assert_eq!(
            grouped("t.at in r where a = 1"),
            "(t.at in (r where (a = 1)))"
        );

        // `in` is a keyword only where an operand follows it.
        assert_eq!(grouped("in + 1"), "(in + 1)");

        // It doesn't chain, with itself or with the other comparisons.
        for src in ["p in r in s", "p in r = b", "a = b in r"] {
            assert_eq!(
                problems(&format!("procedure p{{}} [ x := {src}; ];")),
                [problem(
                    "comparisons don't chain; join them with `and`, as in `a < b and b < c`",
                    if src == "p in r = b" { "=" } else { "in" }
                )],
                "{src}"
            );
        }
    }

    #[test]
    fn a_tuples_attribute_follows_a_point() {
        assert_eq!(grouped("t.a"), "t.a");
        assert_eq!(grouped("t.at.x + 1"), "(t.at.x + 1)");
        assert_eq!(grouped("-t.a * 2"), "((-t.a) * 2)");
        // `image` takes the relation an attribute holds: `(image t).a` would take an attribute
        // of a relation, which has none of its own.
        assert_eq!(grouped("image t.pets"), "(image t.pets)");
        assert_eq!(grouped("{a: 1}.a"), "{a: 1}.a");
        assert_eq!(grouped("f{x}.a = (s).b"), "(f{x}.a = s.b)");
        assert_eq!(grouped("r where t.a = 1"), "(r where (t.a = 1))");
        assert_eq!(
            problems("procedure p{} [ x := t.; ];"),
            [problem("expected an attribute name, found `;`", ";")]
        );
    }

    #[test]
    fn wrap_and_unwrap_are_written_as_group_and_ungroup_are() {
        assert_eq!(
            grouped("r wrap {a, b} as c unwrap d group {e} as f"),
            "(((r wrap {a, b} as c) unwrap d) group {e} as f)"
        );
        assert_eq!(grouped("wrap + unwrap"), "(wrap + unwrap)");
        assert_eq!(
            problems("procedure p{} [ x := r wrap {a, a} as b; ];"),
            [problem("`a` is wrapped more than once", "a")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r wrap {} as b; ];"),
            [problem("expected an attribute name, found `}`", "}")]
        );
    }

    #[test]
    fn project_remove_and_rename_chain_with_group() {
        assert_eq!(
            grouped("r project {a, b as c} remove {c} rename {a as b, b as a}"),
            "(((r project {a, b as c}) remove {c}) rename {a as b, b as a})"
        );
        assert_eq!(grouped("r project {} = true"), "((r project {}) = true)");
        assert_eq!(
            grouped("r group {a} as b project {b,}"),
            "((r group {a} as b) project {b})"
        );
        // Only `project` can name no attribute: `remove {}` and `rename {}` would change
        // nothing.
        assert_eq!(
            problems("procedure p{} [ x := r remove {}; ];"),
            [problem("expected an attribute name, found `}`", "}")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r rename {}; ];"),
            [problem("expected an attribute name, found `}`", "}")]
        );
        assert_eq!(grouped("project{a} + remove"), "(project{a} + remove)");

        assert_eq!(
            problems("procedure p{} [ x := r project {a, a as b}; ];"),
            [problem("`a` is projected more than once", "a")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r remove {a as b}; ];"),
            [problem("expected `}`, found `as`", "as")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r rename {a}; ];"),
            [problem("expected `as`, found `}`", "}")]
        );
    }

    #[test]
    fn extend_and_replace_give_attributes_values() {
        assert_eq!(
            grouped("r extend {b := a + 1, c := if a > 0 then 1 else 2} replace {a := -a}"),
            "((r extend {b := (a + 1), c := (if (a > 0) then 1 else 2)}) replace {a := (-a)})"
        );
        // A value is a whole expression, which can hold relational operations of its own.
        assert_eq!(
            grouped("r extend {n := count{s project {a}}} = t"),
            "((r extend {n := count{(s project {a})}}) = t)"
        );
        assert_eq!(grouped("extend{a} + replace"), "(extend{a} + replace)");

        assert_eq!(
            problems("procedure p{} [ x := r extend {a := 1, a := 2}; ];"),
            [problem("`a` is extended more than once", "a")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r replace {}; ];"),
            [problem("expected an attribute name, found `}`", "}")]
        );
        assert_eq!(
            problems("procedure p{} [ x := r extend {a = 1}; ];"),
            [problem("expected `:=`, found `=`", "=")]
        );
    }

    #[test]
    fn joins_chain_with_the_other_relational_operators() {
        // A combination shows as its keyword and its operands, whichever form it is written in.
        assert_eq!(
            grouped("r join s project {a} times t"),
            "(times ((join r, s) project {a}), t)"
        );
        assert_eq!(
            grouped("r compose s || t intersect join{u, v, w,} = x"),
            "((intersect (compose r, (s || t)), (join u, v, w)) = x)"
        );
        assert_eq!(grouped("times{a, b} join c"), "(join (times a, b), c)");
        // Where no operand follows, the words are names, and `compose{}` is a call.
        assert_eq!(grouped("join + times"), "(join + times)");
        assert_eq!(grouped("compose{r, s}"), "compose{r, s}");

        assert_eq!(
            problems("procedure p{} [ x := join{r}; ];"),
            [problem(
                "`join` in braces needs at least two operands",
                "join"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ x := times{}; ];"),
            [problem(
                "`times` in braces needs at least two operands",
                "times"
            )]
        );
    }

    #[test]
    fn associative_operators_take_lists_of_operands() {
        assert_eq!(
            grouped("and{a, b or c, not d,} or ||[x, \"y\", z || w] = v"),
            "((and a, (b or c), (not d)) or ((|| x, \"y\", (z || w)) = v))"
        );
        // `+` and `*` take braces too, and a `+` before them is no prefix.
        assert_eq!(
            grouped("-+{a, b * c} * *{d, e}"),
            "((-(+ a, (b * c))) * (* d, e))"
        );
        // Where no braces follow, the words are names or operators as before.
        assert_eq!(grouped("a and b"), "(a and b)");
        assert_eq!(grouped("+a + b"), "((+a) + b)");

        assert_eq!(
            problems("procedure p{} [ x := or{a}; ];"),
            [problem("`or` in braces needs at least two operands", "or")]
        );
        assert_eq!(
            problems("procedure p{} [ x := ||[]; ];"),
            [problem(
                "`||` in brackets needs at least two operands",
                "||"
            )]
        );
    }

    #[test]
    fn restrictions_chain_with_the_other_relational_operators() {
        assert_eq!(
            grouped("r matching s not matching t minus u i_minus v project {a}"),
            "(((((r matching s) not matching t) minus u) i_minus v) project {a})"
        );
        assert_eq!(
            grouped("r not matching s || t = x"),
            "((r not matching (s || t)) = x)"
        );
        // `not` before anything but `matching` and an operand is negation, and the words are
        // names where no operand follows.
        assert_eq!(grouped("not matching"), "(not matching)");
        assert_eq!(grouped("minus + matching"), "(minus + matching)");
    }

    #[test]
    fn parsing_resumes_after_a_broken_declaration() {
        let src = "type 42; type Text; procedure p{a} [ call q{}; ]; procedure r{};";
        assert_eq!(
            problems(src),
            [
                problem("expected a type name, found `42`", "42"),
                problem("expected `:`, found `}`", "}"),
            ]
        );

        let names: Vec<String> = parse(src)
            .file
            .items
            .iter()
            .map(|item| match item {
                Item::Type(t) => t.name.text.clone(),
                Item::Alias(a) => a.name.text.clone(),
                Item::Operator(o) => o.name.text.clone(),
                Item::Program(_) => "program".to_owned(),
                Item::Global(g) => g.name.text.clone(),
                Item::Constant(c) => c.name.text.clone(),
                Item::Implementation(i) => i.ty.text.clone(),
            })
            .collect();
        assert_eq!(names, ["Text", "r"]);
    }

    #[test]
    fn headings_can_have_type_variables_and_an_attribute_of_any_name() {
        let src = "function value_from{r: Relation {_: type T}} -> type T;";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let operator = operators(&file)[0];
        assert_eq!(operator.parameters[0].ty.text(), "Relation {_: type T}");
        assert_eq!(operator.result.as_ref().unwrap().text(), "type T");
        assert!(operator.parameters[0].ty.names().is_empty());

        // `type` is a keyword only before a name: elsewhere it is a name, of an attribute or of
        // a type, which the checker finds isn't declared.
        let src = "function f{type: Relation {a: type}} -> Integer;";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let parameter = &operators(&file)[0].parameters[0];
        assert_eq!(parameter.name.text, "type");
        assert_eq!(parameter.ty.text(), "Relation {a: type}");

        // `_` is the only attribute, of a heading that can have `...`.
        assert_eq!(
            problems("function f{r: Relation {_: Integer, a: Text}} -> Integer;"),
            [problem(
                "`_` stands for a heading's only attribute, so this heading can't have others",
                "_"
            )]
        );
        assert_eq!(
            problems("function f{r: Relation {_: Integer, ...}} -> Integer;"),
            [problem(
                "`_` stands for a heading's only attribute, so this heading can't have others",
                "_"
            )]
        );
        assert_eq!(
            problems("function f{r: Relation {s: Relation {_: Integer}}} -> Integer;"),
            [problem(
                "an attribute's relation type names every attribute, so it can't have `_`",
                "_"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ x := Relation {_: Integer} {}; ];"),
            [problem(
                "a relation literal's heading names every attribute, so it can't have `_`",
                "_"
            )]
        );
    }

    #[test]
    fn an_alias_names_a_type() {
        let src = "type alias Environment = Relation {value: Text, name: Text}; type alias Flag = Boolean;";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let aliases: Vec<(&str, String)> = file
            .items
            .iter()
            .map(|item| match item {
                Item::Alias(alias) => (alias.name.text.as_str(), alias.target.text()),
                other => panic!("{other:?} isn't an alias"),
            })
            .collect();
        assert_eq!(
            aliases,
            [
                (
                    "Environment",
                    "Relation {name: Text, value: Text}".to_owned()
                ),
                ("Flag", "Boolean".to_owned())
            ]
        );
        assert_eq!(
            problems("type alias Flag = ;"),
            [problem("expected a type, found `;`", ";")]
        );

        // `alias` is the word only before a name: here it is a type's name.
        assert!(matches!(
            parse("type alias;").file.items.as_slice(),
            [Item::Type(declaration)] if declaration.name.text == "alias"
        ));
    }

    #[test]
    fn types_are_defined_by_possible_representations_and_their_constraints() {
        let src = "type Length {\n    {value: Approximate} constraint value >= 0e0,\n};\n\
                   type Point { {x: Approximate, y: Approximate} };\n\
                   type Range {{low: Integer, high: Integer} constraint low <= high and high < 9};";
        assert_eq!(problems(src), []);
        let definitions: Vec<(String, Vec<String>, bool)> = parse(src)
            .file
            .items
            .iter()
            .map(|item| match item {
                Item::Type(ty) => {
                    let representations = &ty.definition.as_ref().unwrap().representations;
                    assert_eq!(representations.len(), 1, "{}", ty.name.text);
                    (
                        ty.name.text.clone(),
                        representations[0]
                            .components
                            .iter()
                            .map(|component| component.name.text.clone())
                            .collect(),
                        representations[0].constraint.is_some(),
                    )
                }
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            definitions,
            [
                ("Length".to_owned(), vec!["value".to_owned()], true),
                (
                    "Point".to_owned(),
                    vec!["x".to_owned(), "y".to_owned()],
                    false
                ),
                (
                    "Range".to_owned(),
                    vec!["low".to_owned(), "high".to_owned()],
                    true
                ),
            ]
        );

        // A possible representation names every component, and has one constraint after it, at
        // most.
        assert_eq!(
            problems("type T { {n: Integer, ...} };"),
            [problem(
                "a possible representation names every component, so it can't have `...`",
                "..."
            )]
        );
        assert_eq!(
            problems("type T { {n: Integer} constraint n > 0 constraint n < 9 };"),
            [problem(
                "a possible representation has one constraint, whose conditions are joined with \
                 `and`",
                "constraint"
            )]
        );
    }

    #[test]
    fn an_implementation_defines_components_and_names_the_canonical_ones() {
        let src = "type Point {\n    {x: Approximate, y: Approximate},\n    {r: Approximate},\n};\n\
                   implementation for type Point {\n    r = sqrt{x * x + y * y},\n}\n\
                   canonical {x, y};\n\
                   implementation for type Empty {} canonical {only,};";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let Some(Item::Type(point)) = file.items.first() else {
            panic!("the type comes first");
        };
        assert_eq!(point.definition.as_ref().unwrap().representations.len(), 2);
        let implementations: Vec<(String, Vec<String>, Vec<String>)> = file
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Implementation(implementation) => Some((
                    implementation.ty.text.clone(),
                    implementation
                        .definitions
                        .iter()
                        .map(|definition| definition.name.text.clone())
                        .collect(),
                    implementation
                        .canonical
                        .iter()
                        .flatten()
                        .map(|name| name.text.clone())
                        .collect(),
                )),
                _ => None,
            })
            .collect();
        assert_eq!(
            implementations,
            [
                (
                    "Point".to_owned(),
                    vec!["r".to_owned()],
                    vec!["x".to_owned(), "y".to_owned()]
                ),
                ("Empty".to_owned(), vec![], vec!["only".to_owned()]),
            ]
        );

        // The canonical components are a set of at least one.
        assert_eq!(
            problems("implementation for type T {} canonical {a, a};"),
            [problem("`a` is named as canonical more than once", "a")]
        );
        assert_eq!(
            problems("implementation for type T {} canonical {};"),
            [problem("expected a component name, found `}`", "}")]
        );
    }

    #[test]
    fn integers_are_written_in_any_of_four_bases_with_underscores_between_digits() {
        let value = |src: &str| -> String {
            let file = parse(&format!("const n = {src};")).file;
            match file.items.first() {
                Some(Item::Constant(Constant {
                    value:
                        Expression::Integer { digits, .. } | Expression::Approximate { digits, .. },
                    ..
                })) => digits.clone(),
                _ => panic!("`{src}` isn't a number"),
            }
        };
        assert_eq!(value("0xDeaD_Beef"), "3735928559");
        assert_eq!(value("0x1E_FF"), "7935");
        assert_eq!(value("0b1010"), "10");
        assert_eq!(value("0o17"), "15");
        assert_eq!(value("0d0_42"), "42");
        assert_eq!(value("1_000_000"), "1000000");
        assert_eq!(value("007"), "7");
        assert_eq!(
            value("0xFFFF_FFFF_FFFF_FFFF_FFFF"),
            "1208925819614629174706175"
        );
        assert_eq!(value("1_000.2_5e1_0"), "1000.25e10");

        for (src, message, at) in [
            (
                "0XFF",
                "a number's prefix is in lower case: `0x`, not `0X`",
                "0XFF",
            ),
            ("0x", "a hexadecimal number needs at least one digit", "0x"),
            ("0b102", "`2` isn't a binary digit", "0b102"),
            ("0o8", "`8` isn't an octal digit", "0o8"),
            ("0dA", "`A` isn't a decimal digit", "0dA"),
            (
                "0x_FF",
                "an underscore in a number goes between two digits",
                "0x_FF",
            ),
            (
                "1__000",
                "an underscore in a number goes between two digits",
                "1__000",
            ),
            (
                "1_e3",
                "an underscore in a number goes between two digits",
                "1_e3",
            ),
        ] {
            let src = format!("const n = {src};");
            assert_eq!(problems(&src), [problem(message, at)], "{src}");
        }
    }

    #[test]
    fn binary_literals_write_bytes_two_digits_to_each() {
        let bytes = |src: &str| -> Vec<u8> {
            let file = parse(&format!("const b = {src};")).file;
            match file.items.first() {
                Some(Item::Constant(Constant {
                    value: Expression::BinaryLiteral { bytes, .. },
                    ..
                })) => bytes.clone(),
                _ => panic!("`{src}` isn't a binary literal"),
            }
        };
        assert_eq!(
            bytes(r#"x"0020f8ED_ac5400_01""#),
            [0x00, 0x20, 0xf8, 0xed, 0xac, 0x54, 0x00, 0x01]
        );
        assert_eq!(bytes(r#"x"""#), []);

        for (src, message) in [
            (r#"x"123""#, "a binary literal has two digits for each byte"),
            (
                r#"x"0_012""#,
                "an underscore in a binary literal goes between two whole bytes",
            ),
            (
                r#"x"_00""#,
                "an underscore in a binary literal goes between two whole bytes",
            ),
            (
                r#"x"00__11""#,
                "an underscore in a binary literal goes between two whole bytes",
            ),
            (
                r#"x"00_""#,
                "an underscore in a binary literal goes between two whole bytes",
            ),
            (r#"x"0g""#, "`g` isn't a hexadecimal digit"),
            (r#"X"00""#, "a binary literal's `x` is in lower case"),
        ] {
            let program = format!("const b = {src};");
            assert_eq!(problems(&program), [problem(message, src)], "{program}");
        }
        assert_eq!(
            problems("const b = x\"00\n;"),
            [problem("this binary literal has no closing quote", "x\"00")]
        );
    }

    #[test]
    fn parameters_have_keys_after_their_types() {
        // In a routine's heading, and in a `program` heading, after the type, or after the name
        // where the type is left to the prelude.
        let src = "procedure p{r: R key {a} key {b}, out s: R key {}} [];\n\
                   program {output, environment key {name}} [];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let keys =
            |keys: &[Key]| -> Vec<usize> { keys.iter().map(|key| key.attributes.len()).collect() };
        let Some(Item::Operator(p)) = file.items.first() else {
            panic!("the procedure comes first");
        };
        assert_eq!(keys(&p.parameters[0].keys), [1, 1]);
        assert_eq!(keys(&p.parameters[1].keys), [0]);
        let Some(Item::Program(program)) = file.items.get(1) else {
            panic!("the program comes second");
        };
        assert_eq!(keys(&program.parameters[0].keys), Vec::<usize>::new());
        assert_eq!(keys(&program.parameters[1].keys), [1]);
    }

    #[test]
    fn keys_follow_the_types_of_variables_constants_and_components() {
        // After the type, or after the name where there is none, and before the value; `key` is
        // a keyword only before `{`.
        let src = "type Polygon {\n    {vertices: Vertices key {number} key {vertex}, name: Text},\n};\n\
                   var names: Relation {name: Text} key {name};\n\
                   const one: Relation {} key {} = r;\n\
                   procedure p{} [\n    var r key {a, b} := s;\n    const c: R key {a} = s;\n    \
                   var key: Integer;\n];";
        assert_eq!(problems(src), []);
        let written = |keys: &[Key]| -> Vec<Vec<String>> {
            keys.iter()
                .map(|key| {
                    key.attributes
                        .iter()
                        .map(|attribute| attribute.text.clone())
                        .collect()
                })
                .collect()
        };
        let file = parse(src).file;
        let mut found: Vec<(String, Vec<Vec<String>>)> = Vec::new();
        for item in &file.items {
            match item {
                Item::Type(ty) => {
                    for component in &ty.definition.as_ref().unwrap().representations[0].components
                    {
                        found.push((component.name.text.clone(), written(&component.keys)));
                    }
                }
                Item::Global(global) => {
                    found.push((global.name.text.clone(), written(&global.keys)));
                }
                Item::Constant(constant) => {
                    found.push((constant.name.text.clone(), written(&constant.keys)));
                }
                Item::Operator(operator) => {
                    for statement in &operator.body.as_ref().unwrap().statements {
                        match statement {
                            Statement::Local(local) => {
                                found.push((local.name.text.clone(), written(&local.keys)));
                            }
                            Statement::Constant(constant) => {
                                found.push((constant.name.text.clone(), written(&constant.keys)));
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        let key = |attributes: &[&str]| -> Vec<String> {
            attributes.iter().map(|&a| a.to_owned()).collect()
        };
        assert_eq!(
            found,
            [
                (
                    "vertices".to_owned(),
                    vec![key(&["number"]), key(&["vertex"])]
                ),
                ("name".to_owned(), vec![]),
                ("names".to_owned(), vec![key(&["name"])]),
                ("one".to_owned(), vec![key(&[])]),
                ("r".to_owned(), vec![key(&["a", "b"])]),
                ("c".to_owned(), vec![key(&["a"])]),
                ("key".to_owned(), vec![]),
            ]
        );

        // A key names each of its attributes once, and a tuple type's attributes have no keys.
        assert_eq!(
            problems("var r: R key {a, a};"),
            [problem("`a` is named in this key more than once", "a")]
        );
        assert_eq!(
            problems("var t: Tuple {a: R key {b}};"),
            [problem("expected `}`, found `key`", "key")]
        );
    }

    #[test]
    fn shorthands_are_the_assignments_they_stand_for() {
        // Each is an assignment to its target, of the relation the shorthand gives, which the
        // parser writes out, keeping the shorthand and where its keyword is.
        let src = "procedure p{} [
            insert names r;
            d_insert names r;
            delete names where name = \"Ann\";
            delete names matching r;
            delete names not matching r;
            delete names;
            i_delete names matching r;
            update names where name = \"Ann\" replace {name := \"Bo\"};
            update names replace {name := \"Bo\"};
            update := 3;
        ];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        let shapes: Vec<(Option<ShorthandKind>, String)> = statements
            .iter()
            .map(|statement| {
                let Statement::Assignment(assignment) = statement else {
                    panic!("an assignment");
                };
                let shape = match &assignment.value {
                    Expression::Combination {
                        operator, operands, ..
                    } => format!("{} of {}", operator.keyword(), operands.len()),
                    Expression::Restriction {
                        operator, right, ..
                    } => format!(
                        "{} of {}",
                        operator.keyword(),
                        match right.as_ref() {
                            Expression::Where { .. } => "where".to_owned(),
                            Expression::Restriction { operator, .. } =>
                                operator.keyword().to_owned(),
                            Expression::Name(name) => name.text.clone(),
                            _ => "?".to_owned(),
                        }
                    ),
                    Expression::Replace { .. } => "replace".to_owned(),
                    _ => "other".to_owned(),
                };
                (assignment.shorthand.as_ref().map(|s| s.kind), shape)
            })
            .collect();
        use ShorthandKind::*;
        assert_eq!(
            shapes,
            [
                (Some(Insert), "union of 2".to_owned()),
                (Some(DisjointInsert), "d_union of 2".to_owned()),
                (Some(Delete), "minus of where".to_owned()),
                (Some(Delete), "minus of matching".to_owned()),
                (Some(Delete), "minus of not matching".to_owned()),
                (Some(Delete), "minus of names".to_owned()),
                (Some(IncludedDelete), "minus of matching".to_owned()),
                (Some(Update), "union of 2".to_owned()),
                (Some(Update), "replace".to_owned()),
                (None, "other".to_owned()),
            ]
        );

        // In `replace`'s braces, each gives an attribute its new value, the attribute its
        // target, and an attribute named like a keyword is still given one with `:=`.
        let src = "procedure p{} [
            const a = owners replace {insert pets r, update toys replace {toy := \"x\"}};
            const b = owners replace {delete pets, insert := 3};
        ];";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let statements = &operators(&file)[0].body.as_ref().unwrap().statements;
        let replaced: Vec<Vec<(String, Option<ShorthandKind>)>> = statements
            .iter()
            .map(|statement| {
                let Statement::Constant(constant) = statement else {
                    panic!("a constant");
                };
                let Expression::Replace { attributes, .. } = &constant.value else {
                    panic!("a replace");
                };
                attributes
                    .iter()
                    .map(|computed| {
                        (
                            computed.attribute.text.clone(),
                            computed.shorthand.as_ref().map(|s| s.kind),
                        )
                    })
                    .collect()
            })
            .collect();
        assert_eq!(
            replaced,
            [
                vec![
                    ("pets".to_owned(), Some(Insert)),
                    ("toys".to_owned(), Some(Update))
                ],
                vec![
                    ("pets".to_owned(), Some(Delete)),
                    ("insert".to_owned(), None)
                ],
            ]
        );

        // What follows the target must be what the shorthand takes.
        assert_eq!(
            problems("procedure p{} [ delete names project {name}; ];"),
            [problem(
                "`delete` takes `where`, `matching`, or `not matching` after `names`, or nothing",
                "names project {name}"
            )]
        );
        assert_eq!(
            problems("procedure p{} [ i_delete names where name = \"A\"; ];"),
            [problem(
                "`i_delete` takes `matching` after `names`",
                "names where name = \"A\""
            )]
        );
        assert_eq!(
            problems("procedure p{} [ update names where name = \"A\"; ];"),
            [problem(
                "`update` takes `replace` after `names`",
                "names where name = \"A\""
            )]
        );
        assert_eq!(
            problems("procedure p{} [ update names project {name} replace {name := \"B\"}; ];"),
            [problem(
                "`update` takes `where`, `matching`, or `not matching` after `names`, or nothing, \
                 before its `replace`",
                "names project {name}"
            )]
        );
    }

    #[test]
    fn a_subtype_can_have_a_definition() {
        let src = "type PlaneFigure;\n\
                   type Ellipse is PlaneFigure {\n    {a: Integer, b: Integer}\n        constraint a >= b,\n};";
        assert_eq!(problems(src), []);
        let Some(Item::Type(ellipse)) = parse(src).file.items.last().cloned() else {
            panic!("Ellipse comes last");
        };
        assert_eq!(ellipse.supertypes[0].text, "PlaneFigure");
        assert!(ellipse.definition.is_some());

        // A constraint of its own, after a comma, says which of its supertypes' values are its,
        // with a possible representation of its own or without one. Its implementation can leave
        // out the canonical components.
        let src = "type Circle is Ellipse {\n    {radius: Integer},\n    constraint a = b,\n};\n\
                   type Square is Rectangle { constraint width = height };\n\
                   implementation for type Circle {\n    a = radius,\n    b = radius,\n};";
        assert_eq!(problems(src), []);
        let file = parse(src).file;
        let Some(Item::Type(circle)) = file.items.first() else {
            panic!("Circle comes first");
        };
        let definition = circle.definition.as_ref().unwrap();
        assert_eq!(definition.representations.len(), 1);
        assert!(definition.representations[0].constraint.is_none());
        assert!(definition.constraint.is_some());
        let Some(Item::Type(square)) = file.items.get(1) else {
            panic!("Square comes second");
        };
        assert!(
            square
                .definition
                .as_ref()
                .unwrap()
                .representations
                .is_empty()
        );
        let Some(Item::Implementation(implementation)) = file.items.last() else {
            panic!("the implementation comes last");
        };
        assert_eq!(implementation.canonical, None);

        // A type has one constraint of its own, and a definition has something in it.
        assert_eq!(
            problems("type S is T { constraint n > 0, constraint n < 9 };"),
            [problem(
                "a type has one constraint of its own, whose conditions are joined with `and`",
                "constraint"
            )]
        );
        assert_eq!(
            problems("type S is T {};"),
            [problem(
                "expected a possible representation or a constraint, found `}`",
                "}"
            )]
        );
    }

    #[test]
    fn type_declarations_name_their_supertypes() {
        let src =
            "type Stream; type InStream is Stream; type InOutStream is {InStream, OutStream,};";
        assert_eq!(problems(src), []);
        let supertypes: Vec<(String, Vec<String>)> = parse(src)
            .file
            .items
            .iter()
            .map(|item| match item {
                Item::Type(t) => (
                    t.name.text.clone(),
                    t.supertypes.iter().map(|s| s.text.clone()).collect(),
                ),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(
            supertypes,
            [
                ("Stream".to_owned(), vec![]),
                ("InStream".to_owned(), vec!["Stream".to_owned()]),
                (
                    "InOutStream".to_owned(),
                    vec!["InStream".to_owned(), "OutStream".to_owned()]
                ),
            ]
        );

        assert_eq!(
            problems("type InOutStream is {InStream, InStream};"),
            [problem(
                "`InStream` is named as a supertype more than once",
                "InStream"
            )]
        );
        assert_eq!(
            problems("type InStream is {};"),
            [problem("expected a type name, found `}`", "}")]
        );
        assert_eq!(
            problems("type InStream is;"),
            [problem("expected a type name, found `;`", ";")]
        );
    }

    #[test]
    fn names_are_normalized_and_some_are_reserved() {
        assert_eq!(
            problems("procedure __p{};"),
            [problem(
                "names starting with `__` are reserved for the compiler",
                "__p"
            )]
        );
        assert_eq!(
            problems("procedure p{_: Text};"),
            [problem("`_` can't be used as a name", "_")]
        );
        assert_eq!(
            problems("procedure p{} [ call q{__x}; ];"),
            [problem(
                "names starting with `__` are reserved for the compiler",
                "__x"
            )]
        );
        assert_eq!(problems("procedure p{_unused: Text};"), []);

        // An accented letter typed as a letter and a combining accent is stored as the single
        // character, so that it names the same thing however it was typed.
        let file = parse("procedure cafe\u{301}{};").file;
        assert_eq!(operators(&file)[0].name.text, "caf\u{e9}");
    }

    #[test]
    fn keywords_are_keywords_only_where_the_grammar_expects_them() {
        let src = "procedure type{out: Text, out var: Text};";
        let classes: Vec<(&str, Highlight)> = parse(src)
            .highlights
            .into_iter()
            .map(|(span, class)| (&src[span], class))
            .collect();

        assert_eq!(
            classes,
            [
                ("procedure", Highlight::Keyword),
                ("type", Highlight::Function),
                ("out", Highlight::Parameter),
                ("Text", Highlight::Type),
                ("out", Highlight::Keyword),
                ("var", Highlight::Parameter),
                ("Text", Highlight::Type),
            ]
        );
    }
}
