//! The facts the checker reasons about, gathered from the syntax trees into relations.
//!
//! Every declaration, call, and argument is given a number that identifies it, unique across
//! the prelude and the program. Where something is in the source is kept apart from what it
//! is: positions live in relations of their own, keyed by those numbers, so that the rules can
//! join facts freely without positions getting in the way, and join the positions back in only
//! to report a violation.
//!
//! A routine is anything with a heading and possibly a body: a function, a procedure, or the
//! `program` declaration. Routines are identified by their declaration numbers, and parameters,
//! bodies, and calls belong to routines, so that the rules about headings and bodies hold for
//! the program as much as for operators.
//!
//! Only the file being checked is gathered for the facts the rules check, namely its bodies,
//! calls, and the types its headings use. That is the program, unless the prelude is checked on
//! its own, as the editor does when the prelude itself is open; then there is no program.
//! Otherwise the prelude is trusted, since a problem in it couldn't be reported against the
//! program's text, and its own tests make sure it is sound.
//!
//! Statements run in order, so each call also records its step: its position in its block.
//! Rules that depend on what happened earlier, such as whether a variable has a value yet,
//! compare steps.

use detour_algebra::{Attribute, Error, Relation, Type, Value};
use detour_syntax::ast::{
    Block, Call, Expression, File, Item, Mode, Name, OperatorKind, Parameter, Span, Statement,
};

/// Which file a declaration comes from, as the `file` attribute of `declarations`.
pub(crate) const PRELUDE: &str = "prelude";
pub(crate) const PROGRAM: &str = "program";

pub(crate) struct Facts {
    /// The file the rules check: [`PROGRAM`], or [`PRELUDE`] when the prelude is checked on its
    /// own.
    pub checked: &'static str,
    /// `{type, declaration}`: every declared type.
    pub types: Relation,
    /// `{routine, name, kind}`: every function and procedure. `kind` is `"function"` or
    /// `"procedure"`.
    pub operators: Relation,
    /// `{routine}`: every `program` declaration.
    pub programs: Relation,
    /// `{routine, parameter, type, mode, declaration}`: every parameter of every heading.
    /// `mode` is `"const"`, `"var"`, or `"out"`.
    pub parameters: Relation,
    /// `{declaration, file, start, end}`: where each type, routine, and parameter is declared,
    /// as the span of its name, or of the `program` keyword for the program.
    pub declarations: Relation,
    /// `{use, type}`: every type named in one of the program's headings.
    pub type_uses: Relation,
    /// `{use, start, end}`
    pub use_spans: Relation,
    /// `{routine}`: the program's routines that have a body.
    pub bodies: Relation,
    /// `{call, caller, procedure}`: every call in the program, the routine it is in, and the
    /// name it calls.
    pub calls: Relation,
    /// `{call, step}`: each call's position in its block, counting from 0.
    pub steps: Relation,
    /// `{call, start, end}`: the span of each call's procedure name.
    pub call_spans: Relation,
    /// `{argument, call, mode}`
    pub arguments: Relation,
    /// `{argument, start, end}`
    pub argument_spans: Relation,
    /// `{argument, name}`: the arguments written with a name.
    pub named: Relation,
    /// `{argument, type}`: the arguments whose value is a literal, with the literal's type.
    pub literals: Relation,
    /// `{argument, digits}`: the digits of each integer literal, as written.
    pub integer_literals: Relation,
    /// `{argument, value}`: the value of each integer literal that fits in an Integer.
    pub integer_values: Relation,
    /// `{argument, variable}`: the arguments whose value is a variable.
    pub references: Relation,
}

impl Facts {
    /// Gathers the facts about `prelude` and `program`, checking the program. Without a program,
    /// the prelude is checked on its own.
    pub(crate) fn gather(prelude: &File, program: Option<&File>) -> Result<Facts, Error> {
        let mut rows = Rows::default();
        rows.file(prelude, PRELUDE, program.is_none());
        if let Some(program) = program {
            rows.file(program, PROGRAM, true);
        }

        use Type::{Integer, Text};
        Ok(Facts {
            checked: if program.is_some() { PROGRAM } else { PRELUDE },
            types: relation(&[("type", Text), ("declaration", Integer)], rows.types)?,
            operators: relation(
                &[("routine", Integer), ("name", Text), ("kind", Text)],
                rows.operators,
            )?,
            programs: relation(&[("routine", Integer)], rows.programs)?,
            parameters: relation(
                &[
                    ("routine", Integer),
                    ("parameter", Text),
                    ("type", Text),
                    ("mode", Text),
                    ("declaration", Integer),
                ],
                rows.parameters,
            )?,
            declarations: relation(
                &[
                    ("declaration", Integer),
                    ("file", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.declarations,
            )?,
            type_uses: relation(&[("use", Integer), ("type", Text)], rows.type_uses)?,
            use_spans: relation(SPANS_OF_USES, rows.use_spans)?,
            bodies: relation(&[("routine", Integer)], rows.bodies)?,
            calls: relation(
                &[("call", Integer), ("caller", Integer), ("procedure", Text)],
                rows.calls,
            )?,
            steps: relation(&[("call", Integer), ("step", Integer)], rows.steps)?,
            call_spans: relation(SPANS_OF_CALLS, rows.call_spans)?,
            arguments: relation(
                &[("argument", Integer), ("call", Integer), ("mode", Text)],
                rows.arguments,
            )?,
            argument_spans: relation(SPANS_OF_ARGUMENTS, rows.argument_spans)?,
            named: relation(&[("argument", Integer), ("name", Text)], rows.named)?,
            literals: relation(&[("argument", Integer), ("type", Text)], rows.literals)?,
            integer_literals: relation(
                &[("argument", Integer), ("digits", Text)],
                rows.integer_literals,
            )?,
            integer_values: relation(
                &[("argument", Integer), ("value", Integer)],
                rows.integer_values,
            )?,
            references: relation(
                &[("argument", Integer), ("variable", Text)],
                rows.references,
            )?,
        })
    }
}

const SPANS_OF_USES: &[(&str, Type)] = &[
    ("use", Type::Integer),
    ("start", Type::Integer),
    ("end", Type::Integer),
];
const SPANS_OF_CALLS: &[(&str, Type)] = &[
    ("call", Type::Integer),
    ("start", Type::Integer),
    ("end", Type::Integer),
];
const SPANS_OF_ARGUMENTS: &[(&str, Type)] = &[
    ("argument", Type::Integer),
    ("start", Type::Integer),
    ("end", Type::Integer),
];

fn relation(attributes: &[(&str, Type)], rows: Vec<Vec<Value>>) -> Result<Relation, Error> {
    let layout = attributes
        .iter()
        .map(|&(name, ty)| Attribute::new(name, ty))
        .collect();

    Relation::new(layout, rows)
}

/// The rows of each relation, collected while walking the syntax trees.
#[derive(Default)]
struct Rows {
    last_number: i64,
    types: Vec<Vec<Value>>,
    operators: Vec<Vec<Value>>,
    programs: Vec<Vec<Value>>,
    parameters: Vec<Vec<Value>>,
    declarations: Vec<Vec<Value>>,
    type_uses: Vec<Vec<Value>>,
    use_spans: Vec<Vec<Value>>,
    bodies: Vec<Vec<Value>>,
    calls: Vec<Vec<Value>>,
    steps: Vec<Vec<Value>>,
    call_spans: Vec<Vec<Value>>,
    arguments: Vec<Vec<Value>>,
    argument_spans: Vec<Vec<Value>>,
    named: Vec<Vec<Value>>,
    literals: Vec<Vec<Value>>,
    integer_literals: Vec<Vec<Value>>,
    integer_values: Vec<Vec<Value>>,
    references: Vec<Vec<Value>>,
}

impl Rows {
    fn number(&mut self) -> i64 {
        self.last_number += 1;
        self.last_number
    }

    /// Records a declaration in `file` whose name, or keyword for the program, is at `at`,
    /// returning its number.
    fn declare(&mut self, at: &Span, file: &str) -> i64 {
        let number = self.number();
        let [start, end] = span(at);
        self.declarations
            .push(vec![number.into(), file.into(), start, end]);
        number
    }

    /// The declarations of `file`, which is the prelude or the program as `which` says, and if
    /// it is `checked`, what the rules check about them too.
    fn file(&mut self, file: &File, which: &str, checked: bool) {
        for item in &file.items {
            match item {
                Item::Type(declaration) => {
                    let number = self.declare(&declaration.name.span, which);
                    self.types
                        .push(vec![text(&declaration.name), number.into()]);
                }

                Item::Operator(operator) => {
                    let number = self.declare(&operator.name.span, which);
                    let kind = match operator.kind {
                        OperatorKind::Function => "function",
                        OperatorKind::Procedure => "procedure",
                    };
                    self.operators
                        .push(vec![number.into(), text(&operator.name), kind.into()]);
                    self.routine(
                        number,
                        which,
                        checked,
                        &operator.parameters,
                        operator.result.as_ref(),
                        operator.body.as_ref(),
                    );
                }

                Item::Program(program) => {
                    let number = self.declare(&program.keyword, which);
                    self.programs.push(vec![number.into()]);
                    self.routine(
                        number,
                        which,
                        checked,
                        &program.parameters,
                        None,
                        program.body.as_ref(),
                    );
                }
            }
        }
    }

    /// The heading, result type, and body of the routine numbered `number`.
    fn routine(
        &mut self,
        number: i64,
        which: &str,
        checked: bool,
        parameters: &[Parameter],
        result: Option<&Name>,
        body: Option<&Block>,
    ) {
        for parameter in parameters {
            let declaration = self.declare(&parameter.name.span, which);
            self.parameters.push(vec![
                number.into(),
                text(&parameter.name),
                text(&parameter.ty),
                mode(parameter.mode).into(),
                declaration.into(),
            ]);
        }

        if !checked {
            return;
        }

        let headings_types = parameters.iter().map(|p| &p.ty);
        for ty in headings_types.chain(result) {
            let number = self.number();
            self.type_uses.push(vec![number.into(), text(ty)]);
            let [start, end] = span(&ty.span);
            self.use_spans.push(vec![number.into(), start, end]);
        }

        if let Some(body) = body {
            self.bodies.push(vec![number.into()]);
            for (step, Statement::Call(call)) in body.statements.iter().enumerate() {
                self.call(number, step, call);
            }
        }
    }

    fn call(&mut self, caller: i64, step: usize, call: &Call) {
        let number = self.number();
        self.calls
            .push(vec![number.into(), caller.into(), text(&call.procedure)]);
        self.steps.push(vec![number.into(), (step as i64).into()]);
        let [start, end] = span(&call.procedure.span);
        self.call_spans.push(vec![number.into(), start, end]);

        for argument in &call.arguments {
            let id = self.number();
            self.arguments
                .push(vec![id.into(), number.into(), mode(argument.mode).into()]);
            let [start, end] = span(&argument.span);
            self.argument_spans.push(vec![id.into(), start, end]);

            if let Some(name) = &argument.name {
                self.named.push(vec![id.into(), text(name)]);
            }
            match &argument.value {
                Expression::Integer { digits, .. } => {
                    self.literals.push(vec![id.into(), "Integer".into()]);
                    self.integer_literals
                        .push(vec![id.into(), digits.as_str().into()]);
                    // Whether the digits fit in an Integer is a fact about the literal, like its
                    // type; the rule that reports literals that don't fit reads it from here.
                    if let Ok(value) = digits.parse::<i64>() {
                        self.integer_values.push(vec![id.into(), value.into()]);
                    }
                }
                Expression::Text { .. } => self.literals.push(vec![id.into(), "Text".into()]),
                Expression::Name(variable) => self.references.push(vec![id.into(), text(variable)]),
            }
        }
    }
}

fn text(name: &Name) -> Value {
    name.text.as_str().into()
}

fn mode(mode: Mode) -> &'static str {
    match mode {
        Mode::Const => "const",
        Mode::Var => "var",
        Mode::Out => "out",
    }
}

fn span(span: &Span) -> [Value; 2] {
    [(span.start as i64).into(), (span.end as i64).into()]
}
