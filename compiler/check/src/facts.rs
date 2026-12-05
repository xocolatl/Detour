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
//! Values are expressions, whether they are a call's arguments or what an assignment assigns.
//! Each expression is numbered too, and records the routine it is in and the step it is
//! evaluated at: the position of its statement in its block. Statements run in order, so rules
//! that depend on what happened earlier, such as whether a variable has a value yet, compare
//! steps. What an expression is, a literal, a variable, or an operation, is in relations of its
//! own. An operation's operands are expressions too, evaluated in its routine at its step.

use detour_algebra::{Attribute, Error, Relation, Type, Value};
use detour_syntax::ast::{
    Assignment, Block, Call, Constant, Expression, File, Item, Local, Mode, Name, OperatorKind,
    Parameter, Span, Statement, UnaryOperator,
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
    /// `{declaration, file, start, end}`: where each type, routine, parameter, local variable,
    /// and local constant is declared, as the span of its name, or of the `program` keyword for
    /// the program.
    pub declarations: Relation,
    /// `{declaration, routine, variable, step}`: every local variable and local constant in the
    /// program, the routine it is in, and the position of its declaration in its block,
    /// counting from 0.
    pub locals: Relation,
    /// `{declaration}`: the locals that are constants.
    pub constants: Relation,
    /// `{declaration, type}`: the local variables declared with a type.
    pub local_types: Relation,
    /// `{declaration, expression}`: the locals declared with a value, which every constant is,
    /// and the expression that is the value.
    pub initializers: Relation,
    /// `{use, type}`: every type named in one of the program's headings.
    pub type_uses: Relation,
    /// `{use, start, end}`
    pub use_spans: Relation,
    /// `{routine}`: the program's routines that have a body.
    pub bodies: Relation,
    /// `{call, caller, procedure}`: every call in the program, the routine it is in, and the
    /// name it calls.
    pub calls: Relation,
    /// `{call, start, end}`: the span of each call's procedure name.
    pub call_spans: Relation,
    /// `{argument, call, mode, expression}`: every argument, and the expression that is its
    /// value.
    pub arguments: Relation,
    /// `{argument, start, end}`
    pub argument_spans: Relation,
    /// `{argument, name}`: the arguments written with a name.
    pub named: Relation,
    /// `{assignment, routine, target, step, expression}`: every assignment in the program, the
    /// routine it is in, the variable it assigns, its position in its block, counting from 0,
    /// and the expression whose value it assigns.
    pub assignments: Relation,
    /// `{assignment, start, end}`: the span of each assignment's target.
    pub assignment_spans: Relation,
    /// `{expression, routine, step}`: every expression in the program, the routine it is in,
    /// and the position of its statement in its block, counting from 0.
    pub expressions: Relation,
    /// `{expression, start, end}`
    pub expression_spans: Relation,
    /// `{expression, type}`: the expressions that are literals, with the literal's type.
    pub literals: Relation,
    /// `{expression, digits}`: the digits of each integer literal, as written.
    pub integer_literals: Relation,
    /// `{expression, value}`: the value of each integer literal that fits in an Integer. A
    /// literal that is the operand of a unary minus fits if its negation does, so that the
    /// smallest Integer can be written; its value here is the negation.
    pub integer_values: Relation,
    /// `{expression, variable}`: the expressions that are variables.
    pub references: Relation,
    /// `{expression, operator, arity}`: the expressions that are operations, with the operator
    /// as it is written, such as `"+"` or `"div"`, and its number of operands, which tells
    /// unary and binary operators apart.
    pub operations: Relation,
    /// `{expression, operand, role}`: each operand of each operation, and the role it has in
    /// the operator's relation: `"left"` or `"right"` for a binary operator, `"operand"` for a
    /// unary one.
    pub operands: Relation,
    /// `{expression, condition, then, otherwise}`: the `if` expressions, and the expressions
    /// that are their condition and their two branches.
    pub conditionals: Relation,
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
            locals: relation(
                &[
                    ("declaration", Integer),
                    ("routine", Integer),
                    ("variable", Text),
                    ("step", Integer),
                ],
                rows.locals,
            )?,
            constants: relation(&[("declaration", Integer)], rows.constants)?,
            local_types: relation(
                &[("declaration", Integer), ("type", Text)],
                rows.local_types,
            )?,
            initializers: relation(
                &[("declaration", Integer), ("expression", Integer)],
                rows.initializers,
            )?,
            type_uses: relation(&[("use", Integer), ("type", Text)], rows.type_uses)?,
            use_spans: relation(&spans("use"), rows.use_spans)?,
            bodies: relation(&[("routine", Integer)], rows.bodies)?,
            calls: relation(
                &[("call", Integer), ("caller", Integer), ("procedure", Text)],
                rows.calls,
            )?,
            call_spans: relation(&spans("call"), rows.call_spans)?,
            arguments: relation(
                &[
                    ("argument", Integer),
                    ("call", Integer),
                    ("mode", Text),
                    ("expression", Integer),
                ],
                rows.arguments,
            )?,
            argument_spans: relation(&spans("argument"), rows.argument_spans)?,
            named: relation(&[("argument", Integer), ("name", Text)], rows.named)?,
            assignments: relation(
                &[
                    ("assignment", Integer),
                    ("routine", Integer),
                    ("target", Text),
                    ("step", Integer),
                    ("expression", Integer),
                ],
                rows.assignments,
            )?,
            assignment_spans: relation(&spans("assignment"), rows.assignment_spans)?,
            expressions: relation(
                &[
                    ("expression", Integer),
                    ("routine", Integer),
                    ("step", Integer),
                ],
                rows.expressions,
            )?,
            expression_spans: relation(&spans("expression"), rows.expression_spans)?,
            literals: relation(&[("expression", Integer), ("type", Text)], rows.literals)?,
            integer_literals: relation(
                &[("expression", Integer), ("digits", Text)],
                rows.integer_literals,
            )?,
            integer_values: relation(
                &[("expression", Integer), ("value", Integer)],
                rows.integer_values,
            )?,
            references: relation(
                &[("expression", Integer), ("variable", Text)],
                rows.references,
            )?,
            operations: relation(
                &[
                    ("expression", Integer),
                    ("operator", Text),
                    ("arity", Integer),
                ],
                rows.operations,
            )?,
            operands: relation(
                &[
                    ("expression", Integer),
                    ("operand", Integer),
                    ("role", Text),
                ],
                rows.operands,
            )?,
            conditionals: relation(
                &[
                    ("expression", Integer),
                    ("condition", Integer),
                    ("then", Integer),
                    ("otherwise", Integer),
                ],
                rows.conditionals,
            )?,
        })
    }
}

/// The heading of a relation of spans, `{key, start, end}`.
fn spans(key: &str) -> [(&str, Type); 3] {
    [
        (key, Type::Integer),
        ("start", Type::Integer),
        ("end", Type::Integer),
    ]
}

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
    locals: Vec<Vec<Value>>,
    constants: Vec<Vec<Value>>,
    local_types: Vec<Vec<Value>>,
    initializers: Vec<Vec<Value>>,
    type_uses: Vec<Vec<Value>>,
    use_spans: Vec<Vec<Value>>,
    bodies: Vec<Vec<Value>>,
    calls: Vec<Vec<Value>>,
    call_spans: Vec<Vec<Value>>,
    arguments: Vec<Vec<Value>>,
    argument_spans: Vec<Vec<Value>>,
    named: Vec<Vec<Value>>,
    assignments: Vec<Vec<Value>>,
    assignment_spans: Vec<Vec<Value>>,
    expressions: Vec<Vec<Value>>,
    expression_spans: Vec<Vec<Value>>,
    literals: Vec<Vec<Value>>,
    integer_literals: Vec<Vec<Value>>,
    integer_values: Vec<Vec<Value>>,
    references: Vec<Vec<Value>>,
    operations: Vec<Vec<Value>>,
    operands: Vec<Vec<Value>>,
    conditionals: Vec<Vec<Value>>,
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
            self.type_use(ty);
        }

        if let Some(body) = body {
            self.bodies.push(vec![number.into()]);
            for (step, statement) in body.statements.iter().enumerate() {
                match statement {
                    Statement::Call(call) => self.call(number, step, call),
                    Statement::Assignment(assignment) => self.assignment(number, step, assignment),
                    Statement::Local(local) => self.local(number, step, local, which),
                    Statement::Constant(constant) => self.constant(number, step, constant, which),
                }
            }
        }
    }

    /// A use of the type `ty` in the program.
    fn type_use(&mut self, ty: &Name) {
        let number = self.number();
        self.type_uses.push(vec![number.into(), text(ty)]);
        let [start, end] = span(&ty.span);
        self.use_spans.push(vec![number.into(), start, end]);
    }

    /// A local variable declared in the routine numbered `routine`, at `step` of its body, in
    /// the file `which`.
    fn local(&mut self, routine: i64, step: usize, local: &Local, which: &str) {
        let number = self.declare_local(routine, step, &local.name, which);
        if let Some(ty) = &local.ty {
            self.local_types.push(vec![number.into(), text(ty)]);
            self.type_use(ty);
        }
        if let Some(value) = &local.value {
            self.initializer(number, routine, step, value);
        }
    }

    /// A local constant declared in the routine numbered `routine`, at `step` of its body, in
    /// the file `which`.
    fn constant(&mut self, routine: i64, step: usize, constant: &Constant, which: &str) {
        let number = self.declare_local(routine, step, &constant.name, which);
        self.constants.push(vec![number.into()]);
        self.initializer(number, routine, step, &constant.value);
    }

    /// Records a local variable or constant called `name`, returning its number.
    fn declare_local(&mut self, routine: i64, step: usize, name: &Name, which: &str) -> i64 {
        let number = self.declare(&name.span, which);
        self.locals.push(vec![
            number.into(),
            routine.into(),
            text(name),
            (step as i64).into(),
        ]);

        number
    }

    /// Records `value` as the value that the local numbered `local` is declared with.
    fn initializer(&mut self, local: i64, routine: i64, step: usize, value: &Expression) {
        let expression = self.expression(routine, step, value);
        self.initializers
            .push(vec![local.into(), expression.into()]);
    }

    /// A call made by the routine numbered `caller`, at `step` of its body.
    fn call(&mut self, caller: i64, step: usize, call: &Call) {
        let number = self.number();
        self.calls
            .push(vec![number.into(), caller.into(), text(&call.procedure)]);
        let [start, end] = span(&call.procedure.span);
        self.call_spans.push(vec![number.into(), start, end]);

        for argument in &call.arguments {
            let id = self.number();
            let expression = self.expression(caller, step, &argument.value);
            self.arguments.push(vec![
                id.into(),
                number.into(),
                mode(argument.mode).into(),
                expression.into(),
            ]);
            let [start, end] = span(&argument.span);
            self.argument_spans.push(vec![id.into(), start, end]);

            if let Some(name) = &argument.name {
                self.named.push(vec![id.into(), text(name)]);
            }
        }
    }

    /// An assignment in the routine numbered `routine`, at `step` of its body.
    fn assignment(&mut self, routine: i64, step: usize, assignment: &Assignment) {
        let number = self.number();
        let expression = self.expression(routine, step, &assignment.value);
        self.assignments.push(vec![
            number.into(),
            routine.into(),
            text(&assignment.target),
            (step as i64).into(),
            expression.into(),
        ]);
        let [start, end] = span(&assignment.target.span);
        self.assignment_spans.push(vec![number.into(), start, end]);
    }

    /// An expression evaluated at `step` of the body of the routine numbered `routine`,
    /// returning its number.
    fn expression(&mut self, routine: i64, step: usize, expression: &Expression) -> i64 {
        let id = self.number();
        self.expressions
            .push(vec![id.into(), routine.into(), (step as i64).into()]);
        let [start, end] = span(&expression.span());
        self.expression_spans.push(vec![id.into(), start, end]);

        match expression {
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
            Expression::Boolean { .. } => self.literals.push(vec![id.into(), "Boolean".into()]),
            Expression::Name(variable) => self.references.push(vec![id.into(), text(variable)]),
            Expression::Unary {
                operator, operand, ..
            } => {
                self.operations
                    .push(vec![id.into(), operator.symbol().into(), 1.into()]);
                let operand_id = self.operand(id, routine, step, operand, "operand");

                // `-9223372036854775808` is the smallest Integer, though its literal on its own
                // is too large for one.
                if let (UnaryOperator::Minus, Expression::Integer { digits, .. }) =
                    (operator, &**operand)
                    && digits.parse::<i64>().is_err()
                    && let Ok(value) = format!("-{digits}").parse::<i64>()
                {
                    self.integer_values
                        .push(vec![operand_id.into(), value.into()]);
                }
            }
            Expression::Binary {
                operator,
                left,
                right,
                ..
            } => {
                self.operations
                    .push(vec![id.into(), operator.symbol().into(), 2.into()]);
                self.operand(id, routine, step, left, "left");
                self.operand(id, routine, step, right, "right");
            }
            Expression::If {
                condition,
                then,
                otherwise,
                ..
            } => {
                let condition = self.expression(routine, step, condition);
                let then = self.expression(routine, step, then);
                let otherwise = self.expression(routine, step, otherwise);
                self.conditionals.push(vec![
                    id.into(),
                    condition.into(),
                    then.into(),
                    otherwise.into(),
                ]);
            }
        }

        id
    }

    /// An operand of the operation numbered `operation`, in the role `role`, returning its
    /// number.
    fn operand(
        &mut self,
        operation: i64,
        routine: i64,
        step: usize,
        operand: &Expression,
        role: &str,
    ) -> i64 {
        let id = self.expression(routine, step, operand);
        self.operands
            .push(vec![operation.into(), id.into(), role.into()]);

        id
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
