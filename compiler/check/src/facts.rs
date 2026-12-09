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
//! Statements are numbered too, and they are the nodes of each routine's control-flow graph,
//! together with an entry node and an exit node for the routine. `flow` holds the graph's edges:
//! from each statement to the next in its block, from the last statement of a block to the
//! statement after whatever contains the block, and from an `if` statement to the start of each of
//! its branches, and straight on when it has no `else`. An `else if` is an `if` statement of its
//! own, in an `else` block that holds only it, so that each condition is evaluated only if the
//! conditions before it fail. A loop's test leads into its body and past the loop, and the end of
//! the body leads back to the test, as `continue` does, while `break` leads past the loop. A loop
//! that tests after its body has a node of its own for the test, placed where the loop is, so that
//! the body's locals aren't in scope in the condition. Rules that depend on what can happen before
//! or after a statement, such as whether a variable has a value yet, follow the edges.
//!
//! Each statement also records its block and its position there, and which statements contain
//! it, which is what scope depends on: a local variable is in scope in the statements after its
//! declaration in its block, and in everything those statements contain.
//!
//! A type is recorded as its canonical text (see `detour_syntax::ast::TypeExpression::text`):
//! a declared type's name, or a relation type with its attributes in the order of their names,
//! so that types compare as text however they were written. An alias's name is recorded as the
//! text of the type it stands for (see [`Aliases`]), since it is that type. A relation literal's tuples and
//! their attributes are in relations of their own; a literal written with a heading is a literal
//! of that type, and one without gets its type from its values (see `rules::literal_types`).
//!
//! Values are expressions, whether they are a call's arguments, what an assignment assigns, or
//! the value a function's body ends with, which is evaluated at a node of its own, after the
//! body's statements, as if it were one more. Each expression is numbered too, and records the
//! routine it is in and the statement that evaluates it. What an expression is, a literal, a
//! variable, an operation, a call of a function, or an operation of the relational chain, such as
//! `project`, `join`, or `minus`, is in relations of its own. An operation's
//! operands and a call's arguments are expressions too, evaluated by the same statement.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::{inherited_components, representations};
use detour_algebra::{Approximate, Attribute, Error, Heading, Relation, Type, Value};
use detour_syntax::ast::{
    Assignment, AttributeType, BinaryOperator, Block, Call, Computed, Constant, Expression, File,
    Implementation, Item, Jump, Key, ListForm, Local, Loop, Mode, Name, OperatorKind, Parameter,
    Program, Shorthand, ShorthandKind, Span, Statement, Test, TypeDefinition, TypeExpression,
    UnaryOperator, relation_type,
};

/// Where the statements being gathered are: their routine, the file it's in, the statements that
/// contain them, and the loops that do, innermost last.
#[derive(Clone)]
struct Place<'w> {
    routine: i64,
    which: &'w str,
    enclosing: Vec<i64>,
    loops: Vec<Jumps>,
    /// Where a `commit` leads: past the innermost transaction around the place, if any.
    commit: Option<i64>,
}

impl Place<'_> {
    /// The loop that a `break` or `continue` means: the one it names, or the innermost.
    fn jumps(&self, jump: &Jump) -> Option<&Jumps> {
        match &jump.label {
            Some(label) => self
                .loops
                .iter()
                .rev()
                .find(|jumps| jumps.name.as_deref() == Some(label.text.as_str())),
            None => self.loops.last(),
        }
    }
}

/// A loop's name, if it has one, and where `continue` and `break` lead in it: to its test, and
/// past it.
#[derive(Clone)]
struct Jumps {
    name: Option<String>,
    test: i64,
    exit: i64,
}

/// Which file a declaration comes from, as the `file` attribute of `declarations`.
pub(crate) const PRELUDE: &str = "prelude";
pub(crate) const PROGRAM: &str = "program";

pub(crate) struct Facts {
    /// The file the rules check: [`PROGRAM`], or [`PRELUDE`] when the prelude is checked on its
    /// own.
    pub checked: &'static str,
    /// `{type, declaration}`: every declared type.
    pub types: Relation,
    /// `{type, declaration}`: every alias, which is another name for a type, not a type.
    pub aliases: Relation,
    /// `{alias, type}`: the names of declared types and aliases that each alias is written with.
    pub alias_uses: Relation,
    /// `{type, supertype}`: each declared type and each type it is declared an immediate
    /// subtype of.
    pub supertypes: Relation,
    /// `{type, component, component_type, selector}`: the components of each type's possible
    /// representations, with their types, and the selector of the representation each is of.
    pub components: Relation,
    /// `{type, uses}`: each type with a definition, and each type named in its components'
    /// types.
    pub component_uses: Relation,
    /// `{routine, type}`: the selectors of each type with a definition, functions named after
    /// the type, one for each of its possible representations, its own and its supertypes',
    /// whose parameters are their components.
    pub selectors: Relation,
    /// `{routine}`: the selectors that types have by their supertypes' possible
    /// representations.
    pub inherited: Relation,
    /// `{type}`: each type declared with a definition.
    pub defined: Relation,
    /// `{routine, type}`: each subtype's constraint of its own, which says which of its
    /// supertypes' values are its, checked as the body of a function of the components of their
    /// possible representations, which ends with the condition and has no name.
    pub specializations: Relation,
    /// `{routine, type, selector}`: the constraint of each type's possible representation that
    /// has one, checked as the body of a function of the components, which ends with the
    /// condition and has no name, and the selector of the representation, which checks it.
    pub constraints: Relation,
    /// `{selector, components}`: the components of the possible representation of each selector,
    /// as messages write them, in braces, in the order they are declared.
    pub representations: Relation,
    /// `{implementation, type}`: each type implementation, by its declaration, which is where it
    /// names its type, and the type it implements.
    pub implementations: Relation,
    /// `{routine, implementation, component, start, end}`: each component an implementation
    /// defines, by where its name is, checked as the body of a function of all of the type's
    /// components, which ends with the definition's value and has no name.
    pub definitions: Relation,
    /// `{implementation, component, start, end}`: each component an implementation names as
    /// canonical, by where its name is.
    pub canonical: Relation,
    /// `{statement, routine, start, end}`: each transaction statement, with its routine and
    /// where its keyword is.
    pub transactions: Relation,
    /// `{declaration, variable}`: each global variable and global constant, by its declaration,
    /// with its name.
    pub globals: Relation,
    /// `{declaration, type}`: the type of each global declared with one.
    pub global_types: Relation,
    /// `{declaration, expression}`: the value each global is declared with, if any, which every
    /// constant is.
    pub global_initializers: Relation,
    /// `{routine, name, kind}`: every function and procedure. `kind` is `"function"` or
    /// `"procedure"`.
    pub operators: Relation,
    /// `{routine}`: every `program` declaration.
    pub programs: Relation,
    /// `{declaration, parameter}`: the parameters of `program` declarations written without a
    /// type, which the prelude's `program` gives none, so they have none. The others are in
    /// [`Facts::parameters`], with the type written, or else the prelude's.
    pub untyped: Relation,
    /// `{routine, parameter, type, mode, declaration}`: every parameter of every heading.
    /// `mode` is `"const"`, `"var"`, or `"out"`.
    pub parameters: Relation,
    /// `{routine, type}`: the type of every function's result.
    pub results: Relation,
    /// `{routine, expression}`: the value each routine's body in the program ends with, which
    /// is its result.
    pub returned: Relation,
    /// `{operator, arity, function}`: the language's table of symbols, which says what function
    /// each operator calls, by the operator as it is written and its number of operands. It
    /// passes the operands as the parameters `left` and `right`, or `operand`. The operators
    /// the language has of its own, such as `and`, call none, so they aren't in it.
    pub symbols: Relation,
    /// `{operator}`: the binary operators that take a list of operands of any type they take,
    /// a program's own included, since their laws make them associative, as they are written.
    pub folded_lists: Relation,
    /// `{operator, type}`: the binary operators that take a list of operands of some of the
    /// prelude's types only, whose result is the exact one, rounded once, and those types.
    pub exact_lists: Relation,
    /// `{type}`: the prelude's scalar types that have finitely many values, by name, though
    /// there can be far too many to list, and `Tuple {}`, which has one.
    pub finite_types: Relation,
    /// `{declaration, file, start, end}`: where each type, routine, parameter, local variable,
    /// and local constant is declared, as the span of its name, or of the `program` keyword for
    /// the program.
    pub declarations: Relation,
    /// `{declaration, routine, variable, statement}`: every local variable and local constant in
    /// the program, the routine it is in, and the statement that declares it.
    pub locals: Relation,
    /// `{declaration}`: the locals and the globals that are constants.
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
    /// `{use, place}`: each heading with `...` among its attributes, for any others, in a type in
    /// one of the checked file's headings, results, or local variables, and where that type is:
    /// `"function parameter"`, `"other parameter"`, `"result"`, or `"local"`. The span of its
    /// `...` is in `use_spans`.
    pub open_headings: Relation,
    /// `{use, variable, place}`: each use of a type variable, `type T`, or of a parameter's
    /// heading, `heading of p`, in the checked file, where `place` is as for `open_headings`. A
    /// type variable is known by its name, and a parameter's heading as [`heading_of`] writes it.
    pub type_variables: Relation,
    /// `{use, place}`: each attribute named `_`, for an attribute of any name, in a heading of
    /// the checked file, where `place` is as for `open_headings`.
    pub any_names: Relation,
    /// `{routine}`: the program's routines that have a body.
    pub bodies: Relation,
    /// `{statement, routine, block, position}`: every statement in the program, the routine
    /// and the block it is in, and its position in the block, counting from 0.
    pub statements: Relation,
    /// `{statement, ancestor}`: each statement, and every statement that contains it, itself
    /// included.
    pub ancestors: Relation,
    /// `{from, to}`: the edges of the control-flow graphs.
    pub flow: Relation,
    /// `{routine, node}`: the entry node of each routine with a body.
    pub entries: Relation,
    /// `{routine, node}`: the exit node of each routine with a body.
    pub exits: Relation,
    /// `{statement, expression}`: each `if` statement, and the expression that is its
    /// condition.
    pub conditions: Relation,
    /// `{call, caller, name, statement}`: every call in the program, a `call` statement or a
    /// call expression, the routine it is in, the name it calls, and the statement it is in.
    pub calls: Relation,
    /// `{call, expression}`: the calls that are expressions, which call functions, and the
    /// expression each is. The other calls are `call` statements, which call procedures.
    pub function_calls: Relation,
    /// `{call, start, end}`: the span of each call's procedure name.
    pub call_spans: Relation,
    /// `{argument, call, mode, expression}`: every argument, and the expression that is its
    /// value.
    pub arguments: Relation,
    /// `{argument, start, end}`
    pub argument_spans: Relation,
    /// `{argument, name}`: the arguments written with a name.
    pub named: Relation,
    /// `{assignment, routine, target, statement, expression}`: every assignment in the program,
    /// the routine it is in, the variable it assigns, the statement it is, and the expression
    /// whose value it assigns.
    pub assignments: Relation,
    /// `{assignment, start, end}`: the span of each assignment's target.
    pub assignment_spans: Relation,
    /// `{expression, routine, statement}`: every expression in the program, the routine it is
    /// in, and the statement that evaluates it.
    pub expressions: Relation,
    /// `{expression, start, end}`
    pub expression_spans: Relation,
    /// `{expression, type}`: the expressions that are literals, with the literal's type.
    pub literals: Relation,
    /// `{expression, digits}`: the digits of each approximate literal, as written.
    pub approximate_literals: Relation,
    /// `{expression, value}`: the value of each approximate literal that is in range: the
    /// Approximate nearest to it, which is finite, and isn't zero unless the literal is.
    pub approximate_values: Relation,
    /// `{expression}`: the approximate literals that aren't zero, but whose nearest Approximate
    /// is, because they are too close to zero.
    pub approximate_underflows: Relation,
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
    /// `{expression}`: the relation literals.
    pub relation_literals: Relation,
    /// `{expression}`: the relation literals written with their heading.
    pub headed: Relation,
    /// `{expression, attribute, type}`: the attributes of each heading written in a relation
    /// literal, with their types.
    pub literal_headings: Relation,
    /// `{tuple, expression}`: each tuple of each relation literal, as the expression it is, a
    /// tuple literal or any other.
    pub tuples: Relation,
    /// `{expression}`: the tuple literals, each of which is its own tuple in
    /// [`Facts::tuple_attributes`] and [`Facts::attribute_spans`].
    pub tuple_literals: Relation,
    /// `{tuple, attribute, value}`: each attribute of each tuple, and the expression that is its
    /// value.
    pub tuple_attributes: Relation,
    /// `{tuple, attribute, start, end}`: the span of each attribute's name in each tuple.
    pub attribute_spans: Relation,
    /// `{expression, operand, operator}`: the operations of the relational chain, the
    /// expression each applies to, and its operator as written: `"group"`, `"ungroup"`,
    /// `"wrap"`, `"unwrap"`, `"tclose"`, `"where"`, `"project"`, `"remove"`, `"rename"`,
    /// `"extend"`, or `"replace"`.
    pub chained: Relation,
    /// `{expression, attribute, becomes}`: the attributes of its operand that each operation of
    /// the relational chain names, and the name each has in the result: its own, unless `as`
    /// gives it another. `ungroup` and `unwrap` name one, the attribute they spread out.
    /// `extend` names none, since the attributes it names are new ones.
    pub listed: Relation,
    /// `{expression, attribute, start, end}`: where each operation names each attribute.
    pub listed_spans: Relation,
    /// `{expression, becomes, start, end}`: where each operation gives an attribute a new name
    /// with `as`.
    pub renaming_spans: Relation,
    /// `{expression, attribute, value}`: the attributes that each `extend` and `replace` gives
    /// values, and the expression that computes each one's value from each tuple.
    pub computed: Relation,
    /// `{expression, attribute, start, end}`: where each `extend` and `replace` names each
    /// attribute it gives values.
    pub computed_spans: Relation,
    /// `{expression, operation}`: the variables named, and the `image` operations, in the values
    /// that `extend` and `replace` compute and in the conditions of `where`, each with every
    /// such operation it is in, whose operand's tuple is in scope there: its attributes can be
    /// named like variables, and `image` takes the image of a relation in it.
    pub in_row: Relation,
    /// `{expression, condition}`: the `where` operations, and the expression that is each one's
    /// condition.
    pub where_conditions: Relation,
    /// `{expression, operator}`: the combinations of relations, with their operators as
    /// written: the joins, `"join"`, `"times"`, `"intersect"`, and `"compose"`, the unions,
    /// `"union"`, `"d_union"`, and `"xunion"`, `"and"`, `"or"`, and `"xor"`, which are ◄AND►,
    /// ◄OR►, and ◄XOR► between any relations, Booleans among them, written between two operands
    /// or in braces, and `"implies"`, which is `not r or s` between any relations.
    pub combinations: Relation,
    /// `{expression, operand}`: the operands of each combination, in no order, since none of the
    /// operators depends on one.
    pub combination_operands: Relation,
    /// `{expression, start, end}`: where each combination's operator is written, or for `and`,
    /// `or`, `xor`, or `implies` between two operands, which record no position of their own,
    /// the whole combination.
    pub combination_spans: Relation,
    /// `{expression, operator, left, right}`: the restrictions of one relation by another, with
    /// their operators as written, `"matching"`, `"not matching"`, `"minus"`, or `"i_minus"`,
    /// and their two operands.
    pub restrictions: Relation,
    /// `{expression, start, end}`: where each one's operator is written.
    pub restriction_spans: Relation,
    /// `{expression, operand, attribute}`: the extractions, `operand.attribute`, each the value of
    /// an attribute of the tuple that is its operand.
    pub extractions: Relation,
    /// `{expression, start, end}`: where each one's attribute is written.
    pub extraction_spans: Relation,
    /// `{expression, element, relation}`: the memberships, `element in relation`.
    pub memberships: Relation,
    /// `{expression, operand, shorthand}`: the operands of shorthands that take a relation or a
    /// tuple, taken as the relation of it, with the shorthands' keywords.
    pub as_relations: Relation,
    /// `{start, end, shorthand, picked}`: where each shorthand's keyword is, which is also where
    /// the operations the parser writes it with are, the keyword, and whether a `where`,
    /// `matching`, or `not matching` picks the tuples it changes.
    pub shorthands: Relation,
    /// `{key, declaration, variable, text, start, end}`: each key declared in the checked file,
    /// the variable, constant, or component whose key it is, by its declaration, with its name,
    /// the key as `key {a, b}`, with its attributes in the order written, and where it is.
    pub keys: Relation,
    /// `{key, attribute, start, end}`: the attributes each key names, and where.
    pub key_attributes: Relation,
    /// `{expression, operand}`: the `image` operations, and their operands.
    pub images: Relation,
    /// `{expression, start, end}`: where each one's `image` is written.
    pub image_spans: Relation,
    /// `{expression, operand}`: the expressions that are `not`, ◄NOT► of any relation, Booleans
    /// among them, and their operands.
    pub negations: Relation,
    /// `{expression, operator}`: the associative operators applied to lists of operands, as
    /// written, such as `"+"` or `"||"`. `and` and `or` are combinations instead.
    pub nary: Relation,
    /// `{expression, operand}`: the operands of each, in no order, since none of the rules
    /// depends on one.
    pub nary_operands: Relation,
    /// `{expression, start, end}`: where each one's operator is written.
    pub nary_spans: Relation,
    /// `{expression, name}`: the `group` and `wrap` expressions, and the name of the
    /// relation-valued or tuple-valued attribute each gathers its attributes into.
    pub groupings: Relation,
    /// `{expression, start, end}`: where each `group` and `wrap` writes that name.
    pub grouping_spans: Relation,
}

impl Facts {
    /// Gathers the facts about `prelude` and `program`, checking the program. Without a program,
    /// the prelude is checked on its own. `constant_types` are the types of the prelude's
    /// constants declared without one, by name, which the prelude's own check works out from
    /// their values, since a program's check doesn't look at them.
    pub(crate) fn gather(
        prelude: &File,
        program: Option<&File>,
        aliases: &Aliases,
        constant_types: &HashMap<String, String>,
    ) -> Result<Facts, Error> {
        let mut rows = Rows {
            alias_types: aliases.clone(),
            constant_types: constant_types.clone(),
            ..Rows::default()
        };
        rows.file(prelude, PRELUDE, program.is_none(), None);
        if let Some(program) = program {
            rows.file(program, PROGRAM, true, Some(prelude));
        }

        let (folded_lists, exact_lists) = lists();
        use Type::{Integer, Text};
        Ok(Facts {
            checked: if program.is_some() { PROGRAM } else { PRELUDE },
            types: relation(&[("type", Text), ("declaration", Integer)], rows.types)?,
            aliases: relation(&[("type", Text), ("declaration", Integer)], rows.aliases)?,
            alias_uses: relation(&[("alias", Text), ("type", Text)], rows.alias_uses)?,
            supertypes: relation(&[("type", Text), ("supertype", Text)], rows.supertypes)?,
            components: relation(
                &[
                    ("type", Text),
                    ("component", Text),
                    ("component_type", Text),
                    ("selector", Integer),
                ],
                rows.components,
            )?,
            component_uses: relation(&[("type", Text), ("uses", Text)], rows.component_uses)?,
            selectors: relation(&[("routine", Integer), ("type", Text)], rows.selectors)?,
            constraints: relation(
                &[("routine", Integer), ("type", Text), ("selector", Integer)],
                rows.constraints,
            )?,
            representations: relation(
                &[("selector", Integer), ("components", Text)],
                rows.representations,
            )?,
            implementations: relation(
                &[("implementation", Integer), ("type", Text)],
                rows.implementations,
            )?,
            definitions: relation(
                &[
                    ("routine", Integer),
                    ("implementation", Integer),
                    ("component", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.definitions,
            )?,
            canonical: relation(
                &[
                    ("implementation", Integer),
                    ("component", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.canonical,
            )?,
            inherited: relation(&[("routine", Integer)], rows.inherited)?,
            defined: relation(&[("type", Text)], rows.defined)?,
            specializations: relation(
                &[("routine", Integer), ("type", Text)],
                rows.specializations,
            )?,
            transactions: relation(
                &[
                    ("statement", Integer),
                    ("routine", Integer),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.transactions,
            )?,
            globals: relation(
                &[("declaration", Integer), ("variable", Text)],
                rows.globals,
            )?,
            global_types: relation(
                &[("declaration", Integer), ("type", Text)],
                rows.global_types,
            )?,
            global_initializers: relation(
                &[("declaration", Integer), ("expression", Integer)],
                rows.global_initializers,
            )?,
            operators: relation(
                &[("routine", Integer), ("name", Text), ("kind", Text)],
                rows.operators,
            )?,
            programs: relation(&[("routine", Integer)], rows.programs)?,
            untyped: relation(
                &[("declaration", Integer), ("parameter", Text)],
                rows.untyped,
            )?,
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
            results: relation(&[("routine", Integer), ("type", Text)], rows.results)?,
            returned: relation(
                &[("routine", Integer), ("expression", Integer)],
                rows.returned,
            )?,
            symbols: relation(
                &[("operator", Text), ("arity", Integer), ("function", Text)],
                symbols(),
            )?,
            folded_lists: relation(&[("operator", Text)], folded_lists)?,
            exact_lists: relation(&[("operator", Text), ("type", Text)], exact_lists)?,
            finite_types: relation(&[("type", Text)], finite_types())?,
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
                    ("statement", Integer),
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
            open_headings: relation(&[("use", Integer), ("place", Text)], rows.open_headings)?,
            type_variables: relation(
                &[("use", Integer), ("variable", Text), ("place", Text)],
                rows.type_variables,
            )?,
            any_names: relation(&[("use", Integer), ("place", Text)], rows.any_names)?,
            bodies: relation(&[("routine", Integer)], rows.bodies)?,
            statements: relation(
                &[
                    ("statement", Integer),
                    ("routine", Integer),
                    ("block", Integer),
                    ("position", Integer),
                ],
                rows.statements,
            )?,
            ancestors: relation(
                &[("statement", Integer), ("ancestor", Integer)],
                rows.ancestors,
            )?,
            flow: relation(&[("from", Integer), ("to", Integer)], rows.flow)?,
            entries: relation(&[("routine", Integer), ("node", Integer)], rows.entries)?,
            exits: relation(&[("routine", Integer), ("node", Integer)], rows.exits)?,
            conditions: relation(
                &[("statement", Integer), ("expression", Integer)],
                rows.conditions,
            )?,
            calls: relation(
                &[
                    ("call", Integer),
                    ("caller", Integer),
                    ("name", Text),
                    ("statement", Integer),
                ],
                rows.calls,
            )?,
            function_calls: relation(
                &[("call", Integer), ("expression", Integer)],
                rows.function_calls,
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
                    ("statement", Integer),
                    ("expression", Integer),
                ],
                rows.assignments,
            )?,
            assignment_spans: relation(&spans("assignment"), rows.assignment_spans)?,
            expressions: relation(
                &[
                    ("expression", Integer),
                    ("routine", Integer),
                    ("statement", Integer),
                ],
                rows.expressions,
            )?,
            expression_spans: relation(&spans("expression"), rows.expression_spans)?,
            literals: relation(&[("expression", Integer), ("type", Text)], rows.literals)?,
            approximate_literals: relation(
                &[("expression", Integer), ("digits", Text)],
                rows.approximate_literals,
            )?,
            approximate_values: relation(
                &[("expression", Integer), ("value", Type::Approximate)],
                rows.approximate_values,
            )?,
            approximate_underflows: relation(
                &[("expression", Integer)],
                rows.approximate_underflows,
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
            relation_literals: relation(&[("expression", Integer)], rows.relation_literals)?,
            headed: relation(&[("expression", Integer)], rows.headed)?,
            literal_headings: relation(
                &[("expression", Integer), ("attribute", Text), ("type", Text)],
                rows.literal_headings,
            )?,
            tuples: relation(&[("tuple", Integer), ("expression", Integer)], rows.tuples)?,
            tuple_literals: relation(&[("expression", Integer)], rows.tuple_literals)?,
            tuple_attributes: relation(
                &[("tuple", Integer), ("attribute", Text), ("value", Integer)],
                rows.tuple_attributes,
            )?,
            attribute_spans: relation(
                &[
                    ("tuple", Integer),
                    ("attribute", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.attribute_spans,
            )?,
            chained: relation(
                &[
                    ("expression", Integer),
                    ("operand", Integer),
                    ("operator", Text),
                ],
                rows.chained,
            )?,
            listed: relation(
                &[
                    ("expression", Integer),
                    ("attribute", Text),
                    ("becomes", Text),
                ],
                rows.listed,
            )?,
            listed_spans: relation(
                &[
                    ("expression", Integer),
                    ("attribute", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.listed_spans,
            )?,
            renaming_spans: relation(
                &[
                    ("expression", Integer),
                    ("becomes", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.renaming_spans,
            )?,
            computed: relation(
                &[
                    ("expression", Integer),
                    ("attribute", Text),
                    ("value", Integer),
                ],
                rows.computed,
            )?,
            computed_spans: relation(
                &[
                    ("expression", Integer),
                    ("attribute", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.computed_spans,
            )?,
            in_row: relation(
                &[("expression", Integer), ("operation", Integer)],
                rows.in_row,
            )?,
            where_conditions: relation(
                &[("expression", Integer), ("condition", Integer)],
                rows.where_conditions,
            )?,
            combinations: relation(
                &[("expression", Integer), ("operator", Text)],
                rows.combinations,
            )?,
            combination_operands: relation(
                &[("expression", Integer), ("operand", Integer)],
                rows.combination_operands,
            )?,
            combination_spans: relation(&spans("expression"), rows.combination_spans)?,
            restrictions: relation(
                &[
                    ("expression", Integer),
                    ("operator", Text),
                    ("left", Integer),
                    ("right", Integer),
                ],
                rows.restrictions,
            )?,
            restriction_spans: relation(&spans("expression"), rows.restriction_spans)?,
            extractions: relation(
                &[
                    ("expression", Integer),
                    ("operand", Integer),
                    ("attribute", Text),
                ],
                rows.extractions,
            )?,
            extraction_spans: relation(&spans("expression"), rows.extraction_spans)?,
            memberships: relation(
                &[
                    ("expression", Integer),
                    ("element", Integer),
                    ("relation", Integer),
                ],
                rows.memberships,
            )?,
            as_relations: relation(
                &[
                    ("expression", Integer),
                    ("operand", Integer),
                    ("shorthand", Text),
                ],
                rows.as_relations,
            )?,
            shorthands: relation(
                &[
                    ("start", Integer),
                    ("end", Integer),
                    ("shorthand", Text),
                    ("picked", Type::Boolean),
                ],
                rows.shorthands,
            )?,
            keys: relation(
                &[
                    ("key", Integer),
                    ("declaration", Integer),
                    ("variable", Text),
                    ("text", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.keys,
            )?,
            key_attributes: relation(
                &[
                    ("key", Integer),
                    ("attribute", Text),
                    ("start", Integer),
                    ("end", Integer),
                ],
                rows.key_attributes,
            )?,
            images: relation(
                &[("expression", Integer), ("operand", Integer)],
                rows.images,
            )?,
            image_spans: relation(&spans("expression"), rows.image_spans)?,
            negations: relation(
                &[("expression", Integer), ("operand", Integer)],
                rows.negations,
            )?,
            nary: relation(&[("expression", Integer), ("operator", Text)], rows.nary)?,
            nary_operands: relation(
                &[("expression", Integer), ("operand", Integer)],
                rows.nary_operands,
            )?,
            nary_spans: relation(&spans("expression"), rows.nary_spans)?,
            groupings: relation(&[("expression", Integer), ("name", Text)], rows.groupings)?,
            grouping_spans: relation(&spans("expression"), rows.grouping_spans)?,
        })
    }
}

/// The rows of [`Facts::symbols`], from the operators the parser knows.
fn symbols() -> Vec<Vec<Value>> {
    let unary = UnaryOperator::ALL
        .into_iter()
        .filter_map(|operator| Some((operator.symbol(), 1, operator.function()?)));
    let binary = BinaryOperator::ALL
        .into_iter()
        .filter_map(|operator| Some((operator.symbol(), 2, operator.function()?)));

    unary
        .chain(binary)
        .map(|(symbol, arity, function)| vec![symbol.into(), arity.into(), function.into()])
        .collect()
}

/// The rows of [`Facts::folded_lists`] and [`Facts::exact_lists`], from the operators' list
/// forms.
fn lists() -> (Vec<Vec<Value>>, Vec<Vec<Value>>) {
    let mut folded = Vec::new();
    let mut exact = Vec::new();
    for operator in BinaryOperator::ALL {
        match operator.list_form() {
            ListForm::Never => {}
            ListForm::Folded => folded.push(vec![operator.symbol().into()]),
            ListForm::Exact(types) => {
                for ty in types {
                    exact.push(vec![operator.symbol().into(), (*ty).into()]);
                }
            }
        }
    }
    (folded, exact)
}

/// The aliases that the prelude and the program declare, each as the canonical text of the type
/// it stands for, so that wherever an alias's name is written, the type is recorded as that type.
#[derive(Clone, Debug, Default)]
pub(crate) struct Aliases(HashMap<String, String>);

impl Aliases {
    /// The aliases that `files` declare. An alias named like a declared type stands for nothing:
    /// the type keeps its name, and the clash is reported. Where an alias would stand for itself,
    /// being defined in terms of itself, its name stays, and that is reported too.
    pub(crate) fn new(files: &[&File]) -> Aliases {
        let items = || files.iter().flat_map(|file| &file.items);
        let types: HashSet<&str> = items()
            .filter_map(|item| match item {
                Item::Type(declaration) => Some(declaration.name.text.as_str()),
                _ => None,
            })
            .collect();
        let targets: HashMap<&str, &TypeExpression> = items()
            .filter_map(|item| match item {
                Item::Alias(alias) if !types.contains(alias.name.text.as_str()) => {
                    Some((alias.name.text.as_str(), &alias.target))
                }
                _ => None,
            })
            .collect();

        /// `ty`'s text, with each alias in it expanded, but those already being expanded.
        fn expanded(
            targets: &HashMap<&str, &TypeExpression>,
            ty: &TypeExpression,
            expanding: &RefCell<Vec<String>>,
        ) -> String {
            ty.text_with(&|name| {
                let target = targets.get(name)?;
                if expanding.borrow().iter().any(|other| other == name) {
                    return None;
                }
                expanding.borrow_mut().push(name.to_owned());
                let text = expanded(targets, target, expanding);
                expanding.borrow_mut().pop();
                Some(text)
            })
        }

        Aliases(
            targets
                .iter()
                .map(|(name, target)| {
                    let expanding = RefCell::new(vec![(*name).to_owned()]);
                    ((*name).to_owned(), expanded(&targets, target, &expanding))
                })
                .collect(),
        )
    }

    /// The canonical text of `ty`, with each alias's name in it replaced by the text of the type
    /// it stands for.
    pub(crate) fn text(&self, ty: &TypeExpression) -> String {
        ty.text_with(&|name| self.0.get(name).cloned())
    }
}

/// How the heading of the parameter `parameter` is known among the variables of types: by
/// `heading of parameter`, which no type variable's name can be, since a name has no spaces.
pub(crate) fn heading_of(parameter: &str) -> String {
    format!("heading of {parameter}")
}

/// The rows of [`Facts::finite_types`], as the engine knows them: the scalar types, and the tuple
/// type with no attributes, which the rules can't work out from attributes' types (see
/// `Finiteness`).
fn finite_types() -> Vec<Vec<Value>> {
    let empty = Heading::new(Vec::new()).expect("no attributes, so none twice");
    [
        Type::Boolean,
        Type::Integer,
        Type::Text,
        Type::Approximate,
        Type::Tuple(empty),
    ]
    .into_iter()
    .filter(Type::is_finite)
    .map(|ty| vec![ty.to_string().as_str().into()])
    .collect()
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
        .map(|(name, ty)| Attribute::new(name, ty.clone()))
        .collect();

    Relation::new(layout, rows)
}

/// The rows of each relation, collected while walking the syntax trees.
#[derive(Default)]
struct Rows {
    last_number: i64,
    /// What each alias stands for, so that a type's text is that of the type it names.
    alias_types: Aliases,
    /// The types of the prelude's constants declared without one, by name, when a program is
    /// checked.
    constant_types: HashMap<String, String>,
    types: Vec<Vec<Value>>,
    aliases: Vec<Vec<Value>>,
    alias_uses: Vec<Vec<Value>>,
    supertypes: Vec<Vec<Value>>,
    components: Vec<Vec<Value>>,
    component_uses: Vec<Vec<Value>>,
    selectors: Vec<Vec<Value>>,
    constraints: Vec<Vec<Value>>,
    representations: Vec<Vec<Value>>,
    implementations: Vec<Vec<Value>>,
    definitions: Vec<Vec<Value>>,
    canonical: Vec<Vec<Value>>,
    inherited: Vec<Vec<Value>>,
    defined: Vec<Vec<Value>>,
    specializations: Vec<Vec<Value>>,
    transactions: Vec<Vec<Value>>,
    globals: Vec<Vec<Value>>,
    global_types: Vec<Vec<Value>>,
    global_initializers: Vec<Vec<Value>>,
    operators: Vec<Vec<Value>>,
    programs: Vec<Vec<Value>>,
    untyped: Vec<Vec<Value>>,
    parameters: Vec<Vec<Value>>,
    results: Vec<Vec<Value>>,
    returned: Vec<Vec<Value>>,
    declarations: Vec<Vec<Value>>,
    locals: Vec<Vec<Value>>,
    constants: Vec<Vec<Value>>,
    local_types: Vec<Vec<Value>>,
    initializers: Vec<Vec<Value>>,
    type_uses: Vec<Vec<Value>>,
    use_spans: Vec<Vec<Value>>,
    open_headings: Vec<Vec<Value>>,
    type_variables: Vec<Vec<Value>>,
    any_names: Vec<Vec<Value>>,
    bodies: Vec<Vec<Value>>,
    statements: Vec<Vec<Value>>,
    ancestors: Vec<Vec<Value>>,
    flow: Vec<Vec<Value>>,
    entries: Vec<Vec<Value>>,
    exits: Vec<Vec<Value>>,
    conditions: Vec<Vec<Value>>,
    calls: Vec<Vec<Value>>,
    function_calls: Vec<Vec<Value>>,
    call_spans: Vec<Vec<Value>>,
    arguments: Vec<Vec<Value>>,
    argument_spans: Vec<Vec<Value>>,
    named: Vec<Vec<Value>>,
    assignments: Vec<Vec<Value>>,
    assignment_spans: Vec<Vec<Value>>,
    expressions: Vec<Vec<Value>>,
    expression_spans: Vec<Vec<Value>>,
    literals: Vec<Vec<Value>>,
    approximate_literals: Vec<Vec<Value>>,
    approximate_values: Vec<Vec<Value>>,
    approximate_underflows: Vec<Vec<Value>>,
    references: Vec<Vec<Value>>,
    operations: Vec<Vec<Value>>,
    operands: Vec<Vec<Value>>,
    conditionals: Vec<Vec<Value>>,
    relation_literals: Vec<Vec<Value>>,
    tuple_literals: Vec<Vec<Value>>,
    headed: Vec<Vec<Value>>,
    literal_headings: Vec<Vec<Value>>,
    tuples: Vec<Vec<Value>>,
    tuple_attributes: Vec<Vec<Value>>,
    attribute_spans: Vec<Vec<Value>>,
    chained: Vec<Vec<Value>>,
    listed: Vec<Vec<Value>>,
    listed_spans: Vec<Vec<Value>>,
    renaming_spans: Vec<Vec<Value>>,
    computed: Vec<Vec<Value>>,
    computed_spans: Vec<Vec<Value>>,
    in_row: Vec<Vec<Value>>,
    where_conditions: Vec<Vec<Value>>,
    restrictions: Vec<Vec<Value>>,
    restriction_spans: Vec<Vec<Value>>,
    extractions: Vec<Vec<Value>>,
    extraction_spans: Vec<Vec<Value>>,
    memberships: Vec<Vec<Value>>,
    as_relations: Vec<Vec<Value>>,
    shorthands: Vec<Vec<Value>>,
    keys: Vec<Vec<Value>>,
    key_attributes: Vec<Vec<Value>>,
    images: Vec<Vec<Value>>,
    image_spans: Vec<Vec<Value>>,
    negations: Vec<Vec<Value>>,
    nary: Vec<Vec<Value>>,
    nary_operands: Vec<Vec<Value>>,
    nary_spans: Vec<Vec<Value>>,
    combinations: Vec<Vec<Value>>,
    combination_operands: Vec<Vec<Value>>,
    combination_spans: Vec<Vec<Value>>,
    /// The `extend` and `replace` operations whose values are being gathered, outermost first:
    /// the operations whose tuples are in scope in the expressions being gathered.
    rows: Vec<i64>,
    groupings: Vec<Vec<Value>>,
    grouping_spans: Vec<Vec<Value>>,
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
    /// it is `checked`, what the rules check about them too. A program's `program` takes the type
    /// of a parameter written without one from the `program` of `prelude`.
    fn file(&mut self, file: &File, which: &str, checked: bool, prelude: Option<&File>) {
        for item in &file.items {
            match item {
                Item::Alias(alias) => {
                    let number = self.declare(&alias.name.span, which);
                    self.aliases.push(vec![text(&alias.name), number.into()]);
                    for name in alias.target.names() {
                        self.alias_uses.push(vec![text(&alias.name), text(name)]);
                    }
                    if checked {
                        self.type_uses_in(&alias.target, "alias");
                    }
                }

                Item::Type(declaration) => {
                    let number = self.declare(&declaration.name.span, which);
                    self.types
                        .push(vec![text(&declaration.name), number.into()]);
                    for supertype in &declaration.supertypes {
                        self.supertypes
                            .push(vec![text(&declaration.name), text(supertype)]);
                        if checked {
                            self.type_use(supertype);
                        }
                    }
                    // A type with several supertypes and no definition has the values they
                    // have in common, and so their possible representations.
                    if declaration.definition.is_some() || declaration.supertypes.len() > 1 {
                        let files: Vec<&File> = prelude.into_iter().chain([file]).collect();
                        self.definition(
                            &files,
                            which,
                            checked,
                            &declaration.name,
                            declaration.definition.as_ref(),
                        );
                    }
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
                    self.supplied(number, which, checked, program, prelude);
                    self.routine(number, which, checked, &[], None, program.body.as_ref());
                }

                Item::Global(global) => self.global(which, checked, global),
                Item::Constant(constant) => self.global_constant(which, checked, constant),
                Item::Implementation(implementation) => {
                    self.implementation(file, prelude, which, checked, implementation);
                }
            }
        }
    }

    /// The parameters of the `program` declaration numbered `number`, each with its type: the one
    /// written, or else the one the `program` of `prelude` gives the parameter of its name, as a
    /// program's `program` can leave it to.
    fn supplied(
        &mut self,
        number: i64,
        which: &str,
        checked: bool,
        program: &Program,
        prelude: Option<&File>,
    ) {
        for parameter in &program.parameters {
            let declaration = self.declare(&parameter.name.span, which);
            let ty = match (&parameter.ty, prelude) {
                (Some(ty), _) => Some(self.alias_types.text(ty)),
                (None, Some(prelude)) => prelude
                    .supplied(&parameter.name.text)
                    .and_then(|supplied| supplied.ty.as_ref())
                    .map(|ty| self.alias_types.text(ty)),
                (None, None) => None,
            };
            match ty {
                Some(ty) => self.parameters.push(vec![
                    number.into(),
                    text(&parameter.name),
                    ty.into(),
                    mode(parameter.mode).into(),
                    declaration.into(),
                ]),
                None => self
                    .untyped
                    .push(vec![declaration.into(), text(&parameter.name)]),
            }
            if checked && let Some(ty) = &parameter.ty {
                self.type_uses_in(ty, "other parameter");
            }
            if checked {
                self.keys(declaration, &parameter.name, &parameter.keys);
            }
        }
    }

    /// A global variable, declared in `file`. Its value, if it is declared with one, is
    /// evaluated by a statement of its own, which is in no routine's block and no transaction.
    fn global(&mut self, which: &str, checked: bool, global: &Local) {
        let number = self.declare(&global.name.span, which);
        self.globals.push(vec![number.into(), text(&global.name)]);
        if let Some(ty) = &global.ty {
            self.global_types
                .push(vec![number.into(), self.alias_types.text(ty).into()]);
        }
        if !checked {
            return;
        }

        if let Some(ty) = &global.ty {
            self.type_uses_in(ty, "global");
        }
        self.keys(number, &global.name, &global.keys);
        if let Some(value) = &global.value {
            let (statement, block) = (self.number(), self.number());
            let place = Place {
                routine: number,
                which,
                enclosing: Vec::new(),
                loops: Vec::new(),
                commit: None,
            };
            self.place_statement(&place, statement, block, 0);
            let expression = self.expression(number, statement, value);
            self.global_initializers
                .push(vec![number.into(), expression.into()]);
        }
    }

    /// A global constant, declared in `file`: a global whose value is evaluated by a statement
    /// of its own, as a global variable's is, and that is a constant, as a local constant is.
    /// Where its value isn't checked, as the prelude's constants' aren't when a program is, its
    /// type is the one it is declared with, or else the one the prelude's own check gave it.
    fn global_constant(&mut self, which: &str, checked: bool, constant: &Constant) {
        let number = self.declare(&constant.name.span, which);
        self.globals.push(vec![number.into(), text(&constant.name)]);
        self.constants.push(vec![number.into()]);
        let ty = match &constant.ty {
            Some(ty) => Some(self.alias_types.text(ty)),
            None if !checked => self.constant_types.get(&constant.name.text).cloned(),
            None => None,
        };
        if let Some(ty) = ty {
            self.global_types.push(vec![number.into(), ty.into()]);
        }
        if !checked {
            return;
        }

        if let Some(ty) = &constant.ty {
            self.type_uses_in(ty, "global");
        }
        self.keys(number, &constant.name, &constant.keys);
        let (statement, block) = (self.number(), self.number());
        let place = Place {
            routine: number,
            which,
            enclosing: Vec::new(),
            loops: Vec::new(),
            commit: None,
        };
        self.place_statement(&place, statement, block, 0);
        let expression = self.expression(number, statement, &constant.value);
        self.global_initializers
            .push(vec![number.into(), expression.into()]);
    }

    /// The definition of the type called `name`, among the types of `files`, if it has one: for
    /// each of its possible representations, its own and its supertypes', its components, its
    /// selector, which is a function named after the type, whose parameters are the components,
    /// and the constraint of each of its own, if it has one, checked as the body of a function of
    /// the components that has no name, and so can't be called; and its constraint of its own,
    /// if it has one, checked as the body of a function of its supertypes' components.
    fn definition(
        &mut self,
        files: &[&File],
        which: &str,
        checked: bool,
        name: &Name,
        definition: Option<&TypeDefinition>,
    ) {
        if definition.is_some() {
            self.defined.push(vec![text(name)]);
        }
        for (owner, representation) in representations(files, &name.text) {
            let own = owner.name.text == name.text;
            let parameters: Vec<Parameter> = representation
                .components
                .iter()
                .map(|component| Parameter {
                    mode: Mode::Const,
                    name: component.name.clone(),
                    ty: component.ty.clone(),
                    keys: Vec::new(),
                    span: component.span.clone(),
                })
                .collect();
            // Each selector is declared where its representation is, which tells a type's apart.
            let selector = self.declare(&representation.span, which);
            if !own {
                self.inherited.push(vec![selector.into()]);
            }
            let names: Vec<&str> = representation
                .components
                .iter()
                .map(|component| component.name.text.as_str())
                .collect();
            self.representations.push(vec![
                selector.into(),
                format!("{{{}}}", names.join(", ")).into(),
            ]);
            for component in &representation.components {
                self.components.push(vec![
                    text(name),
                    text(&component.name),
                    self.alias_types.text(&component.ty).into(),
                    selector.into(),
                ]);
                for used in component.ty.names() {
                    self.component_uses.push(vec![text(name), text(used)]);
                }
            }

            self.operators
                .push(vec![selector.into(), text(name), "function".into()]);
            self.selectors.push(vec![selector.into(), text(name)]);
            let declarations = self.heading(selector, which, &parameters);
            self.results.push(vec![selector.into(), text(name)]);
            if !checked || !own {
                continue;
            }

            for (component, declaration) in representation.components.iter().zip(declarations) {
                self.type_uses_in(&component.ty, "component");
                self.keys(declaration, &component.name, &component.keys);
            }
            if let Some(constraint) = &representation.constraint {
                let routine = self.declare(&constraint.span(), which);
                self.constraints
                    .push(vec![routine.into(), text(name), selector.into()]);
                self.heading(routine, which, &parameters);
                let body = Block {
                    statements: Vec::new(),
                    value: Some(constraint.clone()),
                    span: constraint.span(),
                };
                self.body(routine, which, &body);
            }
        }

        if let Some(constraint) = definition.and_then(|definition| definition.constraint.as_ref()) {
            let routine = self.declare(&constraint.span(), which);
            self.specializations.push(vec![routine.into(), text(name)]);
            if checked {
                let parameters: Vec<Parameter> = inherited_components(files, &name.text)
                    .into_iter()
                    .map(|component| Parameter {
                        mode: Mode::Const,
                        name: component.name.clone(),
                        ty: component.ty.clone(),
                        keys: Vec::new(),
                        span: component.span.clone(),
                    })
                    .collect();
                self.heading(routine, which, &parameters);
                let body = Block {
                    statements: Vec::new(),
                    value: Some(constraint.clone()),
                    span: constraint.span(),
                };
                self.body(routine, which, &body);
            }
        }
    }

    /// The implementation `implementation`, in `file`. Its type is the one it names, and each of
    /// its definitions is checked as the body of a function whose parameters are all of the
    /// type's components, of each of its possible representations, its own and its supertypes',
    /// as its declaration in the same file has them: a type is implemented where it is declared.
    fn implementation(
        &mut self,
        file: &File,
        prelude: Option<&File>,
        which: &str,
        checked: bool,
        implementation: &Implementation,
    ) {
        let number = self.declare(&implementation.ty.span, which);
        self.implementations
            .push(vec![number.into(), text(&implementation.ty)]);
        for name in implementation.canonical.iter().flatten() {
            let [start, end] = span(&name.span);
            self.canonical
                .push(vec![number.into(), text(name), start, end]);
        }
        if !checked {
            return;
        }

        self.type_use(&implementation.ty);
        let declared = file
            .items
            .iter()
            .any(|item| matches!(item, Item::Type(ty) if ty.name.text == implementation.ty.text));
        let files: Vec<&File> = prelude.into_iter().chain([file]).collect();
        let mut seen: HashSet<&str> = HashSet::new();
        let parameters: Vec<Parameter> = representations(&files, &implementation.ty.text)
            .into_iter()
            .filter(|_| declared)
            .flat_map(|(_, representation)| &representation.components)
            .filter(|component| seen.insert(component.name.text.as_str()))
            .map(|component| Parameter {
                mode: Mode::Const,
                name: component.name.clone(),
                ty: component.ty.clone(),
                keys: Vec::new(),
                span: component.span.clone(),
            })
            .collect();
        for definition in &implementation.definitions {
            let routine = self.declare(&definition.span, which);
            let [start, end] = span(&definition.name.span);
            self.definitions.push(vec![
                routine.into(),
                number.into(),
                text(&definition.name),
                start,
                end,
            ]);
            self.heading(routine, which, &parameters);
            let body = Block {
                statements: Vec::new(),
                value: Some(definition.value.clone()),
                span: definition.span.clone(),
            };
            self.body(routine, which, &body);
        }
    }

    /// The parameters of the routine numbered `number`.
    fn heading(&mut self, number: i64, which: &str, parameters: &[Parameter]) -> Vec<i64> {
        let mut declarations = Vec::new();
        for parameter in parameters {
            let declaration = self.declare(&parameter.name.span, which);
            self.parameters.push(vec![
                number.into(),
                text(&parameter.name),
                self.alias_types.text(&parameter.ty).into(),
                mode(parameter.mode).into(),
                declaration.into(),
            ]);
            declarations.push(declaration);
        }
        declarations
    }

    /// `keys`, those of the variable, constant, or component called `name` and declared as
    /// `declaration`.
    fn keys(&mut self, declaration: i64, name: &Name, keys: &[Key]) {
        for key in keys {
            let number = self.number();
            let attributes: Vec<&str> = key
                .attributes
                .iter()
                .map(|attribute| attribute.text.as_str())
                .collect();
            let [start, end] = span(&key.span);
            self.keys.push(vec![
                number.into(),
                declaration.into(),
                text(name),
                format!("key {{{}}}", attributes.join(", ")).into(),
                start,
                end,
            ]);
            for attribute in &key.attributes {
                let [start, end] = span(&attribute.span);
                self.key_attributes
                    .push(vec![number.into(), text(attribute), start, end]);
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
        result: Option<&TypeExpression>,
        body: Option<&Block>,
    ) {
        let declarations = self.heading(number, which, parameters);
        if let Some(ty) = result {
            self.results
                .push(vec![number.into(), self.alias_types.text(ty).into()]);
        }

        if !checked {
            return;
        }

        for (parameter, declaration) in parameters.iter().zip(declarations) {
            self.keys(declaration, &parameter.name, &parameter.keys);
        }

        let place = if result.is_some() {
            "function parameter"
        } else {
            "other parameter"
        };
        for parameter in parameters {
            self.type_uses_in(&parameter.ty, place);
        }
        if let Some(ty) = result {
            self.type_uses_in(ty, "result");
        }

        if let Some(body) = body {
            self.body(number, which, body);
        }
    }

    /// The body of the routine numbered `number`, from its entry to its exit.
    fn body(&mut self, number: i64, which: &str, body: &Block) {
        self.bodies.push(vec![number.into()]);
        let (entry, exit) = (self.number(), self.number());
        self.entries.push(vec![number.into(), entry.into()]);
        self.exits.push(vec![number.into(), exit.into()]);

        let place = Place {
            routine: number,
            which,
            enclosing: Vec::new(),
            loops: Vec::new(),
            commit: None,
        };
        let start = self.block(&place, body, exit);
        self.edge(entry, start);
    }

    /// The statements of a block at `place`, and the value it ends with, if it has one, which is
    /// evaluated at a node of its own after the statements. The block flows on to the node `next`
    /// when it ends. Returns the node control enters the block at: its first statement, its
    /// value, or `next` if it has neither. The value of a routine's body is its result.
    fn block(&mut self, place: &Place, contents: &Block, next: i64) -> i64 {
        let statements = &contents.statements;
        let block = self.number();
        let nodes: Vec<i64> = statements.iter().map(|_| self.number()).collect();
        let value = contents.value.as_ref().map(|value| (self.number(), value));
        let end = value.map_or(next, |(node, _)| node);

        for (position, (statement, &node)) in statements.iter().zip(&nodes).enumerate() {
            let after = nodes.get(position + 1).copied().unwrap_or(end);
            self.place_statement(place, node, block, position);
            match statement {
                Statement::Call(call) => {
                    self.call(place.routine, node, call);
                }
                Statement::Assignment(assignment) => {
                    self.assignment(place.routine, node, assignment);
                }
                Statement::Local(local) => self.local(place, node, local),
                Statement::Constant(constant) => self.constant(place, node, constant),
                Statement::If(statement) => {
                    self.if_statement(
                        place,
                        node,
                        &statement.branches,
                        &statement.otherwise,
                        after,
                    );
                    continue;
                }
                Statement::Loop(looped) => {
                    self.looped(place, node, block, position, looped, after);
                    continue;
                }
                // Outside a loop, or naming no loop around them, which the parser reports, they
                // go straight on.
                Statement::Break(jump) => {
                    let exit = place.jumps(jump).map_or(after, |jumps| jumps.exit);
                    self.edge(node, exit);
                    continue;
                }
                Statement::Continue(jump) => {
                    let test = place.jumps(jump).map_or(after, |jumps| jumps.test);
                    self.edge(node, test);
                    continue;
                }
                // A transaction's block runs and flows on to what follows it, as does a
                // `commit` in it. One outside a transaction, which the parser reports, goes
                // straight on.
                Statement::Transaction(transaction) => {
                    let [start, end] = span(&transaction.keyword);
                    self.transactions
                        .push(vec![node.into(), place.routine.into(), start, end]);
                    let mut inside = place.clone();
                    inside.enclosing.push(node);
                    inside.commit = Some(after);
                    let start = self.block(&inside, &transaction.body, after);
                    self.edge(node, start);
                    continue;
                }
                Statement::Commit(_) => {
                    self.edge(node, place.commit.unwrap_or(after));
                    continue;
                }
            }
            self.edge(node, after);
        }

        if let Some((node, value)) = value {
            self.place_statement(place, node, block, statements.len());
            let expression = self.expression(place.routine, node, value);
            if place.enclosing.is_empty() {
                self.returned
                    .push(vec![place.routine.into(), expression.into()]);
            }
            self.edge(node, next);
        }

        nodes.first().copied().unwrap_or(end)
    }

    /// Records the statement numbered `node` at `place`, at `position` in the block numbered
    /// `block`.
    fn place_statement(&mut self, place: &Place, node: i64, block: i64, position: usize) {
        self.statements.push(vec![
            node.into(),
            place.routine.into(),
            block.into(),
            (position as i64).into(),
        ]);
        for &ancestor in place.enclosing.iter().chain([&node]) {
            self.ancestors.push(vec![node.into(), ancestor.into()]);
        }
    }

    /// The `if` statement numbered `node` at `place`, with its branches, the first of which is
    /// its own and the rest its `else if`s, and its `else` block, which flows on to the node
    /// `next`.
    fn if_statement(
        &mut self,
        place: &Place,
        node: i64,
        branches: &[(Expression, Block)],
        otherwise: &Option<Block>,
        next: i64,
    ) {
        let ((condition, then), rest) = branches.split_first().expect("an if has a branch");
        let condition = self.expression(place.routine, node, condition);
        self.conditions.push(vec![node.into(), condition.into()]);

        let mut inside = place.clone();
        inside.enclosing.push(node);
        let start = self.block(&inside, then, next);
        self.edge(node, start);

        // When the condition fails: the next `else if`, which is an `if` statement alone in an
        // `else` block, or the `else` block, or straight on.
        if !rest.is_empty() {
            let (block, chained) = (self.number(), self.number());
            self.place_statement(&inside, chained, block, 0);
            self.edge(node, chained);
            self.if_statement(&inside, chained, rest, otherwise, next);
        } else if let Some(otherwise) = otherwise {
            let start = self.block(&inside, otherwise, next);
            self.edge(node, start);
        } else {
            self.edge(node, next);
        }
    }

    /// The loop numbered `node` at `place`, at `position` in the block numbered `block`, which
    /// flows on to the node `next` when it ends.
    fn looped(
        &mut self,
        place: &Place,
        node: i64,
        block: i64,
        position: usize,
        looped: &Loop,
        next: i64,
    ) {
        // A loop that tests first tests at its own node. One that tests after its body tests at
        // a node of its own, in the loop's place, and its own node only enters the body. One
        // that never tests goes back to its own node after its body, and on into the body
        // again, so only a `break` leaves it.
        let test = match &looped.test {
            Test::First(_) | Test::Never => node,
            Test::Last(_) => {
                let test = self.number();
                self.place_statement(place, test, block, position);
                test
            }
        };
        if let Test::First(condition) | Test::Last(condition) = &looped.test {
            let condition = self.expression(place.routine, test, condition);
            self.conditions.push(vec![test.into(), condition.into()]);
        }

        let mut inside = place.clone();
        inside.enclosing.push(node);
        inside.loops.push(Jumps {
            name: looped.label.as_ref().map(|label| label.text.clone()),
            test,
            exit: next,
        });
        let start = self.block(&inside, &looped.body, test);

        self.edge(test, start);
        match looped.test {
            Test::First(_) => self.edge(test, next),
            Test::Last(_) => {
                self.edge(test, next);
                self.edge(node, start);
            }
            Test::Never => {}
        }
    }

    /// An edge of the control-flow graph, from the node `from` to the node `to`.
    fn edge(&mut self, from: i64, to: i64) {
        self.flow.push(vec![from.into(), to.into()]);
    }

    /// A use of the type `ty` in the program.
    fn type_use(&mut self, ty: &Name) {
        let number = self.number();
        self.type_uses.push(vec![number.into(), text(ty)]);
        let [start, end] = span(&ty.span);
        self.use_spans.push(vec![number.into(), start, end]);
    }

    /// The uses of declared types in a type as written, which is at `place` (see
    /// [`Facts::open_headings`]), of a heading with `...` among its attributes, and of type
    /// variables and attributes named `_`, at any depth.
    fn type_uses_in(&mut self, ty: &TypeExpression, place: &str) {
        for name in ty.names() {
            self.type_use(name);
        }
        if let TypeExpression::Relation {
            others: Some(at), ..
        } = ty
        {
            let number = self.number();
            self.open_headings.push(vec![number.into(), place.into()]);
            let [start, end] = span(at);
            self.use_spans.push(vec![number.into(), start, end]);
        }
        self.holes_in(ty, place);
    }

    /// The type variables in `ty`, and the attributes named `_` in its headings, at any depth.
    fn holes_in(&mut self, ty: &TypeExpression, place: &str) {
        match ty {
            TypeExpression::Named(_) => {}
            TypeExpression::Variable { name, span: at } => {
                let number = self.number();
                self.type_variables
                    .push(vec![number.into(), text(name), place.into()]);
                let [start, end] = span(at);
                self.use_spans.push(vec![number.into(), start, end]);
            }
            TypeExpression::HeadingOf {
                parameter,
                span: at,
                ..
            } => {
                let number = self.number();
                self.type_variables.push(vec![
                    number.into(),
                    heading_of(&parameter.text).into(),
                    place.into(),
                ]);
                let [start, end] = span(at);
                self.use_spans.push(vec![number.into(), start, end]);
            }
            TypeExpression::Relation { heading, .. } => {
                for attribute in heading {
                    if attribute.name.text == "_" {
                        let number = self.number();
                        self.any_names.push(vec![number.into(), place.into()]);
                        let [start, end] = span(&attribute.name.span);
                        self.use_spans.push(vec![number.into(), start, end]);
                    }
                    self.holes_in(&attribute.ty, place);
                }
            }
            TypeExpression::Procedure { heading, .. } | TypeExpression::Tuple { heading, .. } => {
                for attribute in heading {
                    self.holes_in(&attribute.ty, place);
                }
            }
        }
    }

    /// A local variable declared at `place` by the statement numbered `statement`.
    fn local(&mut self, place: &Place, statement: i64, local: &Local) {
        let number = self.declare_local(place, statement, &local.name);
        if let Some(ty) = &local.ty {
            self.local_types
                .push(vec![number.into(), self.alias_types.text(ty).into()]);
            self.type_uses_in(ty, "local");
        }
        self.keys(number, &local.name, &local.keys);
        if let Some(value) = &local.value {
            self.initializer(number, place.routine, statement, value);
        }
    }

    /// A local constant declared at `place` by the statement numbered `statement`.
    fn constant(&mut self, place: &Place, statement: i64, constant: &Constant) {
        let number = self.declare_local(place, statement, &constant.name);
        self.constants.push(vec![number.into()]);
        if let Some(ty) = &constant.ty {
            self.local_types
                .push(vec![number.into(), self.alias_types.text(ty).into()]);
            self.type_uses_in(ty, "local");
        }
        self.keys(number, &constant.name, &constant.keys);
        self.initializer(number, place.routine, statement, &constant.value);
    }

    /// Records a local variable or constant called `name`, returning its number.
    fn declare_local(&mut self, place: &Place, statement: i64, name: &Name) -> i64 {
        let number = self.declare(&name.span, place.which);
        self.locals.push(vec![
            number.into(),
            place.routine.into(),
            text(name),
            statement.into(),
        ]);

        number
    }

    /// Records `value` as the value that the local numbered `local` is declared with.
    fn initializer(&mut self, local: i64, routine: i64, statement: i64, value: &Expression) {
        let expression = self.expression(routine, statement, value);
        self.initializers
            .push(vec![local.into(), expression.into()]);
    }

    /// A call made by the routine numbered `caller`, as the statement numbered `statement`.
    /// The relation literal numbered `id`, in `routine`, evaluated by `statement`, with its
    /// heading, if it is given, and its tuples, each an expression. A literal with a heading is a
    /// literal of the type the heading gives; one without has the type its tuples give it.
    fn relation_literal(
        &mut self,
        id: i64,
        routine: i64,
        statement: i64,
        heading: Option<&[AttributeType]>,
        tuples: &[Expression],
    ) {
        self.relation_literals.push(vec![id.into()]);
        if let Some(heading) = heading {
            self.headed.push(vec![id.into()]);
            for attribute in heading {
                self.literal_headings.push(vec![
                    id.into(),
                    text(&attribute.name),
                    self.alias_types.text(&attribute.ty).into(),
                ]);
                self.type_uses_in(&attribute.ty, "literal");
            }
            let ty = relation_type(heading.iter().map(|attribute| {
                (
                    attribute.name.text.clone(),
                    self.alias_types.text(&attribute.ty),
                )
            }));
            self.literals.push(vec![id.into(), ty.into()]);
        }

        for tuple in tuples {
            let tuple = self.expression(routine, statement, tuple);
            self.tuples.push(vec![tuple.into(), id.into()]);
        }
    }

    /// The `group` or `wrap` numbered `id`, which gathers the attributes `attributes` of its
    /// operand into one, `name`.
    fn grouping(&mut self, id: i64, attributes: &[Name], name: &Name) {
        for attribute in attributes {
            self.listed(id, attribute, attribute);
        }
        self.groupings.push(vec![id.into(), text(name)]);
        let [start, end] = span(&name.span);
        self.grouping_spans.push(vec![id.into(), start, end]);
    }

    /// The call statement or call expression `call` in the routine `caller`, evaluated by
    /// `statement`, with its arguments. Returns its number.
    fn call(&mut self, caller: i64, statement: i64, call: &Call) -> i64 {
        let number = self.number();
        self.calls.push(vec![
            number.into(),
            caller.into(),
            text(&call.name),
            statement.into(),
        ]);
        let [start, end] = span(&call.name.span);
        self.call_spans.push(vec![number.into(), start, end]);

        for argument in &call.arguments {
            let id = self.number();
            let expression = self.expression(caller, statement, &argument.value);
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

        number
    }

    /// An assignment in the routine numbered `routine`, as the statement numbered `statement`.
    fn assignment(&mut self, routine: i64, statement: i64, assignment: &Assignment) {
        let number = self.number();
        let expression = self.expression(routine, statement, &assignment.value);
        self.assignments.push(vec![
            number.into(),
            routine.into(),
            text(&assignment.target),
            statement.into(),
            expression.into(),
        ]);
        let [start, end] = span(&assignment.target.span);
        self.assignment_spans.push(vec![number.into(), start, end]);
        if let Some(shorthand) = &assignment.shorthand {
            self.shorthand(shorthand, &assignment.value);
        }
    }

    /// The shorthand `shorthand`, written as `value`.
    fn shorthand(&mut self, shorthand: &Shorthand, value: &Expression) {
        let picked = match shorthand.kind {
            ShorthandKind::Delete | ShorthandKind::IncludedDelete => !matches!(
                value,
                Expression::Restriction { right, .. } if matches!(right.as_ref(), Expression::Name(_))
            ),
            ShorthandKind::Update => matches!(value, Expression::Combination { .. }),
            ShorthandKind::Insert | ShorthandKind::DisjointInsert => false,
        };
        let [start, end] = span(&shorthand.keyword);
        self.shorthands.push(vec![
            start,
            end,
            shorthand.kind.keyword().into(),
            picked.into(),
        ]);
    }

    /// An expression in the routine numbered `routine`, evaluated by the statement numbered
    /// `statement`, returning its number.
    fn expression(&mut self, routine: i64, statement: i64, expression: &Expression) -> i64 {
        let id = self.number();
        self.expressions
            .push(vec![id.into(), routine.into(), statement.into()]);
        let [start, end] = span(&expression.span());
        self.expression_spans.push(vec![id.into(), start, end]);

        match expression {
            Expression::Integer { .. } => self.literals.push(vec![id.into(), "Integer".into()]),
            Expression::BinaryLiteral { .. } => {
                self.literals.push(vec![id.into(), "Binary".into()]);
            }
            Expression::Approximate { digits, .. } => {
                self.literals.push(vec![id.into(), "Approximate".into()]);
                self.approximate_literals
                    .push(vec![id.into(), digits.as_str().into()]);

                // The lexer only makes literals that Rust reads as numbers. One too large reads
                // as an infinity, and one too close to zero as zero.
                let nearest = digits.parse::<f64>().unwrap_or(f64::INFINITY);
                let mantissa = digits.split(['e', 'E']).next().unwrap_or_default();
                let nonzero = mantissa.chars().any(|c| matches!(c, '1'..='9'));
                if nearest == 0.0 && nonzero {
                    self.approximate_underflows.push(vec![id.into()]);
                } else if let Some(value) = Approximate::new(nearest) {
                    self.approximate_values.push(vec![id.into(), value.into()]);
                }
            }
            Expression::Text { .. } => self.literals.push(vec![id.into(), "Text".into()]),
            Expression::Boolean { .. } => self.literals.push(vec![id.into(), "Boolean".into()]),
            Expression::Name(variable) => {
                self.references.push(vec![id.into(), text(variable)]);
                for &operation in &self.rows {
                    self.in_row.push(vec![id.into(), operation.into()]);
                }
            }
            Expression::Call(call) => {
                let number = self.call(routine, statement, call);
                self.function_calls.push(vec![number.into(), id.into()]);
            }
            Expression::Tuple(tuple) => {
                self.tuple_literals.push(vec![id.into()]);
                for attribute in &tuple.attributes {
                    let value = self.expression(routine, statement, &attribute.value);
                    self.tuple_attributes.push(vec![
                        id.into(),
                        text(&attribute.name),
                        value.into(),
                    ]);
                    let [start, end] = span(&attribute.name.span);
                    self.attribute_spans
                        .push(vec![id.into(), text(&attribute.name), start, end]);
                }
            }
            Expression::Relation {
                heading, tuples, ..
            } => self.relation_literal(id, routine, statement, heading.as_deref(), tuples),
            Expression::Group {
                operand,
                attributes,
                name,
                ..
            } => {
                self.chained(id, routine, statement, operand, "group");
                self.grouping(id, attributes, name);
            }
            Expression::Wrap {
                operand,
                attributes,
                name,
                ..
            } => {
                self.chained(id, routine, statement, operand, "wrap");
                self.grouping(id, attributes, name);
            }
            Expression::Ungroup {
                operand, attribute, ..
            } => {
                self.chained(id, routine, statement, operand, "ungroup");
                self.listed(id, attribute, attribute);
            }
            Expression::Unwrap {
                operand, attribute, ..
            } => {
                self.chained(id, routine, statement, operand, "unwrap");
                self.listed(id, attribute, attribute);
            }
            Expression::Tclose { operand, .. } => {
                self.chained(id, routine, statement, operand, "tclose");
            }
            Expression::Where {
                operand, condition, ..
            } => {
                self.chained(id, routine, statement, operand, "where");
                self.rows.push(id);
                let condition = self.expression(routine, statement, condition);
                self.rows.pop();
                self.where_conditions
                    .push(vec![id.into(), condition.into()]);
            }
            Expression::Extract {
                operand, attribute, ..
            } => {
                let operand = self.expression(routine, statement, operand);
                self.extractions
                    .push(vec![id.into(), operand.into(), text(attribute)]);
                let [start, end] = span(&attribute.span);
                self.extraction_spans.push(vec![id.into(), start, end]);
            }
            Expression::Membership {
                element, relation, ..
            } => {
                let element = self.expression(routine, statement, element);
                let relation = self.expression(routine, statement, relation);
                self.memberships
                    .push(vec![id.into(), element.into(), relation.into()]);
            }
            Expression::AsRelation {
                operand, shorthand, ..
            } => {
                let operand = self.expression(routine, statement, operand);
                self.as_relations
                    .push(vec![id.into(), operand.into(), shorthand.keyword().into()]);
            }
            Expression::Image {
                operand, keyword, ..
            } => {
                let operand = self.expression(routine, statement, operand);
                self.images.push(vec![id.into(), operand.into()]);
                let [start, end] = span(keyword);
                self.image_spans.push(vec![id.into(), start, end]);
                for &operation in &self.rows {
                    self.in_row.push(vec![id.into(), operation.into()]);
                }
            }
            Expression::Project {
                operand,
                attributes,
                ..
            } => {
                self.chained(id, routine, statement, operand, "project");
                for renaming in attributes {
                    self.listed(id, &renaming.attribute, &renaming.name);
                }
            }
            Expression::Remove {
                operand,
                attributes,
                ..
            } => {
                self.chained(id, routine, statement, operand, "remove");
                for attribute in attributes {
                    self.listed(id, attribute, attribute);
                }
            }
            Expression::Rename {
                operand,
                attributes,
                ..
            } => {
                self.chained(id, routine, statement, operand, "rename");
                for renaming in attributes {
                    self.listed(id, &renaming.attribute, &renaming.name);
                }
            }
            Expression::Combination {
                operator,
                operands,
                keyword,
                ..
            } => self.combination(
                id,
                routine,
                statement,
                operator.keyword(),
                operands,
                keyword,
            ),
            Expression::Restriction {
                operator,
                left,
                right,
                keyword,
                ..
            } => {
                let left = self.expression(routine, statement, left);
                let right = self.expression(routine, statement, right);
                self.restrictions.push(vec![
                    id.into(),
                    operator.keyword().into(),
                    left.into(),
                    right.into(),
                ]);
                let [start, end] = span(keyword);
                self.restriction_spans.push(vec![id.into(), start, end]);
            }
            Expression::Nary {
                operator:
                    operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Xor),
                operands,
                keyword,
                ..
            } => self.combination(id, routine, statement, operator.symbol(), operands, keyword),
            Expression::Nary {
                operator,
                operands,
                keyword,
                ..
            } => {
                self.nary.push(vec![id.into(), operator.symbol().into()]);
                let [start, end] = span(keyword);
                self.nary_spans.push(vec![id.into(), start, end]);
                for operand in operands {
                    let operand = self.expression(routine, statement, operand);
                    self.nary_operands.push(vec![id.into(), operand.into()]);
                }
            }
            Expression::Extend {
                operand,
                attributes,
                ..
            } => {
                self.chained(id, routine, statement, operand, "extend");
                self.computed(id, routine, statement, attributes);
            }
            Expression::Replace {
                operand,
                attributes,
                ..
            } => {
                self.chained(id, routine, statement, operand, "replace");
                for computed in attributes {
                    self.listed(id, &computed.attribute, &computed.attribute);
                }
                self.computed(id, routine, statement, attributes);
            }
            Expression::Unary {
                operator: UnaryOperator::Not,
                operand,
                ..
            } => {
                let operand = self.expression(routine, statement, operand);
                self.negations.push(vec![id.into(), operand.into()]);
            }
            Expression::Unary {
                operator, operand, ..
            } => {
                self.operations
                    .push(vec![id.into(), operator.symbol().into(), 1.into()]);
                self.operand(id, routine, statement, operand, "operand");
            }
            Expression::Binary {
                operator:
                    operator @ (BinaryOperator::And
                    | BinaryOperator::Or
                    | BinaryOperator::Xor
                    | BinaryOperator::Implies),
                left,
                right,
                span: at,
            } => {
                self.combination(
                    id,
                    routine,
                    statement,
                    operator.symbol(),
                    [&**left, &**right],
                    at,
                );
            }
            Expression::Binary {
                operator,
                left,
                right,
                ..
            } => {
                self.operations
                    .push(vec![id.into(), operator.symbol().into(), 2.into()]);
                self.operand(id, routine, statement, left, "left");
                self.operand(id, routine, statement, right, "right");
            }
            Expression::If {
                condition,
                then,
                otherwise,
                ..
            } => {
                let condition = self.expression(routine, statement, condition);
                let then = self.expression(routine, statement, then);
                let otherwise = self.expression(routine, statement, otherwise);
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

    /// The combination of relations numbered `id`, with `operator` as written at `at`, of
    /// `operands`, in `routine`, evaluated by `statement`.
    fn combination<'e>(
        &mut self,
        id: i64,
        routine: i64,
        statement: i64,
        operator: &str,
        operands: impl IntoIterator<Item = &'e Expression>,
        at: &Span,
    ) {
        self.combinations.push(vec![id.into(), operator.into()]);
        let [start, end] = span(at);
        self.combination_spans.push(vec![id.into(), start, end]);
        for operand in operands {
            let operand = self.expression(routine, statement, operand);
            self.combination_operands
                .push(vec![id.into(), operand.into()]);
        }
    }

    /// The operation of the relational chain numbered `id`, with `operator` as written, applied
    /// to `operand`, in `routine`, evaluated by `statement`.
    fn chained(
        &mut self,
        id: i64,
        routine: i64,
        statement: i64,
        operand: &Expression,
        operator: &str,
    ) {
        let operand = self.expression(routine, statement, operand);
        self.chained
            .push(vec![id.into(), operand.into(), operator.into()]);
    }

    /// The attributes that the `extend` or `replace` numbered `id` gives values, in `routine`,
    /// evaluated by `statement`, with the expressions that compute them, in which the tuple of
    /// its operand is in scope.
    fn computed(&mut self, id: i64, routine: i64, statement: i64, attributes: &[Computed]) {
        self.rows.push(id);
        for computed in attributes {
            let value = self.expression(routine, statement, &computed.value);
            self.computed
                .push(vec![id.into(), text(&computed.attribute), value.into()]);
            if let Some(shorthand) = &computed.shorthand {
                self.shorthand(shorthand, &computed.value);
            }
            let [start, end] = span(&computed.attribute.span);
            self.computed_spans
                .push(vec![id.into(), text(&computed.attribute), start, end]);
        }
        self.rows.pop();
    }

    /// The attribute `attribute`, which the operation of the relational chain numbered `id`
    /// names, and the name it has in the result: `becomes`, which is the attribute itself where
    /// no `as` gives it another.
    fn listed(&mut self, id: i64, attribute: &Name, becomes: &Name) {
        self.listed
            .push(vec![id.into(), text(attribute), text(becomes)]);
        let [start, end] = span(&attribute.span);
        self.listed_spans
            .push(vec![id.into(), text(attribute), start, end]);
        if becomes.span != attribute.span {
            let [start, end] = span(&becomes.span);
            self.renaming_spans
                .push(vec![id.into(), text(becomes), start, end]);
        }
    }

    /// An operand of the operation numbered `operation`, in the role `role`, returning its
    /// number.
    fn operand(
        &mut self,
        operation: i64,
        routine: i64,
        statement: i64,
        operand: &Expression,
        role: &str,
    ) -> i64 {
        let id = self.expression(routine, statement, operand);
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
