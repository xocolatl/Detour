//! Generating Rust from a checked Detour program.
//!
//! The back end turns a program into the `main.rs` of a Rust crate that depends on the runtime,
//! `detour-runtime`; building that crate with Cargo produces the program's executable. Rust is
//! the target so that the runtime and the relational engine are ordinary Rust that generated
//! code calls directly, and so that the Rust compiler can optimize across both.
//!
//! The generated file has a module `program` with one Rust function per routine: each Detour
//! procedure, and the `program` declaration. The Rust `main` hands the `program` function to the
//! runtime, together with how to pass it what its heading asks for from what the runtime
//! supplies (see [`SUPPLIED`]). The runtime and the standard library are always named by
//! absolute paths, such as `::detour_runtime::Text` and `::core::primitive::bool`, so no Detour
//! name can hide them.
//!
//! The prelude's routines. A routine the prelude declares without a body is built into the
//! runtime (see [`BUILTINS`]), and one it declares with a body is Detour, generated as the
//! program's routines are, into a module `prelude`, which has only those the program uses,
//! directly or through others. What the checker says about a body, such as each expression's
//! type, is by where the body is in its own file, so the prelude's bodies are generated from
//! the prelude's own check (see `detour_check::check_prelude`), which a program's check doesn't
//! include. Calls name them through `crate::prelude::`.
//!
//! Names. A function or procedure keeps its Detour name, unless the program has several of that
//! name: overloads become `__show_1`, `__show_2`, and so on, in the order they are declared.
//! Calls name them through `self::`, since a Detour variable can have the same name, and the
//! Rust local would hide the function. The
//! `program` declaration has no name, and becomes `__program`. Detour names can't start with
//! `__`, so made-up names never clash with real ones. A Detour name that is a Rust keyword
//! becomes a raw identifier, such as `r#type`, except for the keywords that can't be raw
//! (`self`, `Self`, `super`, `crate`), which go into the `__` namespace too.
//!
//! Parameters. A `const` parameter is passed by value if its type is cheap to copy, `Boolean`
//! and `Approximate`, and by reference otherwise, which is how the runtime takes them as well.
//! An Integer can be of any size, so it isn't cheap to copy in general, though most fit in a
//! machine word, as the runtime holds them where they do. A
//! `var` parameter is passed as a mutable reference. An `out` parameter becomes a return value,
//! several of them a tuple, in the order the heading declares them; inside the routine it
//! starts as an uninitialized local, and the statement that gives it a value assigns to it.
//! Rust's own check that variables are assigned before use then agrees with the checker's.
//!
//! Variables. A local variable is a Rust local, declared where the Detour one is, and so is an
//! `out` parameter, declared at the start. A local constant is a Rust local that isn't `mut`. Both
//! are owned by the routine, unlike `const` and `var` parameters, which belong to the caller. An
//! assignment, or a local variable's declaration, that reads a value that isn't cheap to copy from
//! a variable moves it where the checker says nothing needs the variable's value afterwards (see
//! `detour_check::Checked::moves`), and clones it, which for `Text` only counts one more
//! reference, where something does.
//!
//! Operations. An operator calls the function the checker resolved it to (see
//! `detour_check::Checked::function`), a built-in written as [`BUILTINS`] says. Arithmetic and
//! concatenation are runtime functions, which take Integers and Texts by reference and
//! Approximates by value, as `const` parameters are passed, and return their results. A
//! comparison is Rust's comparison of the two operands, held the same way, and a unary `+` on an
//! Approximate is its operand. A unary `-` applied to an integer literal that fits in a machine
//! word is a negative literal, which saves negating it when the program runs. The
//! language's own operators call no function: between Booleans, `and`, `or`, and `not` are
//! Rust's `&&`, `||`, and `!`, which evaluate the right operand only when the left doesn't
//! decide, `a implies b` is `!a || b`, which does the same, and `a xor b` is `a != b`.
//!
//! A function's name used as a value is the relation the function defines, and `not`,
//! `implies`, `or`, and `xor` of relations with attributes, and the unions, are what they are of
//! relations. None of them is built whole: in a join, each is
//! applied to the operands evaluated before it, once they give it what the checker says
//! something must, going through every value of the type of each other attribute it needs (see
//! [`Generator::joined`]).
//!
//! An `if` expression is Rust's `if`, so only the chosen branch is evaluated. Where its value is
//! passed by reference, as a Text argument is, each branch gives a reference. A branch that is a
//! new value, rather than a variable, is first stored in a temporary declared, without a value,
//! just before the statement, so that the value outlives the branch: Rust drops a temporary
//! made in a branch at the end of the branch. Temporaries are named `__t0`, `__t1`, and so on,
//! in the `__` namespace, where no Detour name can be. A temporary is `mut`, since one needed by
//! a loop's condition is given a new value on every pass.
//!
//! Loops. Every loop has a label, `'__loop0`, `'__loop1`, and so on, so that `break` and
//! `continue` say which loop they mean. Rust has no loop that tests after its body, so
//! `loop [ ... ] while c;` is a `loop` whose body is a block labelled `'__body0` and so on,
//! followed by the test; `continue` breaks out of that block, so that the test still runs.
//!
//! Transactions. A transaction is a block labelled `'__transaction0`, `'__transaction1`, and so
//! on, and `commit` breaks out of the innermost. A transaction does nothing more yet: until
//! there is error handling, any error ends the program, so every transaction commits.
//!
//! Tuples. A tuple is the runtime's `TupleValue`, which holds its heading and its values in the
//! order of its attributes' names, as a relation's tuples are laid out, so that a tuple can be
//! a relation's attribute value as it is. Two are compared with Rust's equality.
//!
//! Procedure values. A procedure value is data, not a closure, so that two can be compared and
//! held in relations: the number of its procedure, and the arguments it has bound, as values.
//! Each procedure made a value gets its number where that is first generated, and the function
//! `__call` calls whichever procedure a value has, with its bound arguments and the rest, each
//! read back from a value into the Rust type its parameter takes.
//!
//! The database. A program's global variables are the fields of a struct, `__Database`, of
//! which there is one, in a static behind a mutex, made with each variable's value before the
//! program starts. Reading a global takes the lock, copies the value, and lets go, and
//! assigning one works out the value first and then takes the lock to store it, so the lock is
//! never held across anything else, and never taken twice at once. Copying is cheap, since a
//! relation is shared rather than copied, and most Integers fit in a machine word.
//!
//! The input must have passed the checker without problems, and everything the checker accepts
//! can be translated. So anything missing from the checker's results, such as a call that
//! didn't resolve, is a bug in the compiler, reported as an [`InternalError`].

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;

use detour_check::{Checked, Declaration, Source, inherited_components, representations};
use detour_syntax::ast::{
    Argument, Assignment, BinaryOperator, Block, Call, Combiner, ComponentDefinition, Computed,
    Constant, Expression, File, IfStatement, Implementation, Item, Jump, Key, Local, Loop, Mode,
    Name, Operator, OperatorKind, Parameter, Renaming, Restrictor, Shorthand, ShorthandKind, Span,
    Statement, Test, Transaction, TupleLiteral, TypeDeclaration, TypeExpression, UnaryOperator,
};
use detour_syntax::ast::{relation_type, tuple_type};
use detour_syntax::parser::parse_type;

/// How each built-in operator the prelude declares is written in Rust, by its heading as
/// [`heading`] writes it. The functions are the ones the operator symbols call.
const BUILTINS: &[(&str, Builtin)] = {
    use Builtin::{Function, Generic, Infix, Operand, Partial};
    &[
        (
            "write{stream: WriteStream, text: Text}",
            Function("::detour_runtime::write"),
        ),
        (
            "write_line{stream: WriteStream, line: Text}",
            Function("::detour_runtime::write_line"),
        ),
        (
            "read_line{stream: ReadStream, out line: Relation {line: Text}}",
            Function("::detour_runtime::read_line"),
        ),
        (
            "count{relation: Relation {...}}",
            Function("::detour_runtime::count"),
        ),
        (
            "value_from{relation: Relation {_: type T}}",
            Generic("::detour_runtime::value_from"),
        ),
        (
            "tuple_from{relation: Relation {...}}",
            Function("::detour_runtime::tuple_from"),
        ),
        (
            "sum{relation: Relation {sum: Integer, ...}}",
            Function("::detour_runtime::aggregate::sum_integers"),
        ),
        (
            "sum{relation: Relation {sum: Approximate, ...}}",
            Function("::detour_runtime::aggregate::sum_approximates"),
        ),
        (
            "avg{relation: Relation {avg: Approximate, ...}}",
            Function("::detour_runtime::aggregate::avg"),
        ),
        (
            "max{relation: Relation {max: Integer, ...}}",
            Function("::detour_runtime::aggregate::max_integer"),
        ),
        (
            "max{relation: Relation {max: Approximate, ...}}",
            Function("::detour_runtime::aggregate::max_approximate"),
        ),
        (
            "max{relation: Relation {max: Text, ...}}",
            Function("::detour_runtime::aggregate::max_text"),
        ),
        (
            "min{relation: Relation {min: Integer, ...}}",
            Function("::detour_runtime::aggregate::min_integer"),
        ),
        (
            "min{relation: Relation {min: Approximate, ...}}",
            Function("::detour_runtime::aggregate::min_approximate"),
        ),
        (
            "min{relation: Relation {min: Text, ...}}",
            Function("::detour_runtime::aggregate::min_text"),
        ),
        (
            "all{relation: Relation {all: Boolean, ...}}",
            Function("::detour_runtime::aggregate::all"),
        ),
        (
            "any{relation: Relation {any: Boolean, ...}}",
            Function("::detour_runtime::aggregate::any"),
        ),
        ("equal{left: Boolean, right: Boolean}", Infix("==")),
        ("equal{left: Integer, right: Integer}", Infix("==")),
        ("equal{left: Text, right: Text}", Infix("==")),
        ("equal{left: Approximate, right: Approximate}", Infix("==")),
        ("equal{left: Binary, right: Binary}", Infix("==")),
        ("equal{left: Ephemeral, right: Ephemeral}", Infix("==")),
        ("not_equal{left: Boolean, right: Boolean}", Infix("!=")),
        ("not_equal{left: Integer, right: Integer}", Infix("!=")),
        ("not_equal{left: Text, right: Text}", Infix("!=")),
        ("not_equal{left: Binary, right: Binary}", Infix("!=")),
        (
            "not_equal{left: Approximate, right: Approximate}",
            Infix("!="),
        ),
        ("not_equal{left: Ephemeral, right: Ephemeral}", Infix("!=")),
        ("less{left: Integer, right: Integer}", Infix("<")),
        ("less{left: Text, right: Text}", Infix("<")),
        ("less{left: Approximate, right: Approximate}", Infix("<")),
        ("less_or_equal{left: Integer, right: Integer}", Infix("<=")),
        ("less_or_equal{left: Text, right: Text}", Infix("<=")),
        (
            "less_or_equal{left: Approximate, right: Approximate}",
            Infix("<="),
        ),
        ("greater{left: Integer, right: Integer}", Infix(">")),
        ("greater{left: Text, right: Text}", Infix(">")),
        ("greater{left: Approximate, right: Approximate}", Infix(">")),
        (
            "greater_or_equal{left: Integer, right: Integer}",
            Infix(">="),
        ),
        ("greater_or_equal{left: Text, right: Text}", Infix(">=")),
        (
            "greater_or_equal{left: Approximate, right: Approximate}",
            Infix(">="),
        ),
        (
            "identity{operand: Integer}",
            Function("::detour_runtime::identity"),
        ),
        ("identity{operand: Approximate}", Operand),
        (
            "negate{operand: Integer}",
            Function("::detour_runtime::negate"),
        ),
        (
            "negate{operand: Approximate}",
            Function("::detour_runtime::approximate::negate"),
        ),
        (
            "add{left: Integer, right: Integer}",
            Function("::detour_runtime::add"),
        ),
        (
            "add{left: Approximate, right: Approximate}",
            Function("::detour_runtime::approximate::add"),
        ),
        (
            "subtract{left: Integer, right: Integer}",
            Function("::detour_runtime::subtract"),
        ),
        (
            "subtract{left: Approximate, right: Approximate}",
            Function("::detour_runtime::approximate::subtract"),
        ),
        (
            "multiply{left: Integer, right: Integer}",
            Function("::detour_runtime::multiply"),
        ),
        (
            "multiply{left: Approximate, right: Approximate}",
            Function("::detour_runtime::approximate::multiply"),
        ),
        (
            "divide{left: Integer, right: Integer}",
            Function("::detour_runtime::divide"),
        ),
        (
            "modulo{left: Integer, right: Integer}",
            Function("::detour_runtime::modulo"),
        ),
        (
            "quotient{left: Approximate, right: Approximate}",
            Function("::detour_runtime::approximate::divide"),
        ),
        (
            "sqrt{operand: Approximate}",
            Function("::detour_runtime::approximate::sqrt"),
        ),
        (
            "sin{operand: Approximate}",
            Function("::detour_runtime::approximate::sin"),
        ),
        (
            "cos{operand: Approximate}",
            Function("::detour_runtime::approximate::cos"),
        ),
        (
            "atan2{y: Approximate, x: Approximate}",
            Function("::detour_runtime::approximate::atan2"),
        ),
        (
            "concatenate{left: Text, right: Text}",
            Function("::detour_runtime::concatenate"),
        ),
        (
            "concatenate{left: Binary, right: Binary}",
            Function("::detour_runtime::binary::concatenate"),
        ),
        (
            "to_text{value: Boolean}",
            Function("::detour_runtime::to_text::boolean"),
        ),
        (
            "to_text{value: Integer}",
            Function("::detour_runtime::to_text::integer"),
        ),
        (
            "to_text{value: Approximate}",
            Function("::detour_runtime::to_text::approximate"),
        ),
        (
            "to_text{value: Binary}",
            Function("::detour_runtime::to_text::binary"),
        ),
        (
            "decode{value: Binary, encoding: Encoding}",
            Partial("::detour_runtime::encoding::decode"),
        ),
        (
            "encode{value: Text, encoding: Encoding}",
            Partial("::detour_runtime::encoding::encode"),
        ),
    ]
};

/// The runtime functions that apply a built-in operator to a whole list of operands at once,
/// by the heading of the function the operator calls, as in [`BUILTINS`]. They are the ones whose
/// result on a list isn't that function applied to the operands in turn: the exact sum and
/// product of Approximates, rounded once. Every other list is folded.
const LISTS: &[(&str, &str)] = &[
    (
        "add{left: Approximate, right: Approximate}",
        "::detour_runtime::approximate::sum",
    ),
    (
        "multiply{left: Approximate, right: Approximate}",
        "::detour_runtime::approximate::product",
    ),
];

/// How a call of an operator is written in Rust.
enum Written {
    /// As a built-in is.
    Builtin(Builtin),
    /// As a call of the program's own Rust function of this name.
    Program(String),
    /// As a call of the Rust function of this name that a prelude routine with a body is.
    Prelude(String),
    /// As a call, from the prelude's module, of the Rust function of this name in the program's,
    /// where every type's selectors are, whichever file declares the type.
    Typed(String),
}

/// A call of `function`, written as `written` says, with `passed` its arguments, already written
/// in Rust, in the order its heading declares its parameters.
fn call(
    function: &Operator,
    written: &Written,
    passed: &[String],
    result: Option<&str>,
) -> Result<String, InternalError> {
    Ok(match (written, passed) {
        (Written::Program(name), _) => format!("self::{name}({})", passed.join(", ")),
        (Written::Prelude(name), _) => format!("crate::prelude::{name}({})", passed.join(", ")),
        (Written::Typed(name), _) => format!("crate::program::{name}({})", passed.join(", ")),
        (Written::Builtin(Builtin::Function(path)), _) => {
            format!("{path}({})", passed.join(", "))
        }
        (Written::Builtin(Builtin::Partial(path)), _) => format!(
            "::detour_runtime::partial({path}({}), {:?})",
            passed.join(", "),
            function.name.text
        ),
        (Written::Builtin(Builtin::Generic(path)), _) => {
            let Some(result) = result else {
                return internal(format!("`{}` without a result type", heading(function)));
            };
            format!("{path}::<{}>({})", rust_type(result)?, passed.join(", "))
        }
        (Written::Builtin(Builtin::Infix(rust)), [left, right]) => {
            format!("({left} {rust} {right})")
        }
        (Written::Builtin(Builtin::Operand), [operand]) => operand.clone(),
        _ => return internal(format!("`{}` can't be written as it is", heading(function))),
    })
}

/// How a built-in operator is written in Rust.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Builtin {
    /// A call of this runtime function, with the arguments in the order of the parameters.
    Function(&'static str),
    /// A call of this runtime function, like a [`Builtin::Function`], which gives an `Option`:
    /// none where the function has no result for the arguments, so that a call of it is a
    /// runtime error there, and it has no tuple for them as a relation.
    Partial(&'static str),
    /// A call of this generic runtime function, like a [`Builtin::Function`], given the Rust
    /// type of the call's result, which the arguments decide, since the function's result type
    /// has type variables in it.
    Generic(&'static str),
    /// This Rust operator, between the two operands.
    Infix(&'static str),
    /// The operand itself.
    Operand,
}

/// The field of `::detour_runtime::Supplied` behind each attribute of the heading of the
/// prelude's `program` declaration, by the attribute's name. The checker makes sure that a
/// program asks for each in the mode the prelude declares, and of its type, or for a constant,
/// of one of its supertypes.
const SUPPLIED: &[(&str, &str)] = &[
    ("exit_code", "exit_code"),
    ("input", "input"),
    ("output", "output"),
    ("error", "error"),
    ("environment", "environment"),
];

/// The ephemeral types, whose values are all held as a `::detour_runtime::Ephemeral`, the number
/// of what the runtime has open: which kind of thing each is, and what can be done with it, is
/// the checker's concern.
/// The prelude's scalar types that aren't ephemeral, each held as a Rust type of its own.
const SCALARS: &[&str] = &["Boolean", "Integer", "Text", "Approximate", "Binary"];

const EPHEMERAL: &[&str] = &[
    "Ephemeral",
    "Stream",
    "ReadStream",
    "WriteStream",
    "ReadWriteStream",
];

/// The Rust name of the `program` declaration's function.
const PROGRAM: &str = "__program";

/// Rust's keywords and reserved words, which a Detour name can't be used as directly.
const RUST_KEYWORDS: &[&str] = &[
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate",
    "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref",
    "return", "self", "Self", "static", "struct", "super", "trait", "true", "try", "type",
    "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

/// The keywords that can't be written as raw identifiers.
const NOT_RAW: &[&str] = &["self", "Self", "super", "crate"];

/// A bug in the compiler: the checker's results lack something code generation needs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InternalError(pub String);

impl fmt::Display for InternalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "internal error in code generation: {}", self.0)
    }
}

impl std::error::Error for InternalError {}

fn internal<T>(message: impl Into<String>) -> Result<T, InternalError> {
    Err(InternalError(message.into()))
}

/// The Rust source of the `main.rs` for the checked program, whose source file is called
/// `source` (only for the comment at the top). `prelude` is the prelude's own check, the one
/// the program was checked against, which has what is needed to generate its routines with
/// bodies.
pub fn generate(
    checked: &Checked,
    prelude: &Checked,
    source: &str,
) -> Result<String, InternalError> {
    if !checked.diagnostics.is_empty() {
        return internal("asked to generate code for a program with problems");
    }
    if !prelude.diagnostics.is_empty() {
        return internal("the prelude has problems");
    }
    if checked.prelude != prelude.prelude {
        return internal("the program was checked against another prelude");
    }

    let selectors = selectors(&[&checked.prelude, &checked.program]);
    let generator = Generator::new(checked, prelude, &selectors);
    let mut out = String::new();
    out.push_str(&format!(
        "// Generated by the Detour compiler from {source}. Don't edit it: change the Detour\n\
         // source instead.\n\n"
    ));

    // Detour names follow Detour's conventions, and what is unused or never read is the Detour
    // checker's business, so Rust's warnings about them would only be noise.
    out.push_str(
        "#![allow(dead_code, non_camel_case_types, non_snake_case, uncommon_codepoints)]\n\
         #![allow(unreachable_code, unused_assignments, unused_labels, unused_mut, unused_parens)]\n\
         #![allow(unused_variables)]\n\n",
    );

    let program = checked.program.items.iter().find_map(|item| match item {
        Item::Program(program) => Some(program),
        _ => None,
    });
    let Some(program) = program else {
        return internal("the program has no `program` declaration");
    };
    // A parameter written without a type has the one the prelude's `program` gives it.
    let program_parameters = program
        .parameters
        .iter()
        .map(|parameter| match parameter.resolved(&checked.prelude) {
            Some(parameter) => Ok(parameter),
            None => internal(format!("`{}` has no type", parameter.name.text)),
        })
        .collect::<Result<Vec<Parameter>, InternalError>>()?;
    out.push_str(&format!(
        "fn main() -> ::std::process::ExitCode {{\n    ::detour_runtime::run({})\n}}\n\n",
        start(checked, &program_parameters, !generator.globals.is_empty())?
    ));

    out.push_str("/// The program's routines.\nmod program {\n");
    let mut first = true;
    if !generator.globals.is_empty() {
        generator.database(&mut out)?;
        first = false;
    }
    for (constant, ty) in &generator.constants {
        if !first {
            out.push('\n');
        }
        first = false;
        out.push_str(&generator.constant_static(constant, ty)?);
    }
    for item in &checked.program.items {
        if let Item::Type(ty) = item {
            let mut items = String::new();
            generator.type_items(&ty.name.text, &selectors, &mut items)?;
            if !items.is_empty() {
                if !first {
                    out.push('\n');
                }
                first = false;
                out.push_str(items.trim_start_matches('\n'));
            }
        }
    }
    for item in &checked.program.items {
        let (name, parameters, result, body) = match item {
            Item::Operator(operator) => match generator.procedures.get(&operator.name.span.start) {
                Some((_, name)) => (
                    name.as_str(),
                    &operator.parameters,
                    operator.result.as_ref(),
                    &operator.body,
                ),
                None => return internal(format!("`{}` has no Rust name", operator.name.text)),
            },
            Item::Program(program) => (PROGRAM, &program_parameters, None, &program.body),
            Item::Type(_)
            | Item::Alias(_)
            | Item::Global(_)
            | Item::Constant(_)
            | Item::Implementation(_) => continue,
        };
        let Some(body) = body else {
            return internal(format!("`{name}` has no body"));
        };
        if !first {
            out.push('\n');
        }
        first = false;
        generator.routine(name, parameters, result, body, &mut out)?;
    }

    // The prelude's routines, constants, and types the program uses, and those they use in
    // turn, and `__call`, which can call any procedure made a value, of either file. Generating
    // any of them can call for more of the others, until nothing more is called for. A prelude
    // type's functions are the program module's, with the program's types'.
    let mut routines: BTreeMap<usize, String> = BTreeMap::new();
    let mut constants: BTreeMap<&str, String> = BTreeMap::new();
    let mut types: BTreeMap<&str, String> = BTreeMap::new();
    let dispatch = loop {
        let used: Vec<&str> = generator.used_types.borrow().iter().copied().collect();
        for name in used {
            if types.contains_key(name) {
                continue;
            }
            let mut items = String::new();
            generator.type_items(name, &selectors, &mut items)?;
            types.insert(name, items);
        }

        let read: Vec<&str> = generator.used_constants.borrow().iter().copied().collect();
        for name in read {
            if constants.contains_key(name) {
                continue;
            }
            let Some((constant, ty)) = generator.prelude_constants.get(name) else {
                return internal(format!("no prelude constant `{name}`"));
            };
            generator.file.set(Source::Prelude);
            let rust = generator.constant_static(constant, ty)?;
            generator.file.set(Source::Program);
            constants.insert(name, rust);
        }

        let used: Vec<usize> = generator.used.borrow().iter().copied().collect();
        let mut more = false;
        for position in used {
            if routines.contains_key(&position) {
                continue;
            }
            more = true;
            let Some((operator, name)) = generator.routines.get(&position) else {
                return internal(format!("no prelude routine at {position}"));
            };
            let Some(body) = &operator.body else {
                return internal(format!("`{name}` has no body"));
            };
            let mut routine = String::new();
            generator.file.set(Source::Prelude);
            generator.routine(
                name,
                &operator.parameters,
                operator.result.as_ref(),
                body,
                &mut routine,
            )?;
            generator.file.set(Source::Program);
            routines.insert(position, routine);
        }
        if more {
            continue;
        }

        let mut dispatch = String::new();
        if !generator.values.borrow().is_empty() || generator.calls_values.get() {
            generator.dispatch(&mut dispatch)?;
        }
        if generator.used.borrow().len() == routines.len()
            && generator.used_constants.borrow().len() == constants.len()
            && generator.used_types.borrow().len() == types.len()
        {
            break dispatch;
        }
    };
    for items in types.into_values() {
        out.push_str(&items);
    }
    if !dispatch.is_empty() {
        out.push('\n');
        out.push_str(&dispatch);
    }
    out.push_str("}\n");

    if !routines.is_empty() || !constants.is_empty() {
        let items: Vec<String> = constants
            .into_values()
            .chain(routines.into_values())
            .collect();
        out.push_str(&format!(
            "\n/// The prelude's constants and routines with bodies that the program uses.\n\
             mod prelude {{\n{}}}\n",
            items.join("\n")
        ));
    }

    Ok(out)
}

/// The closure that `main` hands the runtime: it passes the `program` function what its heading
/// asks for, its `parameters`, from the fields of what the runtime supplies, in the way the
/// heading says. A program with a database, as it has where it has global variables, makes it
/// first.
fn start(
    checked: &Checked,
    parameters: &[Parameter],
    database: bool,
) -> Result<String, InternalError> {
    let mut inputs = Vec::new();
    let mut targets = Vec::new();
    for parameter in parameters {
        let field = format!("supplied.{}", supplied(&parameter.name.text)?);
        match parameter.mode {
            Mode::Const if is_copy(&checked.type_text(&parameter.ty)) => inputs.push(field),
            Mode::Const => inputs.push(format!("&{field}")),
            Mode::Var => inputs.push(format!("&mut {field}")),
            Mode::Out => targets.push(field),
        }
    }

    let invocation = format!("program::{PROGRAM}({})", inputs.join(", "));
    let supplied = if parameters.is_empty() {
        "_"
    } else {
        "supplied"
    };
    let body = assigning(&targets, invocation);
    Ok(if database {
        format!("|{supplied}| {{ ::std::sync::LazyLock::force(&program::__DATABASE); {body}; }}")
    } else {
        format!("|{supplied}| {body}")
    })
}

/// `invocation`, with what it returns assigned to `targets`, the places its `out` arguments
/// go to.
fn assigning(targets: &[String], invocation: String) -> String {
    match targets {
        [] => invocation,
        [target] => format!("{target} = {invocation}"),
        _ => format!("({}) = {invocation}", targets.join(", ")),
    }
}

struct Generator<'c> {
    /// The program's check.
    program: &'c Checked,
    /// The prelude's own check, for its routines with bodies.
    prelude: &'c Checked,
    /// The file whose routines are being generated, and so the check that says what is in them.
    file: Cell<Source>,
    /// The prelude's operators without bodies, the built-ins, by where their names are.
    builtins: HashMap<usize, &'c Operator>,
    /// The prelude's operators with bodies, by where their names are, with their Rust names.
    routines: HashMap<usize, (&'c Operator, String)>,
    /// Where the names of the prelude's routines with bodies that are called so far are.
    used: RefCell<BTreeSet<usize>>,
    /// The program's operators, by where their names are, with their Rust names.
    procedures: HashMap<usize, (&'c Operator, String)>,
    /// The selectors of the prelude's and the program's types, by the file that declares the
    /// type, where their possible representations are, and the names of the types they select:
    /// a subtype's by its supertypes' representations are where those are, and a call names the
    /// type it selects.
    selectors: HashMap<(Source, usize, &'c str), &'c Selector>,
    /// The names of the prelude's types that the program uses so far, whose selectors and other
    /// functions are generated where the program's are.
    used_types: RefCell<BTreeSet<&'c str>>,
    /// The names of the types the prelude declares.
    prelude_types: BTreeSet<&'c str>,
    /// The canonical components of each type with a definition, of either file, by the type's
    /// name, in the order of their names, which is the order the values whose most specific type
    /// it is hold them in.
    canonical: HashMap<&'c str, Vec<String>>,
    /// The type of each component of each type with a definition, its own and its supertypes',
    /// by the names of both.
    component_types: HashMap<(&'c str, &'c str), &'c TypeExpression>,
    /// The implementations of the program's types, by the types' names.
    implementations: HashMap<&'c str, &'c Implementation>,
    /// The types each type is declared an immediate subtype of, by their names.
    supertypes: HashMap<&'c str, Vec<&'c str>>,
    /// The constraint of its own of each type with one, by the type's name.
    specializations: HashMap<&'c str, &'c Expression>,
    /// The immediate subtypes of each type whose values are some of its: those with constraints
    /// of their own, and the program's types with several supertypes and no definition, which
    /// have the values those have in common, by the names of both, in the order of the subtypes'
    /// names.
    lower: HashMap<&'c str, Vec<&'c str>>,
    /// How many temporaries the current routine has so far.
    temporaries: Cell<usize>,
    /// The temporaries the current statement needs declared before it.
    pending: RefCell<Vec<String>>,
    /// How many loops the current routine has so far.
    labels: Cell<usize>,
    /// The loops around the statement being generated, innermost last: each one's number,
    /// whether it tests its condition after its body, and its name, if it has one.
    loops: RefCell<Vec<(usize, bool, Option<String>)>>,
    /// The numbers of the transactions around the statement being generated, innermost last.
    transactions: RefCell<Vec<usize>>,
    /// The program's global variables, in the order they are declared, with their types.
    globals: Vec<(&'c Local, String)>,
    /// The program's global constants, in the order they are declared, with their types.
    constants: Vec<(&'c Constant, String)>,
    /// The prelude's constants, by name, with their types.
    prelude_constants: BTreeMap<&'c str, (&'c Constant, String)>,
    /// The names of the prelude's constants that are read so far.
    used_constants: RefCell<BTreeSet<&'c str>>,
    /// The procedures made procedure values, numbered by their places here.
    values: RefCell<Vec<Declaration>>,
    /// Whether the program calls procedure values, and so needs `__call`.
    calls_values: Cell<bool>,
}

impl<'c> Generator<'c> {
    fn new(checked: &'c Checked, prelude: &'c Checked, selectors: &'c [Selector]) -> Self {
        let operators = |file: &'c detour_syntax::ast::File| {
            file.items.iter().filter_map(|item| match item {
                Item::Operator(operator) => Some(operator),
                Item::Type(_)
                | Item::Alias(_)
                | Item::Program(_)
                | Item::Global(_)
                | Item::Constant(_)
                | Item::Implementation(_) => None,
            })
        };

        let builtins = operators(&checked.prelude)
            .filter(|operator| operator.body.is_none())
            .map(|operator| (operator.name.span.start, operator))
            .collect();
        let routines = rust_names(operators(&checked.prelude).filter(|o| o.body.is_some()));
        let procedures = rust_names(operators(&checked.program));
        let selectors = selectors
            .iter()
            .map(|selector| {
                let key = (
                    selector.source,
                    selector.operator.span.start,
                    selector.operator.name.text.as_str(),
                );
                (key, selector)
            })
            .collect();
        let prelude_types = checked
            .prelude
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Type(ty) => Some(ty.name.text.as_str()),
                _ => None,
            })
            .collect();
        let items = || {
            [&checked.prelude, &checked.program]
                .into_iter()
                .flat_map(|file| &file.items)
        };
        let implementations: HashMap<&str, &Implementation> = items()
            .filter_map(|item| match item {
                Item::Implementation(implementation) => {
                    Some((implementation.ty.text.as_str(), implementation))
                }
                _ => None,
            })
            .collect();
        let files = [&checked.prelude, &checked.program];
        let types = || {
            items().filter_map(|item| match item {
                Item::Type(ty) => Some(ty),
                _ => None,
            })
        };
        let canonical = types()
            .filter(|ty| !representations(&files, &ty.name.text).is_empty())
            .map(|ty| (ty.name.text.as_str(), checked.canonical(&ty.name.text)))
            .collect();
        let mut component_types = HashMap::new();
        for ty in types() {
            for (_, representation) in representations(&files, &ty.name.text) {
                for component in &representation.components {
                    component_types
                        .entry((ty.name.text.as_str(), component.name.text.as_str()))
                        .or_insert(&component.ty);
                }
            }
        }
        let supertypes = types()
            .map(|ty| {
                let names = ty.supertypes.iter().map(|s| s.text.as_str()).collect();
                (ty.name.text.as_str(), names)
            })
            .collect();
        let specializations: HashMap<&str, &Expression> = types()
            .filter_map(|ty| {
                Some((
                    ty.name.text.as_str(),
                    ty.definition.as_ref()?.constraint.as_ref()?,
                ))
            })
            .collect();
        let intersection = |ty: &TypeDeclaration| {
            ty.definition.is_none()
                && ty.supertypes.len() > 1
                && !representations(&files, &ty.name.text).is_empty()
        };
        let mut lower: HashMap<&str, Vec<&str>> = HashMap::new();
        for ty in types()
            .filter(|ty| specializations.contains_key(ty.name.text.as_str()) || intersection(ty))
        {
            for supertype in &ty.supertypes {
                lower
                    .entry(supertype.text.as_str())
                    .or_default()
                    .push(ty.name.text.as_str());
            }
        }
        for subtypes in lower.values_mut() {
            subtypes.sort();
        }

        // The checker has worked out every global variable's type, declared or not, so one it
        // doesn't know of can't be.
        let globals = checked
            .program
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Global(global) => Some(global),
                _ => None,
            })
            .map(|global| {
                let ty = checked
                    .local_type(global.name.span.start)
                    .unwrap_or_default();
                (global, ty)
            })
            .collect();

        // So has it every constant's, the prelude's in the prelude's own check.
        let constants_of = |file: &'c detour_syntax::ast::File, check: &'c Checked| {
            file.items
                .iter()
                .filter_map(|item| match item {
                    Item::Constant(constant) => Some(constant),
                    _ => None,
                })
                .map(move |constant| {
                    let ty = check
                        .local_type(constant.name.span.start)
                        .unwrap_or_default();
                    (constant, ty)
                })
        };
        let constants = constants_of(&checked.program, checked).collect();
        let prelude_constants = constants_of(&checked.prelude, prelude)
            .map(|(constant, ty)| (constant.name.text.as_str(), (constant, ty)))
            .collect();

        Generator {
            program: checked,
            prelude,
            file: Cell::new(Source::Program),
            builtins,
            routines,
            used: RefCell::new(BTreeSet::new()),
            procedures,
            selectors,
            used_types: RefCell::new(BTreeSet::new()),
            prelude_types,
            canonical,
            component_types,
            implementations,
            supertypes,
            specializations,
            lower,
            temporaries: Cell::new(0),
            pending: RefCell::new(Vec::new()),
            labels: Cell::new(0),
            loops: RefCell::new(Vec::new()),
            transactions: RefCell::new(Vec::new()),
            globals,
            constants,
            prelude_constants,
            used_constants: RefCell::new(BTreeSet::new()),
            values: RefCell::new(Vec::new()),
            calls_values: Cell::new(false),
        }
    }

    /// The check that says what is in the routines being generated.
    fn checked(&self) -> &'c Checked {
        match self.file.get() {
            Source::Program => self.program,
            Source::Prelude => self.prelude,
        }
    }

    /// The number of the procedure declared at `declaration`, as a procedure value.
    fn value_number(&self, declaration: Declaration) -> usize {
        let mut values = self.values.borrow_mut();
        match values.iter().position(|known| *known == declaration) {
            Some(number) => number,
            None => {
                values.push(declaration);
                values.len() - 1
            }
        }
    }

    /// The function that calls a procedure value, as a Rust item of the `program` module: it
    /// calls the procedure the value has, with each of its parameters given the argument the
    /// value has bound to it, or else the one given with the call, read back from a value.
    fn dispatch(&self, out: &mut String) -> Result<(), InternalError> {
        out.push_str(
            "    /// Calls the procedure that `procedure` has, with the arguments it has bound and \
             those `given`.\n\
             \x20   pub(super) fn __call(procedure: &::detour_runtime::Procedure, \
             given: ::std::vec::Vec<(&str, ::detour_runtime::Value)>) {\n\
             \x20       let argument = |name: &str| -> ::detour_runtime::Value {\n\
             \x20           match procedure.bound(name) {\n\
             \x20               Some(value) => value.clone(),\n\
             \x20               None => given.iter().find(|(given, _)| *given == name)\
             .map(|(_, value)| value.clone()).expect(\"an argument the checker made sure of\"),\n\
             \x20           }\n\
             \x20       };\n\
             \x20       match procedure.procedure() {\n",
        );
        let values = self.values.borrow().clone();
        for (number, declaration) in values.iter().enumerate() {
            let (function, written) = self.callee(declaration, None)?;
            let mut passed = Vec::new();
            for parameter in &function.parameters {
                let ty = self.checked().type_text(&parameter.ty);
                let read = format!(
                    "<{} as ::detour_runtime::FromValue>::from_value(&argument({:?}))",
                    rust_type(&ty)?,
                    parameter.name.text
                );
                passed.push(if is_copy(&ty) {
                    read
                } else {
                    format!("&{read}")
                });
            }
            out.push_str(&format!(
                "            {number} => {},\n",
                call(function, &written, &passed, None)?
            ));
        }
        out.push_str(
            "            _ => unreachable!(\"a procedure value of no procedure\"),\n\
             \x20       }\n\
             \x20   }\n",
        );
        Ok(())
    }

    /// The procedure value that a call expression makes of the procedure declared at
    /// `declaration`, binding `arguments` (each with where it is written, the parameter it goes
    /// to, and its value), as a Rust expression.
    fn bound(
        &self,
        scope: &Scope,
        declaration: Declaration,
        arguments: &[(usize, String, &Expression)],
    ) -> Result<String, InternalError> {
        let (function, _) = self.callee(&declaration, None)?;
        let mut bound = Vec::new();
        for (_, parameter, value) in arguments {
            let Some(declared) = function
                .parameters
                .iter()
                .find(|declared| declared.name.text == *parameter)
            else {
                return internal(format!("no parameter `{parameter}`"));
            };
            bound.push(format!(
                "({parameter:?}, ::detour_runtime::Value::from({}))",
                self.value(scope, value, &self.checked().type_text(&declared.ty))?
            ));
        }
        Ok(format!(
            "::detour_runtime::Procedure::new({}, ::std::vec![{}])",
            self.value_number(declaration),
            bound.join(", ")
        ))
    }

    /// A call of the procedure value that the variable `name`, in `scope` with the procedure type
    /// `ty`, holds, as a Rust statement: each argument is given as a value, by its parameter.
    fn value_call(&self, scope: &Scope, call: &Call, ty: &str) -> Result<String, InternalError> {
        self.calls_values.set(true);
        let Some(TypeExpression::Procedure { heading, .. }) = parse_type(ty) else {
            return internal(format!("`{}` holds no procedure value", call.name.text));
        };
        let held = self.argument(scope, &Expression::Name(call.name.clone()), ty)?;
        let mut given = Vec::new();
        for argument in &call.arguments {
            let Some(parameter) = self.checked().parameter(argument.span.start) else {
                return internal("an argument with no parameter");
            };
            let Some(declared) = heading
                .iter()
                .find(|declared| declared.name.text == parameter)
            else {
                return internal(format!("no parameter `{parameter}`"));
            };
            given.push(format!(
                "({parameter:?}, ::detour_runtime::Value::from({}))",
                self.value(scope, &argument.value, &declared.ty.text())?
            ));
        }
        let dispatcher = match self.file.get() {
            Source::Program => "self::__call",
            Source::Prelude => "crate::program::__call",
        };
        Ok(format!(
            "{dispatcher}({held}, ::std::vec![{}]);",
            given.join(", ")
        ))
    }

    /// The program's database, as Rust items of the `program` module: the struct of its global
    /// variables, the static that holds the one there is, made with each variable's value, and
    /// the functions that read it and change it. A global declared without a value holds a
    /// relation, which starts empty.
    fn database(&self, out: &mut String) -> Result<(), InternalError> {
        out.push_str(
            "    /// The program's database: its global variables, which only transactions reach.\n\
             \x20   pub(super) struct __Database {\n",
        );
        for (global, ty) in &self.globals {
            out.push_str(&format!(
                "        {}: {},\n",
                identifier(&global.name.text),
                rust_type(ty)?
            ));
        }
        out.push_str("    }\n\n");

        out.push_str(
            "    /// The database as the program starts, with each global variable's value.\n\
             \x20   fn __database() -> __Database {\n",
        );
        self.temporaries.set(0);
        let mut fields = Vec::new();
        for (global, ty) in &self.globals {
            let field = identifier(&global.name.text);
            let value = match &global.value {
                Some(value) => keyed(
                    self.value(&self.constants_scope(), value, ty)?,
                    &global.name.text,
                    ty,
                    &global.keys,
                ),
                None if ty == "Boolean" => "false".to_owned(),
                None => empty_relation(ty)?,
            };
            for temporary in self.pending.borrow_mut().drain(..) {
                out.push_str(&format!("        let mut {temporary};\n"));
            }
            out.push_str(&format!(
                "        let __{field}: {} = {value};\n",
                rust_type(ty)?
            ));
            fields.push(format!("{field}: __{field}"));
        }
        out.push_str(&format!(
            "        __Database {{ {} }}\n    }}\n\n",
            fields.join(", ")
        ));

        out.push_str(
            "    pub(super) static __DATABASE: ::std::sync::LazyLock<::std::sync::Mutex<__Database>> =\n\
             \x20       ::std::sync::LazyLock::new(|| ::std::sync::Mutex::new(__database()));\n\n\
             \x20   /// What `read` finds in the database, which is locked only while it looks.\n\
             \x20   fn __read<T>(read: impl FnOnce(&__Database) -> T) -> T {\n\
             \x20       read(&__DATABASE.lock().unwrap_or_else(::std::sync::PoisonError::into_inner))\n\
             \x20   }\n\n\
             \x20   /// Changes the database with `write`, locked only while it does.\n\
             \x20   fn __write(write: impl FnOnce(&mut __Database)) {\n\
             \x20       write(&mut __DATABASE.lock().unwrap_or_else(::std::sync::PoisonError::into_inner))\n\
             \x20   }\n",
        );
        Ok(())
    }

    fn routine(
        &self,
        name: &str,
        heading: &[Parameter],
        result: Option<&TypeExpression>,
        body: &Block,
        out: &mut String,
    ) -> Result<(), InternalError> {
        // The heading: `const` and `var` parameters are passed in, `out` parameters returned.
        let mut parameters = Vec::new();
        let mut outs = Vec::new();
        for parameter in heading {
            let variable = identifier(&parameter.name.text);
            let text = self.checked().type_text(&parameter.ty);
            let ty = rust_type(&text)?;
            match parameter.mode {
                Mode::Const if is_copy(&text) => parameters.push(format!("{variable}: {ty}")),
                Mode::Const => parameters.push(format!("{variable}: &{ty}")),
                Mode::Var => parameters.push(format!("{variable}: &mut {ty}")),
                Mode::Out => outs.push((variable, ty)),
            }
        }
        let returns = match (result, &outs[..]) {
            (Some(ty), _) => format!(" -> {}", rust_type(&self.checked().type_text(ty))?),
            (None, []) => String::new(),
            (None, [(_, ty)]) => format!(" -> {ty}"),
            (None, _) => {
                let types: Vec<&str> = outs.iter().map(|(_, ty)| ty.as_str()).collect();
                format!(" -> ({})", types.join(", "))
            }
        };
        out.push_str(&format!(
            "    pub(super) fn {name}({}){returns} {{\n",
            parameters.join(", ")
        ));

        // The body: `out` parameters start without a value, the statements run in order, each
        // local variable coming into scope after its declaration, and at the end, a function
        // returns its result, and a procedure its `out` parameters.
        for (variable, ty) in &outs {
            out.push_str(&format!("        let mut {variable}: {ty};\n"));
        }
        // The program's global variables and the constants are in scope throughout its
        // routines, but where a parameter or a local of the same name hides one. The prelude's
        // routines see only the prelude's constants.
        let globals = match self.file.get() {
            Source::Program => &self.globals[..],
            Source::Prelude => &[],
        };
        let mut scope = self.constants_scope();
        scope.extend(globals.iter().map(|(global, ty)| {
            (
                global.name.text.as_str(),
                (Held::Global, ty.clone(), &global.keys[..]),
            )
        }));
        for parameter in heading {
            let held = match parameter.mode {
                Mode::Const => Held::Shared,
                Mode::Var => Held::Borrowed,
                Mode::Out => Held::Owned,
            };
            scope.insert(
                parameter.name.text.as_str(),
                (
                    held,
                    self.checked().type_text(&parameter.ty),
                    &parameter.keys,
                ),
            );
        }

        // A `const` or `var` parameter is given its value by the call, which must meet its keys,
        // checked before anything else is done. A `var` or `out` parameter's values the routine
        // gives it are checked as it gives them, as a variable's are, through `scope`.
        for parameter in heading
            .iter()
            .filter(|parameter| parameter.mode != Mode::Out)
        {
            let text = self.checked().type_text(&parameter.ty);
            if let Some(keys) = keys_to_check(&text, &parameter.keys) {
                out.push_str(&format!(
                    "        ::detour_runtime::check_keys({}, {:?}, {keys});\n",
                    identifier(&parameter.name.text),
                    parameter.name.text
                ));
            }
        }
        self.temporaries.set(0);
        self.labels.set(0);
        self.statements(&mut scope, &body.statements, 2, out)?;
        if let (Some(ty), Some(value)) = (result, &body.value) {
            let rust = self.value(&scope, value, &self.checked().type_text(ty))?;
            for temporary in self.pending.borrow_mut().drain(..) {
                out.push_str(&format!("        let mut {temporary};\n"));
            }
            out.push_str(&format!("        {rust}\n"));
        }
        match &outs[..] {
            [] => {}
            [(variable, _)] => out.push_str(&format!("        {variable}\n")),
            _ => {
                let variables: Vec<&str> = outs.iter().map(|(v, _)| v.as_str()).collect();
                out.push_str(&format!("        ({})\n", variables.join(", ")));
            }
        }
        out.push_str("    }\n");

        Ok(())
    }

    /// The statements of a block, where `scope` is in scope, as Rust statements indented
    /// `depth` levels. A local variable or constant comes into scope after its declaration.
    fn statements<'a>(
        &self,
        scope: &mut Scope<'a>,
        statements: &'a [Statement],
        depth: usize,
        out: &mut String,
    ) -> Result<(), InternalError> {
        let indent = "    ".repeat(depth);
        for statement in statements {
            let rust = match statement {
                Statement::Call(call) => self.call(scope, call)?,
                Statement::Assignment(assignment) => self.assignment(scope, assignment)?,
                Statement::Local(local) => {
                    let (rust, ty) = self.local(scope, local)?;
                    scope.insert(&local.name.text, (Held::Owned, ty, &local.keys));
                    rust
                }
                Statement::Constant(constant) => {
                    let (rust, ty) = self.constant(scope, constant)?;
                    scope.insert(&constant.name.text, (Held::Owned, ty, &constant.keys));
                    rust
                }
                Statement::If(statement) => self.if_statement(scope, statement, depth)?,
                Statement::Loop(looped) => self.looped(scope, looped, depth)?,
                Statement::Break(jump) => match self.target(jump) {
                    Some((number, _)) => format!("break '__loop{number};"),
                    None => return internal("`break` outside the loop it means"),
                },
                Statement::Continue(jump) => match self.target(jump) {
                    Some((number, false)) => format!("continue '__loop{number};"),
                    Some((number, true)) => format!("break '__body{number};"),
                    None => return internal("`continue` outside the loop it means"),
                },
                Statement::Transaction(transaction) => {
                    self.transaction(scope, transaction, depth)?
                }
                Statement::Commit(_) => match self.transactions.borrow().last() {
                    Some(number) => format!("break '__transaction{number};"),
                    None => return internal("`commit` outside a transaction"),
                },
            };
            for temporary in self.pending.borrow_mut().drain(..) {
                out.push_str(&format!("{indent}let mut {temporary};\n"));
            }
            out.push_str(&format!("{indent}{rust}\n"));
        }

        Ok(())
    }

    /// An `if` statement, where `scope` is in scope, as a Rust `if` statement whose first line
    /// is indented by the caller and the rest `depth` levels. Each branch has a scope of its
    /// own, so that what it declares ends with it. The conditions' temporaries are declared
    /// before the whole statement, since each is needed only up to the branch it chooses.
    fn if_statement<'a>(
        &self,
        scope: &Scope<'a>,
        statement: &'a IfStatement,
        depth: usize,
    ) -> Result<String, InternalError> {
        let indent = "    ".repeat(depth);
        let mut conditions = Vec::new();
        for (condition, _) in &statement.branches {
            conditions.push(self.argument(scope, condition, "Boolean")?);
        }

        let mut rust = String::new();
        for (number, ((_, block), condition)) in
            statement.branches.iter().zip(&conditions).enumerate()
        {
            if number > 0 {
                rust.push_str(" else ");
            }
            rust.push_str(&format!("if {condition} {{\n"));
            self.statements(&mut scope.clone(), &block.statements, depth + 1, &mut rust)?;
            rust.push_str(&format!("{indent}}}"));
        }
        if let Some(otherwise) = &statement.otherwise {
            rust.push_str(" else {\n");
            self.statements(
                &mut scope.clone(),
                &otherwise.statements,
                depth + 1,
                &mut rust,
            )?;
            rust.push_str(&format!("{indent}}}"));
        }

        Ok(rust)
    }

    /// A transaction, where `scope` is in scope, as a labelled Rust block whose first line is
    /// indented by the caller and the rest `depth` levels. Its body has a scope of its own.
    fn transaction<'a>(
        &self,
        scope: &Scope<'a>,
        transaction: &'a Transaction,
        depth: usize,
    ) -> Result<String, InternalError> {
        let number = self.labels.get();
        self.labels.set(number + 1);
        let indent = "    ".repeat(depth);

        self.transactions.borrow_mut().push(number);
        let mut body = String::new();
        let generated = self.statements(
            &mut scope.clone(),
            &transaction.body.statements,
            depth + 1,
            &mut body,
        );
        self.transactions.borrow_mut().pop();
        generated?;

        Ok(format!("'__transaction{number}: {{\n{body}{indent}}}"))
    }

    /// The loop that a `break` or `continue` means, the one it names or the innermost: its
    /// number, and whether it tests its condition after its body, so that `continue` must
    /// leave the body to reach the test.
    fn target(&self, jump: &Jump) -> Option<(usize, bool)> {
        let loops = self.loops.borrow();
        let found = match &jump.label {
            Some(label) => loops
                .iter()
                .rev()
                .find(|(_, _, name)| name.as_deref() == Some(label.text.as_str())),
            None => loops.last(),
        };

        found.map(|(number, tests_last, _)| (*number, *tests_last))
    }

    /// A loop, where `scope` is in scope, as a labelled Rust loop whose first line is indented by
    /// the caller and the rest `depth` levels: a `while`, a `loop` whose body is a block that
    /// `continue` can leave before the test, or for a loop with no condition, a plain `loop`.
    /// Its body has a scope of its own.
    fn looped<'a>(
        &self,
        scope: &Scope<'a>,
        looped: &'a Loop,
        depth: usize,
    ) -> Result<String, InternalError> {
        let number = self.labels.get();
        self.labels.set(number + 1);
        let condition = match &looped.test {
            Test::First(condition) | Test::Last(condition) => {
                Some(self.argument(scope, condition, "Boolean")?)
            }
            Test::Never => None,
        };
        let tests_last = matches!(looped.test, Test::Last(_));
        let (indent, inner) = ("    ".repeat(depth), "    ".repeat(depth + 1));

        self.loops.borrow_mut().push((
            number,
            tests_last,
            looped.label.as_ref().map(|label| label.text.clone()),
        ));
        let mut body = String::new();
        let body_depth = if tests_last { depth + 2 } else { depth + 1 };
        let generated = self.statements(
            &mut scope.clone(),
            &looped.body.statements,
            body_depth,
            &mut body,
        );
        self.loops.borrow_mut().pop();
        generated?;

        Ok(match (&looped.test, condition) {
            (Test::First(_), Some(condition)) => {
                format!("'__loop{number}: while {condition} {{\n{body}{indent}}}")
            }
            (Test::Last(_), Some(condition)) => format!(
                "'__loop{number}: loop {{\n\
                 {inner}'__body{number}: {{\n{body}{inner}}}\n\
                 {inner}if !({condition}) {{\n{inner}    break '__loop{number};\n{inner}}}\n\
                 {indent}}}"
            ),
            _ => format!("'__loop{number}: loop {{\n{body}{indent}}}"),
        })
    }

    /// A call statement, made where `scope` is in scope, as a Rust statement. One whose name is
    /// a variable holding a procedure value calls the value.
    fn call(&self, scope: &Scope, call: &Call) -> Result<String, InternalError> {
        if let Some((_, ty, _)) = scope.get(call.name.text.as_str())
            && ty.starts_with("Procedure {")
        {
            return self.value_call(scope, call, ty);
        }
        let Some(declaration) = self.checked().resolution(call.name.span.start) else {
            return internal(format!("`{}` didn't resolve", call.name.text));
        };
        let (callee, path) = match self.callee(&declaration, Some(&call.name.text))? {
            (callee, Written::Builtin(Builtin::Function(path))) => (callee, path.to_owned()),
            (callee, Written::Program(name)) => (callee, format!("self::{name}")),
            (callee, Written::Prelude(name)) => (callee, format!("crate::prelude::{name}")),
            (callee, Written::Typed(name)) => (callee, format!("crate::program::{name}")),
            (callee, Written::Builtin(_)) => {
                return internal(format!("`{}` isn't a runtime function", heading(callee)));
            }
        };

        // Arguments are matched to parameters by the checker, and passed in the order the
        // callee's heading declares its parameters. Each is known by its position among the
        // arguments as written.
        let mut arguments: HashMap<String, (usize, &Argument)> = HashMap::new();
        for (written, argument) in call.arguments.iter().enumerate() {
            let Some(parameter) = self.checked().parameter(argument.span.start) else {
                return internal("an argument with no parameter");
            };
            arguments.insert(parameter, (written, argument));
        }

        // A `const` argument is the value it has when the call is made. One that would be lent
        // from a variable the same call passes as `var` is copied instead, since the variable
        // can't be lent and changed at once, and the copy keeps that value whatever the callee
        // does to the variable. The checker ensures the modes match the parameters'.
        let changed: Vec<&str> = call
            .arguments
            .iter()
            .filter(|argument| argument.mode == Mode::Var)
            .filter_map(|argument| match &argument.value {
                Expression::Name(name) => Some(name.text.as_str()),
                _ => None,
            })
            .collect();

        // Only `const` arguments are evaluated, since a `var` or `out` argument is a variable,
        // and they are evaluated in the order they are written, which shows when more than one
        // of them fails. Rust evaluates a call's arguments in the order they are passed, so
        // where that order is different, the `const` arguments are evaluated first, in a block,
        // into locals of their own.
        let mut inputs = Vec::new();
        let mut targets = Vec::new();
        let mut evaluated: Vec<(usize, String)> = Vec::new();
        for parameter in &callee.parameters {
            let Some(&(written, argument)) = arguments.get(&parameter.name.text) else {
                return internal(format!("no argument for `{}`", parameter.name.text));
            };
            let value = &argument.value;
            let ty = &self.checked().type_text(&parameter.ty);
            let input = match parameter.mode {
                Mode::Const if !is_copy(ty) && lends(value, &changed) => {
                    format!("&{}", self.value(scope, value, ty)?)
                }
                Mode::Const => self.argument(scope, value, ty)?,
                Mode::Var => format!("&mut {}", self.place(scope, value)?),
                Mode::Out => {
                    targets.push(self.place(scope, value)?);
                    continue;
                }
            };
            if parameter.mode == Mode::Const {
                evaluated.push((written, input.clone()));
                inputs.push((Some(written), input));
            } else {
                inputs.push((None, input));
            }
        }

        let in_order = evaluated.is_sorted_by_key(|(written, _)| *written);
        let local = |written: usize| format!("__argument{written}");
        let passed: Vec<String> = inputs
            .into_iter()
            .map(|(written, input)| match written {
                Some(written) if !in_order => local(written),
                _ => input,
            })
            .collect();
        let invocation = format!("{path}({})", passed.join(", "));
        let mut statement = format!("{};", assigning(&targets, invocation));

        // A variable with keys passed as `var` or `out` is given its value by the callee, whose
        // parameter has none, so its keys are checked once the call is over.
        for argument in &call.arguments {
            if argument.mode == Mode::Const {
                continue;
            }
            let Expression::Name(name) = &argument.value else {
                continue;
            };
            let (_, ty, keys) = self.variable(scope, name)?;
            if let Some(keys) = keys_to_check(ty, keys) {
                statement.push_str(&format!(
                    " ::detour_runtime::check_keys(&{}, {:?}, {keys});",
                    self.place(scope, &argument.value)?,
                    name.text
                ));
            }
        }
        if in_order {
            return Ok(if statement.contains("check_keys") {
                format!("{{ {statement} }}")
            } else {
                statement
            });
        }

        evaluated.sort_by_key(|(written, _)| *written);
        let lets: Vec<String> = evaluated
            .iter()
            .map(|(written, input)| format!("let {} = {input};", local(*written)))
            .collect();
        Ok(format!("{{ {} {statement} }}", lets.join(" ")))
    }

    /// An assignment, made where `scope` is in scope, as a Rust statement.
    /// A global variable's value is worked out before the database is locked to store it, since
    /// working it out may read the database.
    fn assignment(&self, scope: &Scope, assignment: &Assignment) -> Result<String, InternalError> {
        let (held, ty, keys) = self.variable(scope, &assignment.target)?;
        let value = keyed(
            self.assigned(scope, assignment.shorthand.as_ref(), &assignment.value, ty)?,
            &assignment.target.text,
            ty,
            keys,
        );
        if *held == Held::Global {
            return Ok(format!(
                "{{ let __value: {} = {value}; self::__write(|__database| __database.{} = __value); }}",
                rust_type(ty)?,
                identifier(&assignment.target.text)
            ));
        }
        let place = self.place_of(scope, &assignment.target)?;

        Ok(format!("{place} = {value};"))
    }

    /// `value`, of type `ty`, assigned to a variable, or to an attribute in `replace`'s braces,
    /// as a Rust expression, where it was written as `shorthand`, if it was: `d_insert` and
    /// `i_delete` check what they were given, with errors in their own words.
    fn assigned(
        &self,
        scope: &Scope,
        shorthand: Option<&Shorthand>,
        value: &Expression,
        ty: &str,
    ) -> Result<String, InternalError> {
        match shorthand.map(|shorthand| shorthand.kind) {
            Some(ShorthandKind::IncludedDelete) => self.included_delete(scope, value),
            Some(ShorthandKind::DisjointInsert) => self.disjoint_insert(scope, value),
            _ => self.value(scope, value, ty),
        }
    }

    /// The new value of the target of `d_insert T r`, whose `value` the parser writes as `T
    /// d_union r`: the union, checking that no tuple of `r` is in `T` already, with an error that
    /// says so in `d_insert`'s words.
    fn disjoint_insert(&self, scope: &Scope, value: &Expression) -> Result<String, InternalError> {
        let Expression::Combination { operands, .. } = value else {
            return internal("a `d_insert` that isn't a union");
        };
        let [target, relation] = operands.as_slice() else {
            return internal("a `d_insert` without a target and a relation");
        };
        Ok(format!(
            "::detour_runtime::disjoint_insert({}, {})",
            self.relation_operand(scope, target)?,
            self.relation_operand(scope, relation)?
        ))
    }

    /// The new value of the target of `i_delete T matching r`, whose `value` the parser writes as
    /// `T minus (T matching r)`: `T not matching r`, checking that every tuple of `r` matches one
    /// of `T`'s.
    fn included_delete(&self, scope: &Scope, value: &Expression) -> Result<String, InternalError> {
        let Expression::Restriction { right: picked, .. } = value else {
            return internal("an `i_delete` that isn't a restriction");
        };
        let Expression::Restriction { left, right, .. } = picked.as_ref() else {
            return internal("an `i_delete` that matches nothing");
        };
        Ok(format!(
            "::detour_runtime::included_not_matching({}, {})",
            self.relation_operand(scope, left)?,
            self.relation_operand(scope, right)?
        ))
    }

    /// A local variable's declaration, made where `scope` is in scope, as a Rust statement,
    /// together with the variable's type.
    fn local(&self, scope: &Scope, local: &Local) -> Result<(String, String), InternalError> {
        let ty = self.local_type(&local.name)?;
        let declaration = format!(
            "let mut {}: {}",
            identifier(&local.name.text),
            rust_type(&ty)?
        );
        let rust = match &local.value {
            Some(value) => {
                let value = self.value(scope, value, &ty)?;
                format!(
                    "{declaration} = {};",
                    keyed(value, &local.name.text, &ty, &local.keys)
                )
            }
            None => format!("{declaration};"),
        };

        Ok((rust, ty))
    }

    /// A local constant's declaration, made where `scope` is in scope, as a Rust statement,
    /// together with the constant's type.
    fn constant(
        &self,
        scope: &Scope,
        constant: &Constant,
    ) -> Result<(String, String), InternalError> {
        let ty = self.local_type(&constant.name)?;
        let value = self.value(scope, &constant.value, &ty)?;
        let rust = format!(
            "let {}: {} = {};",
            identifier(&constant.name.text),
            rust_type(&ty)?,
            keyed(value, &constant.name.text, &ty, &constant.keys)
        );

        Ok((rust, ty))
    }

    /// The type of the local variable or constant declared as `name`.
    fn local_type(&self, name: &Name) -> Result<String, InternalError> {
        match self.checked().local_type(name.span.start) {
            Some(ty) => Ok(ty),
            None => internal(format!("`{}` has no type", name.text)),
        }
    }

    /// The constants in scope throughout the file whose routines are being generated: in the
    /// program's, its own and the prelude's, whose names differ, and in the prelude's, its own.
    fn constants_scope(&self) -> Scope<'c> {
        let mut scope: Scope<'c> = self
            .prelude_constants
            .iter()
            .map(|(name, (_, ty))| (*name, (Held::PreludeConstant, ty.clone(), NO_KEYS)))
            .collect();
        if self.file.get() == Source::Program {
            scope.extend(self.constants.iter().map(|(constant, ty)| {
                (
                    constant.name.text.as_str(),
                    (Held::Constant, ty.clone(), NO_KEYS),
                )
            }));
        }
        scope
    }

    /// The static that holds the constant `name`, held as `held` says, from the file being
    /// generated. A prelude's constant read is one the prelude module must have, and is read
    /// through it, since a prelude type's functions are in the program's.
    fn constant_path(&self, name: &str, held: Held) -> String {
        let local = format!("__constant_{name}");
        if held == Held::Constant {
            return format!("self::{local}");
        }

        if let Some((name, _)) = self.prelude_constants.get_key_value(name) {
            self.used_constants.borrow_mut().insert(name);
        }
        format!("crate::prelude::{local}")
    }

    /// `selector`, as Rust items of the `program` module: a function for its constraint, if it
    /// has one, which says whether it holds, as a function's body does, and the selector's own
    /// function. That halts the program if the constraint doesn't hold of the components it is
    /// given, or if a constraint of its own of its type, or of one of its supertypes, doesn't,
    /// which say that the value is one of the type's, and otherwise works out the type's
    /// canonical components from them, and gives back the value those select, of the type or of
    /// the most specific of its subtypes whose constraints of their own it meets.
    fn selector(&self, selector: &Selector, out: &mut String) -> Result<(), InternalError> {
        let name = &selector.name;
        let operator = &selector.operator;
        let ty = operator.name.text.as_str();
        let boolean = TypeExpression::Named(Name {
            text: "Boolean".to_owned(),
            span: operator.name.span.clone(),
        });
        let check = match &selector.constraint {
            Some(constraint) => {
                let check = format!("{name}_constraint");
                let body = Block {
                    statements: Vec::new(),
                    value: Some(constraint.clone()),
                    span: constraint.span(),
                };
                self.routine(&check, &operator.parameters, Some(&boolean), &body, out)?;
                out.push('\n');
                Some(check)
            }
            None => None,
        };

        // The components are taken as `const` arguments are: by value if they are cheap to
        // copy, and otherwise by reference.
        let mut parameters = Vec::new();
        let mut given = Vec::new();
        let mut known = Known::new();
        for parameter in &operator.parameters {
            let variable = identifier(&parameter.name.text);
            let text = self.checked().type_text(&parameter.ty);
            let held = if is_copy(&text) { "" } else { "&" };
            parameters.push(format!("{variable}: {held}{}", rust_type(&text)?));
            given.push(component_value(&parameter.name.text, &text));
            known.insert(parameter.name.text.clone(), !is_copy(&text));
        }
        out.push_str(&format!(
            "    /// The selector of `{ty}` by {}.\n\
             \x20   pub(super) fn {name}({}) -> ::detour_runtime::DefinedValue {{\n",
            operator
                .parameters
                .iter()
                .map(|parameter| format!("`{}`", parameter.name.text))
                .collect::<Vec<_>>()
                .join(", "),
            parameters.join(", "),
        ));
        if let Some(check) = check {
            let passed: Vec<String> = operator
                .parameters
                .iter()
                .map(|parameter| identifier(&parameter.name.text))
                .collect();
            out.push_str(&format!(
                "        if !self::{check}({}) {{\n            \
                 ::detour_runtime::unmet(\"{ty}\", ::std::vec![{}]);\n        }}\n",
                passed.join(", "),
                given.join(", ")
            ));
        }
        // A component's keys are part of its representation's constraint.
        for (parameter, keys) in operator.parameters.iter().zip(&selector.keys) {
            let text = self.checked().type_text(&parameter.ty);
            if let Some(keys) = keys_to_check(&text, keys) {
                out.push_str(&format!(
                    "        if !::detour_runtime::keys_hold({}, {keys}) {{
                                 ::detour_runtime::unmet(\"{ty}\", ::std::vec![{}]);
        }}
",
                    identifier(&parameter.name.text),
                    given.join(", ")
                ));
            }
        }
        // A type with subtypes, or a subtype, selects a value of its root type, and gives back
        // the most specific type it is, which must be the type or one of its subtypes.
        let root = self.root(ty);
        if !self.lower.contains_key(root.as_str()) {
            let selected = self.selected(ty, ty, &mut known, "        ", out)?;
            out.push_str(&format!("        {selected}\n    }}\n"));
            return Ok(());
        }
        let selected = self.selected(ty, &root, &mut known, "        ", out)?;
        out.push_str(&format!(
            "        let __value = self::__most_specific_{root}({selected});\n"
        ));
        if root == ty {
            out.push_str("        __value\n    }\n");
            return Ok(());
        }
        let fitting: Vec<String> = self
            .descendants(ty)
            .iter()
            .map(|name| format!("\"{name}\""))
            .collect();
        out.push_str(&format!(
            "        match __value.ty() {{\n            {} => __value,\n            \
             _ => ::detour_runtime::unmet(\"{ty}\", ::std::vec![{}]),\n        }}\n    }}\n",
            fitting.join(" | "),
            given.join(", ")
        ));

        Ok(())
    }

    /// The functions of the type called `ty`, as Rust items of the `program` module, each after a
    /// blank line: its selectors, among `selectors`, its implementation's, its constraint of its
    /// own's, if it has one, the one that works out the most specific type of a value of it, if
    /// it is a root type with types below it, and those that read its components. A prelude
    /// type's are generated with the prelude's check, as the prelude's routines are. The
    /// prelude's types it is a subtype of are used too.
    fn type_items(
        &self,
        ty: &str,
        selectors: &[Selector],
        out: &mut String,
    ) -> Result<(), InternalError> {
        let source = if self.prelude_types.contains(ty) {
            Source::Prelude
        } else {
            Source::Program
        };
        let previous = self.file.replace(source);
        for selector in selectors {
            if selector.source == source && selector.operator.name.text == ty {
                out.push('\n');
                self.selector(selector, out)?;
            }
        }
        if let Some(implementation) = self.implementations.get(ty) {
            self.implementation(implementation, out)?;
        }
        if let Some(constraint) = self.specializations.get(ty) {
            self.specialization(ty, constraint, out)?;
        }
        if self.lower.contains_key(ty) && self.canonical.contains_key(ty) && self.root(ty) == ty {
            self.most_specific(ty, out)?;
        }
        if self.canonical.contains_key(ty) {
            self.readers(ty, out)?;
        }
        for supertype in self.lineage(ty) {
            self.use_type(&supertype);
        }
        self.file.set(previous);
        Ok(())
    }

    /// Rust `let`s that work out the canonical components of the type called `selected`, from
    /// those `known` holds, components of the type called `ty`, and the Rust expression for the
    /// value of `selected` they select.
    fn selected(
        &self,
        ty: &str,
        selected: &str,
        known: &mut Known,
        indent: &str,
        out: &mut String,
    ) -> Result<String, InternalError> {
        let Some(canonical) = self.canonical.get(selected) else {
            return internal(format!("`{selected}` has no canonical components"));
        };
        let wanted: Vec<&str> = canonical.iter().map(String::as_str).collect();
        self.worked_out(ty, known, &wanted, indent, out)?;
        let values = canonical
            .iter()
            .map(|component| {
                let text = self.component_type(ty, component)?;
                Ok(component_value(component, &text))
            })
            .collect::<Result<Vec<String>, InternalError>>()?;
        Ok(format!(
            "::detour_runtime::select(\"{selected}\", ::std::vec![{}])",
            values.join(", ")
        ))
    }

    /// The type with possible representations that the type called `ty` is, or is a subtype of,
    /// whose supertypes have none: the type whose values are those of `ty`, its supertypes with
    /// possible representations, and its subtypes, which the checker makes sure is one.
    fn root(&self, ty: &str) -> String {
        let mut root = ty;
        while let Some(supertype) = self.supertypes.get(root).and_then(|supertypes| {
            supertypes
                .iter()
                .find(|supertype| self.canonical.contains_key(**supertype))
        }) {
            root = supertype;
        }
        root.to_owned()
    }

    /// Rust `let`s that work out what the constraint of its own of the type called
    /// `specialized` is a condition on, the components of its supertypes' possible
    /// representations, from those `known` holds, components of the type called `ty`, which is
    /// `specialized`, one of its subtypes, or one of its supertypes, and the Rust expression that
    /// says whether it holds.
    fn specialization_call(
        &self,
        ty: &str,
        specialized: &str,
        known: &mut Known,
        indent: &str,
        out: &mut String,
    ) -> Result<String, InternalError> {
        let files = [&self.program.prelude, &self.program.program];
        let parameters = inherited_components(&files, specialized);
        let wanted: Vec<&str> = parameters.iter().map(|p| p.name.text.as_str()).collect();
        self.worked_out(ty, known, &wanted, indent, out)?;
        let arguments: Vec<String> = parameters
            .iter()
            .map(|parameter| {
                let name = parameter.name.text.as_str();
                let text = self.checked().type_text(&parameter.ty);
                let by_reference = known.get(name).copied().unwrap_or(false);
                match (is_copy(&text), by_reference) {
                    (true, _) | (false, true) => identifier(name),
                    (false, false) => format!("&{}", identifier(name)),
                }
            })
            .collect();
        Ok(format!(
            "self::__specialization_{specialized}({})",
            arguments.join(", ")
        ))
    }

    /// The constraint of its own of the type called `ty`, `constraint`, as a Rust item of the
    /// `program` module: a function of the components of its supertypes' possible
    /// representations that says whether it holds, as a function's body does.
    fn specialization(
        &self,
        ty: &str,
        constraint: &Expression,
        out: &mut String,
    ) -> Result<(), InternalError> {
        let files = [&self.program.prelude, &self.program.program];
        let parameters: Vec<Parameter> = inherited_components(&files, ty)
            .into_iter()
            .map(|component| Parameter {
                mode: Mode::Const,
                name: component.name.clone(),
                ty: component.ty.clone(),
                keys: Vec::new(),
                span: component.span.clone(),
            })
            .collect();
        let boolean = TypeExpression::Named(Name {
            text: "Boolean".to_owned(),
            span: constraint.span(),
        });
        let body = Block {
            statements: Vec::new(),
            value: Some(constraint.clone()),
            span: constraint.span(),
        };
        out.push('\n');
        self.routine(
            &format!("__specialization_{ty}"),
            &parameters,
            Some(&boolean),
            &body,
            out,
        )
    }

    /// The function that gives back the value it is given, of the root type called `root`, as a
    /// value of its most specific type, held as that type's values are, as a Rust item of the
    /// `program` module. It works out which of the types below `root` the value is of, each
    /// after its supertypes: one with a constraint of its own, if it is of its supertype and
    /// meets the constraint, and one with several supertypes, if it is of each. The most specific
    /// type is the one of those that none of the others is a subtype of, and if there is more
    /// than one, the value has no most specific type, which halts the program.
    fn most_specific(&self, root: &str, out: &mut String) -> Result<(), InternalError> {
        let Some(canonical) = self.canonical.get(root) else {
            return internal(format!("`{root}` has no canonical components"));
        };
        out.push_str(&format!(
            "\n    /// A value of `{root}`, as a value of the most specific type it is.\n\
             \x20   pub(super) fn __most_specific_{root}(value: ::detour_runtime::DefinedValue) \
             -> ::detour_runtime::DefinedValue {{\n"
        ));
        let known = self.held(root, canonical, "        ", out)?;
        let ordered = self.ordered(root);
        let flag = |name: &str| format!("__is_{name}");

        // Which types the value is of.
        for ty in ordered.iter().filter(|ty| *ty != root) {
            let conditions: Vec<String> = self
                .supertypes
                .get(ty.as_str())
                .into_iter()
                .flatten()
                .filter(|supertype| **supertype != root)
                .map(|supertype| flag(supertype))
                .collect();
            out.push_str(&format!("        let {} = ", flag(ty)));
            if !conditions.is_empty() {
                out.push_str(&conditions.join(" && "));
            }
            let Some(supertype) = self.supertypes.get(ty.as_str()).and_then(|s| s.first()) else {
                return internal(format!("`{ty}` has no supertype"));
            };
            if self.specializations.contains_key(ty.as_str()) {
                if !conditions.is_empty() {
                    out.push_str(" && ");
                }
                out.push_str("{\n");
                let mut inner = known.clone();
                let holds =
                    self.specialization_call(supertype, ty, &mut inner, "            ", out)?;
                out.push_str(&format!("            {holds}\n        }}"));
            }
            out.push_str(";\n");
        }

        // The most specific of them.
        out.push_str(
            "        let mut __most_specific: ::std::vec::Vec<&str> = ::std::vec::Vec::new();\n",
        );
        for ty in &ordered {
            let below: Vec<String> = self
                .descendants(ty)
                .iter()
                .filter(|name| *name != ty)
                .map(|name| flag(name))
                .collect();
            let mut conditions = Vec::new();
            if ty != root {
                conditions.push(flag(ty));
            }
            if !below.is_empty() {
                conditions.push(format!("!({})", below.join(" || ")));
            }
            out.push_str(&format!(
                "        if {} {{\n            __most_specific.push(\"{ty}\");\n        }}\n",
                if conditions.is_empty() {
                    "true".to_owned()
                } else {
                    conditions.join(" && ")
                }
            ));
        }
        out.push_str(
            "        if __most_specific.len() != 1 {\n            \
             ::detour_runtime::overlapping(&value, &__most_specific);\n        }\n        \
             match __most_specific[0] {\n",
        );
        for ty in &ordered {
            if ty == root {
                out.push_str(&format!("            \"{root}\" => value,\n"));
                continue;
            }
            out.push_str(&format!("            \"{ty}\" => {{\n"));
            let mut inner = known.clone();
            let selected = self.selected(ty, ty, &mut inner, "                ", out)?;
            out.push_str(&format!("                {selected}\n            }}\n"));
        }
        out.push_str(&format!(
            "            _ => ::std::unreachable!(\"a type that isn't `{root}` or below it\"),\n        \
             }}\n    }}\n"
        ));
        Ok(())
    }

    /// The type called `root` and the types below it, each after its supertypes, and otherwise
    /// in the order of their names.
    fn ordered(&self, root: &str) -> Vec<String> {
        let mut waiting: Vec<String> = self.descendants(root);
        waiting.sort();
        let mut ordered: Vec<String> = Vec::new();
        while !waiting.is_empty() {
            let ready = waiting.iter().position(|ty| {
                ty == root
                    || self
                        .supertypes
                        .get(ty.as_str())
                        .into_iter()
                        .flatten()
                        .all(|supertype| ordered.iter().any(|done| done == supertype))
            });
            match ready {
                Some(at) => ordered.push(waiting.remove(at)),
                None => break,
            }
        }
        ordered
    }

    /// Rust `let`s that read `canonical`, the canonical components of the type called `ty`, from
    /// `value`, which holds them in that order, and what they make known.
    fn held(
        &self,
        ty: &str,
        canonical: &[String],
        indent: &str,
        out: &mut String,
    ) -> Result<Known, InternalError> {
        let mut known = Known::new();
        for (position, held) in canonical.iter().enumerate() {
            let rust = rust_type(&self.component_type(ty, held)?)?;
            out.push_str(&format!(
                "{indent}let {}: {rust} = <{rust} as ::detour_runtime::FromValue>::from_value(\
                 &value.values()[{position}]);\n",
                identifier(held),
            ));
            known.insert(held.clone(), false);
        }
        Ok(known)
    }

    /// The functions that read the components of the type called `ty` that `.` doesn't read
    /// from where its values hold them, as Rust items of the `program` module: one for each
    /// component that isn't canonical, or, where `ty` has subtypes by constraint, whose values
    /// hold their own canonical components, for every component. Each works out its component
    /// from the canonical components of the value's most specific type.
    fn readers(&self, ty: &str, out: &mut String) -> Result<(), InternalError> {
        let mut components: Vec<&str> = self
            .component_types
            .keys()
            .filter(|(of, component)| *of == ty && self.read_through(ty, component))
            .map(|(_, component)| *component)
            .collect();
        components.sort();
        let descendants = self.descendants(ty);
        for component in components {
            let text = self.component_type(ty, component)?;
            out.push_str(&format!(
                "\n    /// `{component}` of a `{ty}`, worked out from its canonical components.\n\
                 \x20   pub(super) fn __component_{ty}_{component}(value: &::detour_runtime::DefinedValue) \
                 -> {} {{\n",
                rust_type(&text)?
            ));
            if let [only] = descendants.as_slice() {
                self.reader_body(only, component, "        ", out)?;
                out.push_str("    }\n");
                continue;
            }
            out.push_str("        match value.ty() {\n");
            for most_specific in &descendants {
                out.push_str(&format!("            \"{most_specific}\" => {{\n"));
                self.reader_body(most_specific, component, "                ", out)?;
                out.push_str("            }\n");
            }
            out.push_str(&format!(
                "            _ => ::std::unreachable!(\"a value of `{ty}` of another type\"),\n        \
                 }}\n    }}\n"
            ));
        }
        Ok(())
    }

    /// The Rust that reads `component` of `value`, whose most specific type is the one called
    /// `ty`, from its canonical components, and ends with its value.
    fn reader_body(
        &self,
        ty: &str,
        component: &str,
        indent: &str,
        out: &mut String,
    ) -> Result<(), InternalError> {
        let Some(canonical) = self.canonical.get(ty) else {
            return internal(format!("`{ty}` has no canonical components"));
        };
        let mut known = self.held(ty, canonical, indent, out)?;
        self.worked_out(ty, &mut known, &[component], indent, out)?;
        out.push_str(&format!("{indent}{}\n", identifier(component)));
        Ok(())
    }

    /// Whether `.` reads `component` of a value of the type called `ty` with a function of its
    /// own, rather than from where values of `ty` hold it.
    fn read_through(&self, ty: &str, component: &str) -> bool {
        self.lower.contains_key(ty)
            || !self
                .canonical
                .get(ty)
                .is_some_and(|canonical| canonical.iter().any(|held| held == component))
    }

    /// The type called `ty` and its proper supertypes, nearer ones first, each once.
    fn lineage(&self, ty: &str) -> Vec<String> {
        let mut found: Vec<String> = Vec::new();
        let mut waiting: VecDeque<&str> = VecDeque::from([ty]);
        while let Some(name) = waiting.pop_front() {
            if found.iter().any(|seen| seen == name) {
                continue;
            }
            found.push(name.to_owned());
            if let Some(supertypes) = self.supertypes.get(name) {
                waiting.extend(supertypes.iter().copied());
            }
        }
        found
    }

    /// The type called `ty` and its subtypes by constraint, theirs, and so on, each once.
    fn descendants(&self, ty: &str) -> Vec<String> {
        let mut found: Vec<String> = Vec::new();
        let mut waiting: VecDeque<&str> = VecDeque::from([ty]);
        while let Some(name) = waiting.pop_front() {
            if found.iter().any(|seen| seen == name) {
                continue;
            }
            found.push(name.to_owned());
            if let Some(subtypes) = self.lower.get(name) {
                waiting.extend(subtypes.iter().copied());
            }
        }
        found
    }

    /// `implementation`, as Rust items of the `program` module: a function for each of its
    /// definitions, of the components it uses, and one for each component it can be worked out
    /// backwards for.
    fn implementation(
        &self,
        implementation: &Implementation,
        out: &mut String,
    ) -> Result<(), InternalError> {
        let ty = implementation.ty.text.as_str();
        for definition in &implementation.definitions {
            let component = definition.name.text.as_str();
            let parameters = self
                .check_of(ty)
                .definition_uses(ty, component)
                .iter()
                .map(|used| {
                    let Some(parsed) = self.component_types.get(&(ty, used.as_str())) else {
                        return internal(format!("`{ty}` has no component `{used}`"));
                    };
                    Ok(Parameter {
                        mode: Mode::Const,
                        name: Name {
                            text: used.clone(),
                            span: definition.span.clone(),
                        },
                        ty: (*parsed).clone(),
                        keys: Vec::new(),
                        span: definition.span.clone(),
                    })
                })
                .collect::<Result<Vec<Parameter>, InternalError>>()?;
            let Some(result) = self.component_types.get(&(ty, component)) else {
                return internal(format!("`{ty}` has no component `{component}`"));
            };
            let body = Block {
                statements: Vec::new(),
                value: Some(definition.value.clone()),
                span: definition.span.clone(),
            };
            out.push('\n');
            self.routine(
                &format!("__define_{ty}_{component}"),
                &parameters,
                Some(result),
                &body,
                out,
            )?;
            for solved in self.check_of(ty).solvable(ty, component) {
                self.solver(ty, definition, &solved, out)?;
            }
        }

        Ok(())
    }

    /// The function that works `definition`, in the implementation of the type called `ty`,
    /// out backwards for the component `solved`, as a Rust item of the `program` module. Its
    /// parameters are the component the definition defines and the others it uses, in the order
    /// of their names after it. From the definition's value, it goes down to where it names
    /// `solved`, which it does once, working out each operation's operand on the way from the
    /// operation's result and its other operands, by the operator's relconst, from one of its
    /// keys that lacks that operand (see `::detour_runtime::solve`). The checker makes sure every
    /// operation on the way has such a key.
    fn solver(
        &self,
        ty: &str,
        definition: &ComponentDefinition,
        solved: &str,
        out: &mut String,
    ) -> Result<(), InternalError> {
        let defined = definition.name.text.as_str();
        let mut parameters: Vec<String> = vec![defined.to_owned()];
        parameters.extend(
            self.check_of(ty)
                .definition_uses(ty, defined)
                .into_iter()
                .filter(|used| used != solved),
        );
        let mut scope = Scope::new();
        let mut heading = Vec::new();
        for parameter in &parameters {
            let text = self.component_type(ty, parameter)?;
            let held = if is_copy(&text) { "" } else { "&" };
            heading.push(format!(
                "{}: {held}{}",
                identifier(parameter),
                rust_type(&text)?
            ));
            scope.insert(parameter.as_str(), (Held::Shared, text, NO_KEYS));
        }
        let Some(path) = path_to(&definition.value, solved) else {
            return internal(format!("`{defined}` doesn't name `{solved}` once"));
        };
        let result = self.component_type(ty, solved)?;
        let defined_type = self.component_type(ty, defined)?;
        let start = if is_copy(&defined_type) {
            identifier(defined)
        } else {
            format!("{}.clone()", identifier(defined))
        };

        self.temporaries.set(0);
        let mut steps = Vec::new();
        for (operation, child) in path {
            let Some(declaration) = self.checked().function(&operation.span()) else {
                return internal("an operation on the way that calls no function");
            };
            let (function, _) = self.callee(&declaration, None)?;
            let Some(operator) = detour_algebra::Operator::ALL
                .iter()
                .copied()
                .find(|operator| operator.name() == function.name.text)
            else {
                return internal(format!("no relconst for `{}`", function.name.text));
            };
            let mut types = Vec::new();
            for role in &operator.roles()[..operator.arity()] {
                let Some(parameter) = function.parameters.iter().find(|p| p.name.text == *role)
                else {
                    return internal(format!("`{}` has no `{role}`", function.name.text));
                };
                types.push(engine_scalar(&self.checked().type_text(&parameter.ty))?);
            }
            let Some(result_type) = &function.result else {
                return internal(format!("`{}` has no result", function.name.text));
            };
            types.push(engine_scalar(&self.checked().type_text(result_type))?);
            let Some(key) = operator
                .keys(&types)
                .iter()
                .find(|key| !key.contains(&child))
            else {
                return internal(format!("no key of `{}` lacks its operand", operator.name()));
            };
            let operands: Vec<&Expression> = match operation {
                Expression::Binary { left, right, .. } => vec![left, right],
                Expression::Unary { operand, .. } => vec![operand],
                _ => return internal("an operation on the way that isn't one"),
            };
            let mut known = Vec::new();
            for &role in key.iter() {
                if role == operator.arity() {
                    known.push("__value".to_owned());
                    continue;
                }
                let operand = operands[role];
                let Some(operand_type) = self.checked().expression_type(&operand.span()) else {
                    return internal("an operand without a type");
                };
                known.push(format!(
                    "::detour_runtime::Value::from({})",
                    self.value(&scope, operand, &operand_type)?
                ));
            }
            steps.push(format!(
                "        let __value = ::detour_runtime::solve(::detour_runtime::Operator::{operator:?}, \
                 &{key:?}, ::std::vec![{}], {child}, \"{ty}\", \"{solved}\");\n",
                known.join(", ")
            ));
        }

        out.push_str(&format!(
            "\n    /// `{solved}` of a `{ty}`, worked out backwards by the definition of `{defined}`.\n\
             \x20   pub(super) fn __solve_{ty}_{solved}_by_{defined}({}) -> {} {{\n",
            heading.join(", "),
            rust_type(&result)?
        ));
        for temporary in self.pending.borrow_mut().drain(..) {
            out.push_str(&format!("        let mut {temporary};\n"));
        }
        out.push_str(&format!(
            "        let __value = ::detour_runtime::Value::from({start});\n"
        ));
        for step in steps {
            out.push_str(&step);
        }
        out.push_str(&format!(
            "        <{} as ::detour_runtime::FromValue>::from_value(&__value)\n    }}\n",
            rust_type(&result)?
        ));

        Ok(())
    }

    /// The canonical text of the type of `component` of the type called `ty`.
    fn component_type(&self, ty: &str, component: &str) -> Result<String, InternalError> {
        match self.component_types.get(&(ty, component)) {
            Some(parsed) => Ok(self.checked().type_text(parsed)),
            None => internal(format!("`{ty}` has no component `{component}`")),
        }
    }

    /// Rust `let`s that work out `wanted`, components of the type called `ty`, from those
    /// `known` holds, by calling the functions of the definitions of its implementation and of
    /// its supertypes', each once the components it uses are known, until every one wanted is.
    /// The checker makes sure they can be.
    fn worked_out(
        &self,
        ty: &str,
        known: &mut Known,
        wanted: &[&str],
        indent: &str,
        out: &mut String,
    ) -> Result<(), InternalError> {
        let mut definitions: Vec<(String, &str)> = Vec::new();
        for implementing in self.lineage(ty) {
            if let Some(implementation) = self.implementations.get(implementing.as_str()) {
                for definition in &implementation.definitions {
                    definitions.push((implementing.clone(), definition.name.text.as_str()));
                }
            }
        }
        while wanted
            .iter()
            .any(|component| !known.contains_key(*component))
        {
            // The steps that can be taken: a definition whose uses are known works out its
            // component, and one whose component is known, and all of whose uses are but one,
            // works that one out backwards. A step that works out a component wanted is taken
            // first, so that nothing is worked out that isn't needed where that can be helped.
            let mut steps: Vec<(String, String, Vec<String>)> = Vec::new();
            for (implementing, component) in &definitions {
                let uses = self
                    .check_of(implementing)
                    .definition_uses(implementing, component);
                if !known.contains_key(*component)
                    && uses.iter().all(|used| known.contains_key(used))
                {
                    steps.push((
                        (*component).to_owned(),
                        format!("__define_{implementing}_{component}"),
                        uses,
                    ));
                }
            }
            for (implementing, defined) in &definitions {
                if !known.contains_key(*defined) {
                    continue;
                }
                let uses = self
                    .check_of(implementing)
                    .definition_uses(implementing, defined);
                for solved in self.check_of(implementing).solvable(implementing, defined) {
                    if !known.contains_key(&solved)
                        && uses
                            .iter()
                            .all(|used| *used == solved || known.contains_key(used))
                    {
                        let mut given = vec![(*defined).to_owned()];
                        given.extend(uses.iter().filter(|used| **used != solved).cloned());
                        let function = format!("__solve_{implementing}_{solved}_by_{defined}");
                        steps.push((solved, function, given));
                    }
                }
            }
            let chosen = steps
                .iter()
                .position(|(component, _, _)| wanted.contains(&component.as_str()))
                .unwrap_or(0);
            if steps.is_empty() {
                return internal(format!("`{ty}` can't work out what it needs"));
            }
            let (component, function, given) = steps.swap_remove(chosen);
            let arguments: Vec<String> = given
                .iter()
                .map(|used| {
                    let text = self.component_type(ty, used)?;
                    let by_reference = known.get(used).copied().unwrap_or(false);
                    Ok(match (is_copy(&text), by_reference) {
                        (true, _) | (false, true) => identifier(used),
                        (false, false) => format!("&{}", identifier(used)),
                    })
                })
                .collect::<Result<Vec<String>, InternalError>>()?;
            let text = self.component_type(ty, &component)?;
            out.push_str(&format!(
                "{indent}let {}: {} = self::{function}({});\n",
                identifier(&component),
                rust_type(&text)?,
                arguments.join(", ")
            ));
            known.insert(component, false);
        }

        Ok(())
    }

    /// `constant`, of type `ty`, as a Rust static of the module of the file being generated,
    /// which works out its value the first time it is read, with the constants of that file
    /// in scope.
    fn constant_static(&self, constant: &Constant, ty: &str) -> Result<String, InternalError> {
        self.temporaries.set(0);
        let value = keyed(
            self.value(&self.constants_scope(), &constant.value, ty)?,
            &constant.name.text,
            ty,
            &constant.keys,
        );
        let temporaries: String = self
            .pending
            .borrow_mut()
            .drain(..)
            .map(|temporary| format!("let mut {temporary}; "))
            .collect();

        Ok(format!(
            "    /// The constant `{name}`, worked out the first time it is read.\n\
             \x20   pub(super) static __constant_{name}: ::std::sync::LazyLock<{rust}> =\n\
             \x20       ::std::sync::LazyLock::new(|| {{ {temporaries}{value} }});\n",
            name = constant.name.text,
            rust = rust_type(ty)?,
        ))
    }

    /// A value of type `ty` to store in a variable. A variable's value that isn't cheap to copy
    /// is moved if nothing needs it afterwards, and cloned otherwise.
    fn value(&self, scope: &Scope, value: &Expression, ty: &str) -> Result<String, InternalError> {
        let name = match value {
            Expression::Name(name) if self.is_function(name) => return self.joined(scope, value),
            Expression::Name(name) => name,
            Expression::Integer { .. }
            | Expression::Approximate { .. }
            | Expression::Text { .. }
            | Expression::BinaryLiteral { .. }
            | Expression::Boolean { .. } => {
                return literal(value);
            }
            Expression::Unary { .. }
            | Expression::Binary { .. }
            | Expression::Call(_)
            | Expression::Nary { .. } => {
                return self.operation(scope, value);
            }
            Expression::Relation { tuples, span, .. } => {
                return self.relation_literal(scope, span, tuples);
            }
            Expression::Tuple(tuple) => return self.tuple_literal(scope, tuple),
            Expression::Extract { .. } => return self.extracted(scope, value),
            Expression::Membership { .. } => return self.membership(scope, value),
            Expression::Group { .. }
            | Expression::Ungroup { .. }
            | Expression::Wrap { .. }
            | Expression::Unwrap { .. }
            | Expression::Tclose { .. }
            | Expression::Where { .. }
            | Expression::Project { .. }
            | Expression::Remove { .. }
            | Expression::Rename { .. }
            | Expression::Extend { .. }
            | Expression::Replace { .. } => {
                return self.chained(scope, value);
            }
            Expression::Combination { .. } => return self.combination(scope, value),
            Expression::Restriction { .. } => return self.restriction(scope, value),
            Expression::Image { .. } => return self.image(scope, value),
            Expression::AsRelation { operand, .. } => {
                return match self.tuple_operand(scope, operand)? {
                    Some(relation) => Ok(relation),
                    None => self.value(scope, operand, ty),
                };
            }
            Expression::If {
                condition,
                then,
                otherwise,
                ..
            } => {
                return Ok(format!(
                    "(if {} {{ {} }} else {{ {} }})",
                    self.argument(scope, condition, "Boolean")?,
                    self.value(scope, then, ty)?,
                    self.value(scope, otherwise, ty)?
                ));
            }
        };
        let variable = identifier(&name.text);
        let (held, _, _) = self.variable(scope, name)?;

        Ok(match (held, is_copy(ty)) {
            (Held::Global, _) => global(&variable),
            (Held::Constant | Held::PreludeConstant, true) => {
                format!("*{}", self.constant_path(&name.text, *held))
            }
            (Held::Constant | Held::PreludeConstant, false) => {
                format!("(*{}).clone()", self.constant_path(&name.text, *held))
            }
            (Held::Borrowed, true) => format!("*{variable}"),
            (_, true) => variable,
            (Held::Owned, false) if self.checked().moves(name.span.start) => variable,
            (_, false) => format!("{variable}.clone()"),
        })
    }

    /// An argument for a `const` parameter of type `ty`: by value if the type is cheap to
    /// copy, by reference otherwise.
    fn argument(
        &self,
        scope: &Scope,
        value: &Expression,
        ty: &str,
    ) -> Result<String, InternalError> {
        match value {
            Expression::Name(name) if self.is_function(name) => {
                Ok(format!("&{}", self.joined(scope, value)?))
            }
            Expression::Name(name) => {
                let variable = identifier(&name.text);
                let (held, _, _) = self.variable(scope, name)?;
                Ok(match (held, is_copy(ty)) {
                    (Held::Global, true) => global(&variable),
                    (Held::Global, false) => format!("&{}", global(&variable)),
                    (Held::Constant | Held::PreludeConstant, true) => {
                        format!("*{}", self.constant_path(&name.text, *held))
                    }
                    (Held::Constant | Held::PreludeConstant, false) => {
                        format!("&*{}", self.constant_path(&name.text, *held))
                    }
                    // A `const` parameter is already held the way it is passed on.
                    (Held::Shared, _) => variable,
                    (Held::Borrowed, true) => format!("*{variable}"),
                    (Held::Borrowed, false) => format!("&*{variable}"),
                    (Held::Owned, true) => variable,
                    (Held::Owned, false) => format!("&{variable}"),
                })
            }
            Expression::Integer { .. }
            | Expression::Approximate { .. }
            | Expression::Text { .. }
            | Expression::BinaryLiteral { .. }
            | Expression::Boolean { .. }
                if is_copy(ty) =>
            {
                literal(value)
            }
            Expression::Integer { .. }
            | Expression::Approximate { .. }
            | Expression::Text { .. }
            | Expression::BinaryLiteral { .. }
            | Expression::Boolean { .. } => Ok(format!("&{}", literal(value)?)),
            Expression::Unary { .. }
            | Expression::Binary { .. }
            | Expression::Call(_)
            | Expression::Nary { .. }
                if is_copy(ty) =>
            {
                self.operation(scope, value)
            }
            Expression::Unary { .. }
            | Expression::Binary { .. }
            | Expression::Call(_)
            | Expression::Nary { .. } => Ok(format!("&{}", self.operation(scope, value)?)),
            Expression::Relation { tuples, span, .. } if is_copy(ty) => {
                self.relation_literal(scope, span, tuples)
            }
            Expression::Relation { tuples, span, .. } => {
                Ok(format!("&{}", self.relation_literal(scope, span, tuples)?))
            }
            Expression::Tuple(tuple) => Ok(format!("&{}", self.tuple_literal(scope, tuple)?)),
            Expression::Membership { .. } => self.membership(scope, value),
            Expression::Extract { .. } if is_copy(ty) => self.extracted(scope, value),
            Expression::Extract { .. } => Ok(format!("&{}", self.extracted(scope, value)?)),
            Expression::Group { .. }
            | Expression::Ungroup { .. }
            | Expression::Wrap { .. }
            | Expression::Unwrap { .. }
            | Expression::Tclose { .. }
            | Expression::Where { .. }
            | Expression::Project { .. }
            | Expression::Remove { .. }
            | Expression::Rename { .. }
            | Expression::Extend { .. }
            | Expression::Replace { .. }
                if is_copy(ty) =>
            {
                self.chained(scope, value)
            }
            Expression::Group { .. }
            | Expression::Ungroup { .. }
            | Expression::Wrap { .. }
            | Expression::Unwrap { .. }
            | Expression::Tclose { .. }
            | Expression::Where { .. }
            | Expression::Project { .. }
            | Expression::Remove { .. }
            | Expression::Rename { .. }
            | Expression::Extend { .. }
            | Expression::Replace { .. } => Ok(format!("&{}", self.chained(scope, value)?)),
            Expression::Combination { .. } if is_copy(ty) => self.combination(scope, value),
            Expression::Combination { .. } => Ok(format!("&{}", self.combination(scope, value)?)),
            Expression::Restriction { .. } if is_copy(ty) => self.restriction(scope, value),
            Expression::Restriction { .. } => Ok(format!("&{}", self.restriction(scope, value)?)),
            Expression::Image { .. } if is_copy(ty) => self.image(scope, value),
            Expression::Image { .. } => Ok(format!("&{}", self.image(scope, value)?)),
            Expression::AsRelation { operand, .. } => match self.tuple_operand(scope, operand)? {
                Some(relation) => Ok(format!("&{relation}")),
                None => self.argument(scope, operand, ty),
            },
            Expression::If { .. } if is_copy(ty) => self.value(scope, value, ty),
            Expression::If {
                condition,
                then,
                otherwise,
                ..
            } => Ok(format!(
                "(if {} {{ {} }} else {{ {} }})",
                self.argument(scope, condition, "Boolean")?,
                self.reference(scope, then, ty)?,
                self.reference(scope, otherwise, ty)?
            )),
        }
    }

    /// The body of an `if` branch that gives a reference to the branch's value, of a type that
    /// isn't cheap to copy. A variable, or another `if`, gives a reference already; any other
    /// value is stored in a temporary first, which outlives the branch.
    fn reference(
        &self,
        scope: &Scope,
        branch: &Expression,
        ty: &str,
    ) -> Result<String, InternalError> {
        if matches!(branch, Expression::Name(_) | Expression::If { .. }) {
            return self.argument(scope, branch, ty);
        }

        let number = self.temporaries.get();
        self.temporaries.set(number + 1);
        let temporary = format!("__t{number}");
        self.pending.borrow_mut().push(temporary.clone());

        Ok(format!(
            "{temporary} = {}; &{temporary}",
            self.value(scope, branch, ty)?
        ))
    }

    /// An operation of the relational chain, as a Rust expression whose value is its result.
    fn chained(&self, scope: &Scope, operation: &Expression) -> Result<String, InternalError> {
        let (Expression::Group { operand, .. }
        | Expression::Ungroup { operand, .. }
        | Expression::Wrap { operand, .. }
        | Expression::Unwrap { operand, .. }
        | Expression::Tclose { operand, .. }
        | Expression::Where { operand, .. }
        | Expression::Project { operand, .. }
        | Expression::Remove { operand, .. }
        | Expression::Rename { operand, .. }
        | Expression::Extend { operand, .. }
        | Expression::Replace { operand, .. }) = operation
        else {
            return internal("an operation of the relational chain that isn't one");
        };
        let (Some(ty), Some(operand_type)) = (
            self.checked().expression_type(&operation.span()),
            self.checked().expression_type(&operand.span()),
        ) else {
            return internal("an operation of the relational chain without a type");
        };

        // An operation on a tuple is the operation on the relation of it, whose one tuple it
        // gives.
        if let Some(heading) = operand_type.strip_prefix("Tuple ") {
            let relation_type = format!("Relation {heading}");
            let relation = format!(
                "&::detour_runtime::relation_of({})",
                self.argument(scope, operand, &operand_type)?
            );
            let result = self.operation_on(scope, operation, &relation, &relation_type)?;
            return Ok(format!("::detour_runtime::tuple_from(&{result})"));
        }

        // A Boolean is a relation with no attributes, so the only operations it can be the
        // operand of are those that name none of its attributes. Those that name none at all
        // leave it as it is, and `extend` takes it as the relation it is.
        let extension = matches!(
            operation,
            Expression::Extend { .. } | Expression::Replace { .. }
        );
        // A Boolean has one tuple or none, so its `where` has a tuple if it does and its
        // condition holds, which is evaluated only if it does.
        if let (Expression::Where { condition, .. }, "Boolean") = (operation, operand_type.as_str())
        {
            return Ok(format!(
                "({} && {})",
                self.argument(scope, operand, "Boolean")?,
                self.argument(scope, condition, "Boolean")?
            ));
        }
        let relation = match operand_type.as_str() {
            "Boolean" if !extension => return self.value(scope, operand, "Boolean"),
            "Boolean" => format!(
                "&::detour_runtime::as_relation({})",
                self.value(scope, operand, "Boolean")?
            ),
            _ => self.argument(scope, operand, &operand_type)?,
        };
        let result = self.operation_on(scope, operation, &relation, &operand_type)?;

        // A result with no attributes is a Boolean.
        Ok(if ty == "Boolean" {
            format!("::detour_runtime::as_boolean(&{result})")
        } else {
            result
        })
    }

    /// `operation`, an operation of the relational chain, applied to `relation`, the Rust for its
    /// operand, a relation of type `operand_type`, as a Rust expression whose value is the
    /// relation it gives.
    fn operation_on(
        &self,
        scope: &Scope,
        operation: &Expression,
        relation: &str,
        operand_type: &str,
    ) -> Result<String, InternalError> {
        let names = |names: &[Name]| -> String {
            let names: Vec<String> = names
                .iter()
                .map(|name| format!("{:?}", name.text))
                .collect();
            names.join(", ")
        };
        let renamings = |renamings: &[Renaming]| -> String {
            let pairs: Vec<String> = renamings
                .iter()
                .map(|r| format!("({:?}, {:?})", r.attribute.text, r.name.text))
                .collect();
            pairs.join(", ")
        };
        let result = match operation {
            Expression::Group {
                attributes, name, ..
            } => format!(
                "::detour_runtime::group({relation}, &[{}], {:?})",
                names(attributes),
                name.text
            ),
            Expression::Ungroup { attribute, .. } => format!(
                "::detour_runtime::ungroup({relation}, {:?})",
                attribute.text
            ),
            Expression::Wrap {
                attributes, name, ..
            } => format!(
                "::detour_runtime::wrap({relation}, &[{}], {:?})",
                names(attributes),
                name.text
            ),
            Expression::Unwrap { attribute, .. } => {
                format!("::detour_runtime::unwrap({relation}, {:?})", attribute.text)
            }
            Expression::Tclose { .. } => format!("::detour_runtime::tclose({relation})"),
            Expression::Where { condition, .. } => {
                self.restricted(scope, relation, operand_type, condition)?
            }
            Expression::Project { attributes, .. } => format!(
                "::detour_runtime::project({relation}, &[{}])",
                renamings(attributes)
            ),
            Expression::Remove { attributes, .. } => format!(
                "::detour_runtime::remove({relation}, &[{}])",
                names(attributes)
            ),
            Expression::Rename { attributes, .. } => format!(
                "::detour_runtime::rename({relation}, &[{}])",
                renamings(attributes)
            ),
            Expression::Extend { attributes, .. } => {
                self.extension(scope, "extend", relation, operand_type, attributes)?
            }
            Expression::Replace { attributes, .. } => {
                self.extension(scope, "replace", relation, operand_type, attributes)?
            }
            _ => return internal("an operation of the relational chain that isn't one"),
        };
        Ok(result)
    }

    /// A combination of relations, as a Rust expression whose value is its result. Its
    /// operands are evaluated in the order they are written.
    fn combination(
        &self,
        scope: &Scope,
        combination: &Expression,
    ) -> Result<String, InternalError> {
        let Expression::Combination {
            operator, operands, ..
        } = combination
        else {
            return internal("a combination that isn't one");
        };
        let Some(ty) = self.checked().expression_type(&combination.span()) else {
            return internal("a combination without a type");
        };

        // A `join`, `times`, or `compose` of tuples is that of the relations of them, whose one
        // tuple it gives, which `join` and `compose` of tuples that disagree don't have.
        if ty.starts_with("Tuple ") {
            let mut relations = Vec::new();
            for operand in operands {
                let Some(operand_type) = self.checked().expression_type(&operand.span()) else {
                    return internal("an operand without a type");
                };
                relations.push(format!(
                    "&::detour_runtime::relation_of({})",
                    self.argument(scope, operand, &operand_type)?
                ));
            }
            let combined = match (operator, &relations[..]) {
                (Combiner::Compose, [left, right]) => {
                    format!("::detour_runtime::compose({left}, {right})")
                }
                (Combiner::Compose, _) => return internal("`compose` without two operands"),
                _ => format!("::detour_runtime::join(&[{}])", relations.join(", ")),
            };
            return Ok(format!(
                "::detour_runtime::combined_tuple(&{combined}, {:?})",
                operator.keyword()
            ));
        }
        if self.planned_as_join(combination) {
            return self.joined(scope, combination);
        }

        let mut relations = Vec::new();
        for operand in operands {
            relations.push(self.relation_operand(scope, operand)?);
        }
        let result = match (operator, &relations[..]) {
            (Combiner::Compose, [left, right]) => {
                format!("::detour_runtime::compose({left}, {right})")
            }
            (Combiner::Compose, _) => return internal("`compose` without two operands"),
            _ => format!("::detour_runtime::join(&[{}])", relations.join(", ")),
        };

        // A result with no attributes is a Boolean.
        Ok(if ty == "Boolean" {
            format!("::detour_runtime::as_boolean(&{result})")
        } else {
            result
        })
    }

    /// A restriction of one relation by another, as a Rust expression whose value is its
    /// result. Its operands are evaluated in the order they are written.
    fn restriction(
        &self,
        scope: &Scope,
        restriction: &Expression,
    ) -> Result<String, InternalError> {
        let Expression::Restriction {
            operator,
            left,
            right,
            ..
        } = restriction
        else {
            return internal("a restriction that isn't one");
        };
        let Some(ty) = self.checked().expression_type(&restriction.span()) else {
            return internal("a restriction without a type");
        };
        let function = match operator {
            Restrictor::Matching => "matching",
            Restrictor::NotMatching => "not_matching",
            Restrictor::Minus => "minus",
            Restrictor::IncludedMinus => "included_minus",
        };
        let result = format!(
            "::detour_runtime::{function}({}, {})",
            self.relation_operand(scope, left)?,
            self.relation_operand(scope, right)?
        );

        // A result with no attributes is a Boolean.
        Ok(if ty == "Boolean" {
            format!("::detour_runtime::as_boolean(&{result})")
        } else {
            result
        })
    }

    /// `image operand`, as a Rust expression whose value is its result: the tuples of the
    /// relation `operand` that agree with the tuple in scope on the attributes they share,
    /// without those. They are the attributes of `operand` that the result doesn't have, and the
    /// closure that computes the value the image is in holds each, named like it, as a `const`
    /// parameter is held.
    fn image(&self, scope: &Scope, image: &Expression) -> Result<String, InternalError> {
        let Expression::Image { operand, .. } = image else {
            return internal("an image that isn't one");
        };
        let (Some(ty), Some(operand_type)) = (
            self.checked().expression_type(&image.span()),
            self.checked().expression_type(&operand.span()),
        ) else {
            return internal("an image without a type");
        };
        let kept = attributes_of(&ty);
        let mut shared = Vec::new();
        for (name, attribute_type) in attributes_of(&operand_type) {
            if kept.contains_key(&name) {
                continue;
            }
            let variable = identifier(&name);
            let value = if is_copy(&attribute_type) {
                variable
            } else {
                format!("{variable}.clone()")
            };
            shared.push(format!(
                "({name:?}, ::detour_runtime::Value::from({value}))"
            ));
        }
        let result = format!(
            "::detour_runtime::image({}, &[{}])",
            self.relation_operand(scope, operand)?,
            shared.join(", ")
        );

        // A result with no attributes is a Boolean.
        Ok(if ty == "Boolean" {
            format!("::detour_runtime::as_boolean(&{result})")
        } else {
            result
        })
    }

    /// `left and right` where either has attributes, as a Rust expression whose value is its
    /// result: ◄AND► of the two, or where `left` has no tuples, the relation of the result's
    /// heading with none, without evaluating `right`.
    fn and(
        &self,
        scope: &Scope,
        operation: &Expression,
        left: &Expression,
        right: &Expression,
    ) -> Result<String, InternalError> {
        if self.planned_as_join(operation) {
            return self.joined(scope, operation);
        }
        let (Some(ty), Some(left_type)) = (
            self.checked().expression_type(&operation.span()),
            self.checked().expression_type(&left.span()),
        ) else {
            return internal("an `and` without a type");
        };
        let left = if left_type == "Boolean" {
            format!(
                "::detour_runtime::as_relation({})",
                self.value(scope, left, "Boolean")?
            )
        } else {
            self.value(scope, left, &left_type)?
        };

        Ok(format!(
            "{{ let __left = {left}; if ::detour_runtime::is_empty(&__left) {{ {} }} else {{ \
             ::detour_runtime::join(&[&__left, {}]) }} }}",
            empty_relation(&ty)?,
            self.relation_operand(scope, right)?
        ))
    }

    /// Whether `name`, where it is used, is a function's name used as a value.
    fn is_function(&self, name: &Name) -> bool {
        self.checked().function(&name.span).is_some()
    }

    /// Whether the expression is a relation with attributes, as its type says.
    fn attributed(&self, expression: &Expression) -> bool {
        self.checked()
            .expression_type(&expression.span())
            .is_some_and(|ty| ty != "Boolean")
    }

    /// What `expression` is to the planning of joins (see [`Generator::joined`]).
    fn shape<'e>(&self, expression: &'e Expression) -> Shape<'e> {
        match expression {
            Expression::Name(name) if self.is_function(name) => Shape::Waits,
            Expression::Unary {
                operator: UnaryOperator::Not,
                ..
            }
            | Expression::Binary {
                operator: BinaryOperator::Or | BinaryOperator::Xor | BinaryOperator::Implies,
                ..
            }
            | Expression::Nary {
                operator: BinaryOperator::Or | BinaryOperator::Xor,
                ..
            } if self.attributed(expression) => Shape::Waits,
            Expression::Combination { operator, .. } if operator.is_union() => Shape::Waits,
            Expression::Binary {
                operator: BinaryOperator::And,
                left,
                right,
                ..
            } if self.attributed(expression) => Shape::And(left, right),
            Expression::Nary {
                operator: BinaryOperator::And,
                operands,
                ..
            } if self.attributed(expression) => Shape::Joins(operands),
            Expression::Combination {
                operator: Combiner::Join | Combiner::Times | Combiner::Intersect,
                operands,
                ..
            } => Shape::Joins(operands),
            Expression::Combination {
                operator: Combiner::Compose,
                operands,
                ..
            } => Shape::Compose(operands),
            _ => Shape::Alone,
        }
    }

    /// Whether `expression` is planned as [`Generator::joined`] says: whether it is a function
    /// used as a value, a `not` or an `or` of relations with attributes, or a join or `compose`
    /// with one of those among the operands the checker takes together with its own.
    fn planned_as_join(&self, expression: &Expression) -> bool {
        match self.shape(expression) {
            Shape::Compose(operands) => operands.iter().any(|operand| self.waits_in(operand)),
            _ => self.waits_in(expression),
        }
    }

    /// Whether `operand` waits for what the join around it gives it, or is one of the joins
    /// whose operands are taken together with those around it, with such an operand among them.
    fn waits_in(&self, operand: &Expression) -> bool {
        match self.shape(operand) {
            Shape::Waits => true,
            Shape::And(left, right) => self.waits_in(left) || self.waits_in(right),
            Shape::Joins(operands) => operands.iter().any(|operand| self.waits_in(operand)),
            Shape::Compose(_) | Shape::Alone => false,
        }
    }

    /// Whether `operand` is functions used as values and nothing else, as one, or as the
    /// operands of the joins whose operands are taken together with those around them. Unlike
    /// a `not` or an `or`, a function evaluates nothing until it is given a tuple.
    fn only_functions(&self, operand: &Expression) -> bool {
        match (operand, self.shape(operand)) {
            (Expression::Name(_), Shape::Waits) => true,
            (_, Shape::And(left, right)) => self.only_functions(left) && self.only_functions(right),
            (_, Shape::Joins(operands)) => {
                operands.iter().all(|operand| self.only_functions(operand))
            }
            _ => false,
        }
    }

    /// Whether `expression` can be evaluated given the attributes `given`, as the checker works
    /// that out (see `detour_check`'s finiteness): every function, `not`, and `or` in it has
    /// what it needs from `given`, or from the operands of its group that can be evaluated.
    fn evaluable(&self, expression: &Expression, given: &BTreeSet<String>) -> bool {
        let has = |needs: Vec<String>, given: &BTreeSet<String>| {
            needs.iter().all(|attribute| given.contains(attribute))
        };
        match (branches(expression), self.shape(expression)) {
            (Some((_, operands)), Shape::Waits) => {
                has(self.checked().needs(&expression.span()), given)
                    && operands
                        .iter()
                        .all(|operand| self.evaluable(operand, given))
            }
            (None, Shape::Waits) => has(self.checked().needs(&expression.span()), given),
            (_, Shape::And(..) | Shape::Joins(_)) => {
                let mut leaves = Vec::new();
                self.leaves(expression, &mut leaves);
                self.closes(&leaves, given.clone())
            }
            (_, Shape::Compose(operands)) => {
                let leaves: Vec<&Expression> = operands.iter().collect();
                self.closes(&leaves, BTreeSet::new())
            }
            (_, Shape::Alone) => true,
        }
    }

    /// Whether the operands of a group, `leaves`, can all be evaluated, starting from the
    /// attributes `given`, and adding those of each operand once it can be.
    fn closes(&self, leaves: &[&Expression], mut given: BTreeSet<String>) -> bool {
        let mut pending: Vec<&Expression> = leaves.to_vec();
        loop {
            let before = pending.len();
            pending.retain(|leaf| {
                if !self.evaluable(leaf, &given) {
                    return true;
                }
                if let Some(ty) = self.checked().expression_type(&leaf.span()) {
                    given.extend(attributes_of(&ty).into_keys());
                }
                false
            });
            if pending.is_empty() {
                return true;
            }
            if pending.len() == before {
                return false;
            }
        }
    }

    /// The operands of `expression`'s group, with those of the joins among them in place of the
    /// joins, and theirs in turn.
    fn leaves<'e>(&self, expression: &'e Expression, leaves: &mut Vec<&'e Expression>) {
        match self.shape(expression) {
            Shape::And(left, right) => {
                self.leaves(left, leaves);
                self.leaves(right, leaves);
            }
            Shape::Joins(operands) => {
                for operand in operands {
                    self.leaves(operand, leaves);
                }
            }
            Shape::Waits | Shape::Compose(_) | Shape::Alone => leaves.push(expression),
        }
    }

    /// A join that takes part in it what waits for what the join gives it, or such an operand
    /// alone, as a Rust expression whose value is its result. Those that wait are functions
    /// used as values, `not`, and `or`. The checker takes the operands of `and`, `join`,
    /// `times`, and `intersect` nested in one another together, and those of a `compose`
    /// together, and makes sure each that waits gets what it needs from them. So the operands
    /// are evaluated as each is written, in order, joining each with what came before, and each
    /// that waits is applied to that join as soon as it has what it needs:
    ///
    /// - a function is called for every tuple, going through every value of the type of each
    ///   parameter it still lacks;
    /// - `not r` keeps the tuples that `r`, evaluated with each of them, doesn't have, after
    ///   going through every value of the type of each of `r`'s attributes still lacking;
    /// - `r implies s` keeps the tuples that `r`, evaluated with them, doesn't have, or that `s`,
    ///   evaluated with those that `r` has, has, and evaluates `s` only if `r` has some;
    /// - `r or s` is the union of `r` and `s`, each evaluated with the tuples, after going
    ///   through every value of the type of each attribute it lacks, and `xor` and the unions
    ///   keep what they keep of their operands, each evaluated with the tuples.
    ///
    /// `and` between two operands is still evaluated only as far as its left operand when that
    /// has no tuples, though it doesn't wait for what in the left operand its right one gives
    /// what it needs.
    fn joined(&self, scope: &Scope, root: &Expression) -> Result<String, InternalError> {
        let Some(ty) = self.checked().expression_type(&root.span()) else {
            return internal("a join without a type");
        };
        let operands: Vec<&Expression> = match self.shape(root) {
            Shape::Compose(operands) => operands.iter().collect(),
            _ => vec![root],
        };
        let mut plan = Plan::default();
        for operand in operands {
            plan = self.planned(scope, operand, plan)?;
        }
        let joined = finished(plan)?;

        // `compose` drops the attributes its operands share, which leaves the attributes of its
        // type, and a result with none is a Boolean.
        if ty == "Boolean" {
            return Ok(format!("::detour_runtime::as_boolean(&{joined})"));
        }
        if let Shape::Compose(_) = self.shape(root) {
            let kept: Vec<String> = attributes_of(&ty)
                .into_keys()
                .map(|name| format!("({name:?}, {name:?})"))
                .collect();
            return Ok(format!(
                "::detour_runtime::project(&{joined}, &[{}])",
                kept.join(", ")
            ));
        }
        Ok(joined)
    }

    /// `plan` with `operand` joined in, and everything waiting applied that can be.
    fn planned<'e>(
        &self,
        scope: &Scope,
        operand: &'e Expression,
        mut plan: Plan<'e>,
    ) -> Result<Plan<'e>, InternalError> {
        match self.shape(operand) {
            Shape::Waits => {
                plan.waiting.push(operand);
                self.applied(scope, plan)
            }

            // `and` between two operands evaluates its right operand only if its left one, as
            // far as it can be evaluated, has tuples. A right operand that is only functions
            // calls them for each of those tuples, so it needs no test.
            Shape::And(left, right) if self.waits_in(operand) => {
                let left = self.planned(scope, left, plan)?;
                let Some(evaluated) = left.joined.as_ref().filter(|_| !self.only_functions(right))
                else {
                    return self.planned(scope, right, left);
                };
                let evaluated = evaluated.reference();
                let right = self.planned(
                    scope,
                    right,
                    Plan {
                        joined: Some(Joined::Borrowed("__left".to_owned())),
                        heading: left.heading.clone(),
                        waiting: left.waiting.clone(),
                    },
                )?;
                let Some(joined) = &right.joined else {
                    return internal("an `and` whose right operand is lost");
                };
                let empty = if right.heading.is_empty() {
                    "::detour_runtime::as_relation(false)".to_owned()
                } else {
                    empty_relation(&relation_type(right.heading.clone()))?
                };
                Ok(Plan {
                    joined: Some(Joined::Owned(format!(
                        "{{ let __left = {evaluated}; if ::detour_runtime::is_empty(__left) {{ \
                         {empty} }} else {{ {} }} }}",
                        joined.owned()
                    ))),
                    ..right
                })
            }
            Shape::Joins(operands) if self.waits_in(operand) => {
                for operand in operands {
                    plan = self.planned(scope, operand, plan)?;
                }
                Ok(plan)
            }

            // Anything else is evaluated on its own.
            _ => {
                let Some(ty) = self.checked().expression_type(&operand.span()) else {
                    return internal("an operand without a type");
                };
                let relation = self.relation_operand(scope, operand)?;
                plan.joined = Some(match plan.joined {
                    None => Joined::Borrowed(relation),
                    Some(joined) => Joined::Owned(format!(
                        "::detour_runtime::join(&[{}, {relation}])",
                        joined.reference()
                    )),
                });
                plan.heading.extend(attributes_of(&ty));
                self.applied(scope, plan)
            }
        }
    }

    /// `plan` with each operand waiting applied that has what it needs among the attributes
    /// joined so far, until none is left that does.
    fn applied<'e>(&self, scope: &Scope, mut plan: Plan<'e>) -> Result<Plan<'e>, InternalError> {
        loop {
            let given: BTreeSet<String> = plan.heading.keys().cloned().collect();
            let Some(at) = plan
                .waiting
                .iter()
                .position(|waiting| self.evaluable(waiting, &given))
            else {
                return Ok(plan);
            };
            let waiting = plan.waiting.remove(at);
            plan = match (waiting, branches(waiting)) {
                (Expression::Name(name), _) => self.called(name, plan)?,
                (Expression::Unary { operand, .. }, _) => self.negated(scope, operand, plan)?,
                (
                    Expression::Binary {
                        operator: BinaryOperator::Implies,
                        left,
                        right,
                        ..
                    },
                    _,
                ) => self.implied(scope, waiting, left, right, plan)?,
                (_, Some((kept, operands))) => {
                    self.disjoined(scope, waiting, kept, &operands, plan)?
                }
                _ => return internal("an operand waiting that can't"),
            };
        }
    }

    /// `plan` with every value of the type of each of `attributes` that it lacks joined in.
    fn completed<'e>(
        &self,
        mut plan: Plan<'e>,
        attributes: BTreeMap<String, String>,
    ) -> Result<Plan<'e>, InternalError> {
        for (attribute, ty) in attributes {
            if plan.heading.contains_key(&attribute) {
                continue;
            }
            let values = format!(
                "::detour_runtime::values({attribute:?}, {})",
                engine_type(&ty)?
            );
            plan.joined = Some(Joined::Owned(match plan.joined {
                None => values,
                Some(joined) => {
                    format!(
                        "::detour_runtime::join(&[{}, &{values}])",
                        joined.reference()
                    )
                }
            }));
            plan.heading.insert(attribute, ty);
        }
        Ok(plan)
    }

    /// `plan` with the function `name` stands for called for each of its tuples, which give it
    /// the parameters something must, after going through every value of the type of each
    /// other parameter.
    fn called<'e>(&self, name: &Name, plan: Plan<'e>) -> Result<Plan<'e>, InternalError> {
        let Some(declaration) = self.checked().function(&name.span) else {
            return internal(format!("`{}` is no function", name.text));
        };
        let (function, written) = self.callee(&declaration, Some(&name.text))?;
        let Some(result) = &function.result else {
            return internal(format!("`{}` has no result", name.text));
        };
        let reads: Vec<(String, String)> = function
            .parameters
            .iter()
            .map(|parameter| {
                (
                    parameter.name.text.clone(),
                    self.checked().type_text(&parameter.ty),
                )
            })
            .collect();
        let mut plan = self.completed(plan, reads.iter().cloned().collect())?;
        let joined = plan
            .joined
            .unwrap_or_else(|| Joined::Owned("::detour_runtime::as_relation(true)".to_owned()));

        // Each tuple's parameters are held as `const` parameters are, which is how the function
        // takes them. A built-in that has no result for some arguments gives no tuple for them.
        let passed: Vec<String> = reads.iter().map(|(name, _)| identifier(name)).collect();
        let names: Vec<String> = reads.iter().map(|(name, _)| format!("{name:?}")).collect();
        let result_type = self.checked().type_text(result);
        let computed = match &written {
            Written::Builtin(Builtin::Partial(path)) => format!(
                "{path}({}).map(::detour_runtime::Value::from)",
                passed.join(", ")
            ),
            _ => format!(
                "Some(::detour_runtime::Value::from({}))",
                call(function, &written, &passed, None)?
            ),
        };
        plan.joined = Some(Joined::Owned(format!(
            "::detour_runtime::apply({}, &[{}], ({:?}, {}), |__tuple, __at| {{ {} {computed} }})",
            joined.reference(),
            names.join(", "),
            name.text,
            engine_type(&result_type)?,
            tuple_bindings(&reads).join(" "),
        )));
        plan.heading.insert(name.text.clone(), result_type);
        Ok(plan)
    }

    /// `plan` with `not operand` applied: the tuples that `operand`, evaluated with them, doesn't
    /// have, after going through every value of the type of each of its attributes that `plan`
    /// lacks.
    fn negated<'e>(
        &self,
        scope: &Scope,
        operand: &'e Expression,
        plan: Plan<'e>,
    ) -> Result<Plan<'e>, InternalError> {
        let Some(ty) = self.checked().expression_type(&operand.span()) else {
            return internal("a `not` without a type");
        };
        let plan = self.completed(plan, attributes_of(&ty))?;
        let Some(joined) = &plan.joined else {
            return internal("a `not` with no attributes");
        };
        let kept = finished(self.planned(
            scope,
            operand,
            Plan {
                joined: Some(Joined::Borrowed("__not".to_owned())),
                heading: plan.heading.clone(),
                waiting: Vec::new(),
            },
        )?)?;
        Ok(Plan {
            joined: Some(Joined::Owned(format!(
                "{{ let __not = {}; ::detour_runtime::minus(__not, &{kept}) }}",
                joined.reference()
            ))),
            ..plan
        })
    }

    /// `plan` with `implication`, `left implies right`, applied: the tuples that `left`,
    /// evaluated with them, doesn't have, or that `right`, evaluated with those that `left` has,
    /// has, after going through every value of the type of each attribute that `plan` lacks.
    /// `right` is evaluated only when `left` has some of the tuples.
    fn implied<'e>(
        &self,
        scope: &Scope,
        implication: &Expression,
        left: &'e Expression,
        right: &'e Expression,
        plan: Plan<'e>,
    ) -> Result<Plan<'e>, InternalError> {
        let Some(ty) = self.checked().expression_type(&implication.span()) else {
            return internal("an `implies` without a type");
        };
        let plan = self.completed(plan, attributes_of(&ty))?;
        let Some(joined) = &plan.joined else {
            return internal("an `implies` with no attributes");
        };
        let given = |name: &str| Plan {
            joined: Some(Joined::Borrowed(name.to_owned())),
            heading: plan.heading.clone(),
            waiting: Vec::new(),
        };
        let matched = finished(self.planned(scope, left, given("__implies"))?)?;
        let kept = finished(self.planned(scope, right, given("__if"))?)?;
        Ok(Plan {
            joined: Some(Joined::Owned(format!(
                "{{ let __implies = {}; let __if = &{matched}; if ::detour_runtime::is_empty(__if) \
                 {{ (__implies).clone() }} else {{ ::detour_runtime::minus(__implies, \
                 &::detour_runtime::minus(__if, &{kept})) }} }}",
                joined.reference()
            ))),
            ..plan
        })
    }

    /// `plan` with `disjunction`, an `or`, an `xor`, or a union of `operands`, applied: the
    /// tuples that `kept` keeps of the operands, each evaluated with `plan`'s tuples, after going
    /// through every value of the type of each attribute of the result that the operand lacks.
    fn disjoined<'e>(
        &self,
        scope: &Scope,
        disjunction: &Expression,
        kept: Kept,
        operands: &[&'e Expression],
        plan: Plan<'e>,
    ) -> Result<Plan<'e>, InternalError> {
        let Some(ty) = self.checked().expression_type(&disjunction.span()) else {
            return internal("an `or` without a type");
        };
        let mut branches = Vec::new();
        for operand in operands {
            let branch = self.planned(
                scope,
                operand,
                Plan {
                    joined: plan
                        .joined
                        .as_ref()
                        .map(|_| Joined::Borrowed("__or".to_owned())),
                    heading: plan.heading.clone(),
                    waiting: Vec::new(),
                },
            )?;
            branches.push(completely(self.completed(branch, attributes_of(&ty))?)?.reference());
        }
        let function = match kept {
            Kept::Any => "or",
            Kept::Disjoint => "d_union",
            Kept::Odd => "xor",
        };
        let union = format!("::detour_runtime::{function}(&[{}])", branches.join(", "));
        let mut heading = plan.heading;
        heading.extend(attributes_of(&ty));
        Ok(Plan {
            joined: Some(Joined::Owned(match plan.joined {
                None => union,
                Some(joined) => format!("{{ let __or = {}; {union} }}", joined.reference()),
            })),
            heading,
            waiting: plan.waiting,
        })
    }

    /// Whether `operand` is a relation with attributes, rather than a Boolean.
    fn has_attributes(&self, operand: &Expression) -> Result<bool, InternalError> {
        match self.checked().expression_type(&operand.span()) {
            Some(ty) => Ok(ty != "Boolean"),
            None => internal("an operand without a type"),
        }
    }

    /// `operand`, a relation, as a reference to the runtime's relation, with a Boolean taken as
    /// the relation it is.
    fn relation_operand(
        &self,
        scope: &Scope,
        operand: &Expression,
    ) -> Result<String, InternalError> {
        let Some(ty) = self.checked().expression_type(&operand.span()) else {
            return internal("an operand without a type");
        };
        if ty == "Boolean" {
            Ok(format!(
                "&::detour_runtime::as_relation({})",
                self.value(scope, operand, "Boolean")?
            ))
        } else {
            self.argument(scope, operand, &ty)
        }
    }

    /// The relation of `operand`, a shorthand's operand, as a Rust expression, if it is a tuple,
    /// which the shorthand takes as the relation of it, and `None` if it is a relation.
    fn tuple_operand(
        &self,
        scope: &Scope,
        operand: &Expression,
    ) -> Result<Option<String>, InternalError> {
        let Some(ty) = self.checked().expression_type(&operand.span()) else {
            return internal("a shorthand's operand without a type");
        };
        if !ty.starts_with("Tuple ") {
            return Ok(None);
        }
        Ok(Some(format!(
            "::detour_runtime::relation_of({})",
            self.argument(scope, operand, &ty)?
        )))
    }

    /// An `extend` or a `replace`, as the call of `function` in the runtime, on `relation`, the
    /// Rust for its operand, whose type is `operand_type`, with the values of `attributes`
    /// computed for each tuple by a closure (see [`Generator::per_tuple`]).
    fn extension(
        &self,
        scope: &Scope,
        function: &str,
        relation: &str,
        operand_type: &str,
        attributes: &[Computed],
    ) -> Result<String, InternalError> {
        let mut heading = Vec::new();
        let (names, body) = self.per_tuple(scope, operand_type, |row| {
            let mut values = Vec::new();
            for computed in attributes {
                let Some(ty) = self.checked().expression_type(&computed.value.span()) else {
                    return internal(format!("`{}` has no type", computed.attribute.text));
                };
                heading.push(format!(
                    "({:?}, {})",
                    computed.attribute.text,
                    engine_type(&ty)?
                ));
                values.push(format!(
                    "::detour_runtime::Value::from({})",
                    self.assigned(row, computed.shorthand.as_ref(), &computed.value, &ty)?
                ));
            }
            Ok(format!("::std::vec![{}]", values.join(", ")))
        })?;
        Ok(format!(
            "::detour_runtime::{function}({relation}, &[{names}], &[{}], |__tuple, __at| {{ \
             {body} }})",
            heading.join(", ")
        ))
    }

    /// A `where`, as the call of the runtime's `restrict` on `relation`, the Rust for its
    /// operand, whose type is `operand_type`, with `condition` worked out for each tuple by a
    /// closure (see [`Generator::per_tuple`]).
    fn restricted(
        &self,
        scope: &Scope,
        relation: &str,
        operand_type: &str,
        condition: &Expression,
    ) -> Result<String, InternalError> {
        let (names, body) = self.per_tuple(scope, operand_type, |row| {
            self.argument(row, condition, "Boolean")
        })?;
        Ok(format!(
            "::detour_runtime::restrict({relation}, &[{names}], |__tuple, __at| {{ {body} }})"
        ))
    }

    /// What a closure that works something out for each tuple of a relation of type
    /// `operand_type` needs: the names of the attributes it reads, as the runtime takes them,
    /// and its body. The body gives each attribute of the tuple its name, held as a `const`
    /// parameter is, declares the temporaries that what it works out needs, apart from the
    /// statement's, and ends with the Rust that `computed` writes, given the scope with the
    /// attributes in it.
    fn per_tuple(
        &self,
        scope: &Scope,
        operand_type: &str,
        computed: impl FnOnce(&Scope) -> Result<String, InternalError>,
    ) -> Result<(String, String), InternalError> {
        let reads: Vec<(String, String)> = attributes_of(operand_type).into_iter().collect();
        let mut row: Scope = scope.clone();
        for (name, ty) in &reads {
            row.insert(name.as_str(), (Held::Shared, ty.clone(), NO_KEYS));
        }
        let mut body = tuple_bindings(&reads);

        let outer = self.pending.take();
        let result = computed(&row);
        for temporary in self.pending.replace(outer) {
            body.push(format!("let mut {temporary};"));
        }
        body.push(result?);

        let names: Vec<String> = reads.iter().map(|(name, _)| format!("{name:?}")).collect();
        Ok((names.join(", "), body.join(" ")))
    }

    /// An operation or a call of a function, as a Rust expression whose value is its result.
    fn operation(&self, scope: &Scope, operation: &Expression) -> Result<String, InternalError> {
        if let Expression::Call(call) = operation {
            let Some(declaration) = self.checked().resolution(call.name.span.start) else {
                return internal(format!("`{}` didn't resolve", call.name.text));
            };
            let mut arguments = Vec::new();
            for (written, argument) in call.arguments.iter().enumerate() {
                let Some(parameter) = self.checked().parameter(argument.span.start) else {
                    return internal("an argument with no parameter");
                };
                arguments.push((written, parameter, &argument.value));
            }
            if self.callee(&declaration, Some(&call.name.text))?.0.kind == OperatorKind::Procedure {
                return self.bound(scope, declaration, &arguments);
            }
            let result = self.checked().expression_type(&operation.span());
            return self.invoke(
                scope,
                &declaration,
                Some(&call.name.text),
                &arguments,
                result.as_deref(),
            );
        }

        let operands: Vec<(&str, &Expression)> = match operation {
            // A negative integer literal that fits in a machine word, which needn't be negated
            // when the program runs.
            Expression::Unary {
                operator: UnaryOperator::Minus,
                operand,
                ..
            } if negative_literal(operand).is_some() => {
                let value = negative_literal(operand).expect("a negative literal");
                return Ok(format!("::detour_runtime::Integer::from({value}_i64)"));
            }

            // The language's own operators. `not` and `or` of relations with attributes are
            // ◄NOT► and ◄OR►, planned as joins are, since they take what the join around them
            // gives them.
            Expression::Unary {
                operator: UnaryOperator::Not,
                ..
            }
            | Expression::Binary {
                operator: BinaryOperator::Or | BinaryOperator::Xor | BinaryOperator::Implies,
                ..
            }
            | Expression::Nary {
                operator: BinaryOperator::Or | BinaryOperator::Xor,
                ..
            } if self.attributed(operation) => return self.joined(scope, operation),
            Expression::Unary {
                operator: UnaryOperator::Not,
                operand,
                ..
            } => return Ok(format!("(!{})", self.argument(scope, operand, "Boolean")?)),
            // `and` between relations with attributes is ◄AND►, which needs its right operand
            // only when its left one has tuples, as between Booleans.
            Expression::Binary {
                operator: BinaryOperator::And,
                left,
                right,
                ..
            } if self.has_attributes(left)? || self.has_attributes(right)? => {
                return self.and(scope, operation, left, right);
            }
            Expression::Binary {
                operator:
                    operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Xor),
                left,
                right,
                ..
            } => {
                let rust = match operator {
                    BinaryOperator::And => "&&",
                    BinaryOperator::Or => "||",
                    _ => "!=",
                };
                return Ok(format!(
                    "({} {rust} {})",
                    self.argument(scope, left, "Boolean")?,
                    self.argument(scope, right, "Boolean")?
                ));
            }
            Expression::Binary {
                operator: BinaryOperator::Implies,
                left,
                right,
                ..
            } => {
                return Ok(format!(
                    "(!{} || {})",
                    self.argument(scope, left, "Boolean")?,
                    self.argument(scope, right, "Boolean")?
                ));
            }

            // `and` and `or` applied to a list of operands evaluate every one, since the list
            // has no order that would say which to skip. Rust's `&` and `|` on Booleans do.
            Expression::Nary {
                operator:
                    operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Xor),
                operands,
                ..
            } => {
                // `and` on a list with any relation with attributes is ◄AND► of them all.
                let mut attributed = false;
                for operand in operands {
                    attributed |= self.has_attributes(operand)?;
                }
                if *operator == BinaryOperator::And && self.planned_as_join(operation) {
                    return self.joined(scope, operation);
                }
                if *operator == BinaryOperator::And && attributed {
                    let mut relations = Vec::new();
                    for operand in operands {
                        relations.push(self.relation_operand(scope, operand)?);
                    }
                    return Ok(format!(
                        "::detour_runtime::join(&[{}])",
                        relations.join(", ")
                    ));
                }

                let rust = match operator {
                    BinaryOperator::And => " & ",
                    BinaryOperator::Or => " | ",
                    _ => " ^ ",
                };
                let mut written = Vec::new();
                for operand in operands {
                    written.push(self.argument(scope, operand, "Boolean")?);
                }
                return Ok(format!("({})", written.join(rust)));
            }
            Expression::Nary { operands, .. } => return self.fold(scope, operation, operands),

            Expression::Unary { operand, .. } => vec![("operand", &**operand)],
            Expression::Binary { left, right, .. } => {
                vec![("left", &**left), ("right", &**right)]
            }
            _ => return internal("not an operation"),
        };

        // Every other operator calls the function the checker resolved it to, with its operands
        // as the parameters they go to, written from left to right, but for a comparison of
        // relations, which calls none.
        let Some(declaration) = self.checked().function(&operation.span()) else {
            return match operation {
                Expression::Binary {
                    operator,
                    left,
                    right,
                    ..
                } => self.compared(scope, *operator, left, right),
                _ => internal("an operation that calls no function"),
            };
        };
        let arguments: Vec<(usize, String, &Expression)> = operands
            .into_iter()
            .enumerate()
            .map(|(written, (role, operand))| (written, role.to_owned(), operand))
            .collect();
        self.invoke(scope, &declaration, None, &arguments, None)
    }

    /// `left operator right` for a comparison of relations with the same attributes, or of
    /// tuples or procedure values of the same type, as a Rust expression whose value is whether
    /// it holds. `=` and `<>` are Rust's equality, which for relations is of their tuples,
    /// whatever their layouts, and `<=`, `<`, `>=`, and `>` say whether `left`'s tuples are among
    /// `right`'s, all or only some of them, or the other way around. Booleans are held as
    /// Rust's, whose order is the same: `false`, which has no tuples, is below `true`. The
    /// operands are evaluated from left to right.
    fn compared(
        &self,
        scope: &Scope,
        operator: BinaryOperator,
        left: &Expression,
        right: &Expression,
    ) -> Result<String, InternalError> {
        let Some(ty) = self.checked().expression_type(&left.span()) else {
            return internal("a comparison of relations without a type");
        };
        let (left, right) = (
            self.argument(scope, left, &ty)?,
            self.argument(scope, right, &ty)?,
        );
        let function = match operator {
            _ if ty == "Boolean" => None,
            BinaryOperator::Equal | BinaryOperator::NotEqual => None,
            BinaryOperator::LessOrEqual => Some("subset"),
            BinaryOperator::Less => Some("proper_subset"),
            BinaryOperator::GreaterOrEqual => Some("superset"),
            BinaryOperator::Greater => Some("proper_superset"),
            _ => return internal("a comparison of relations that isn't one"),
        };
        Ok(match function {
            Some(function) => format!("::detour_runtime::{function}({left}, {right})"),
            None => {
                let rust = match operator {
                    BinaryOperator::NotEqual => "!=",
                    BinaryOperator::Equal => "==",
                    _ => operator.symbol(),
                };
                format!("({left} {rust} {right})")
            }
        })
    }

    /// An operator applied to a list of operands, as a Rust expression whose value is its
    /// result: the operands evaluated in order, into locals of their own that hold them as they
    /// are passed, and then the runtime function in [`LISTS`] applied to them all, if there is
    /// one for the function the checker resolved the operator to. Otherwise that function is
    /// applied to the first two, then to that and the third, and so on, which the operator's
    /// associativity makes the same as any other grouping.
    fn fold(
        &self,
        scope: &Scope,
        operation: &Expression,
        operands: &[Expression],
    ) -> Result<String, InternalError> {
        let (Some(declaration), Some(ty)) = (
            self.checked().function(&operation.span()),
            self.checked().expression_type(&operation.span()),
        ) else {
            return internal("a list of operands that calls no function");
        };
        let (function, written) = self.callee(&declaration, None)?;

        let mut lets = Vec::new();
        for (i, operand) in operands.iter().enumerate() {
            lets.push(format!(
                "let __operand{i} = {};",
                self.argument(scope, operand, &ty)?
            ));
        }
        if let Written::Builtin(_) = written
            && let Some((_, list)) = LISTS.iter().find(|(h, _)| *h == heading(function))
        {
            let names: Vec<String> = (0..operands.len())
                .map(|i| format!("__operand{i}"))
                .collect();
            return Ok(format!(
                "{{ {} {list}(&[{}]) }}",
                lets.join(" "),
                names.join(", ")
            ));
        }
        // Each application's result is the next one's left operand, passed the same way.
        let mut left = "__operand0".to_owned();
        let mut folded = String::new();
        for i in 1..operands.len() {
            let mut passed = Vec::new();
            for parameter in &function.parameters {
                passed.push(match parameter.name.text.as_str() {
                    "left" => left.clone(),
                    _ => format!("__operand{i}"),
                });
            }
            folded = call(function, &written, &passed, None)?;
            left = if is_copy(&ty) {
                folded.clone()
            } else {
                format!("&{folded}")
            };
        }

        Ok(format!("{{ {} {folded} }}", lets.join(" ")))
    }

    /// The operator declared at `declaration`, and how a call of it is written. A selector is
    /// found by the name of the type it selects, which the call is written with, `called`, since
    /// a subtype's selectors by its supertypes' possible representations are declared where
    /// those are.
    fn callee(
        &self,
        declaration: &Declaration,
        called: Option<&str>,
    ) -> Result<(&'c Operator, Written), InternalError> {
        match declaration.source {
            Source::Prelude => {
                if let Some((callee, name)) = self.routines.get(&declaration.position) {
                    self.used.borrow_mut().insert(declaration.position);
                    return Ok((*callee, Written::Prelude(name.clone())));
                }
                if let Some(&callee) = self.builtins.get(&declaration.position) {
                    return Ok((callee, Written::Builtin(builtin(callee)?)));
                }
                match self.selector_at(declaration, called) {
                    Some(found) => Ok(found),
                    None => internal(format!("no built-in at {}", declaration.position)),
                }
            }
            Source::Program => {
                if let Some((callee, name)) = self.procedures.get(&declaration.position) {
                    return Ok((*callee, Written::Program(name.clone())));
                }
                match self.selector_at(declaration, called) {
                    Some(found) => Ok(found),
                    None => internal(format!("no operator at {}", declaration.position)),
                }
            }
        }
    }

    /// The selector declared at `declaration`, of the type called `called`, and how a call of
    /// it is written from the file being generated: every type's selectors are generated in the
    /// program's module, a prelude type's if the program uses the type.
    fn selector_at(
        &self,
        declaration: &Declaration,
        called: Option<&str>,
    ) -> Option<(&'c Operator, Written)> {
        let selector = self
            .selectors
            .get(&(declaration.source, declaration.position, called?))?;
        self.use_type(&selector.operator.name.text);
        let written = match self.file.get() {
            Source::Program => Written::Program(selector.name.clone()),
            Source::Prelude => Written::Typed(selector.name.clone()),
        };
        Some((&selector.operator, written))
    }

    /// Notes that the program uses the type called `ty`, which, if the prelude declares it,
    /// has its selectors and other functions generated where the program's are.
    fn use_type(&self, ty: &str) {
        if let Some(&name) = self.prelude_types.get(ty) {
            self.used_types.borrow_mut().insert(name);
        }
    }

    /// The check of the file that declares the type called `ty`, which knows its
    /// implementation.
    fn check_of(&self, ty: &str) -> &'c Checked {
        if self.prelude_types.contains(ty) {
            self.prelude
        } else {
            self.program
        }
    }

    /// A call of the function declared at `declaration`, written with the name `called`, if it
    /// is written with one, as a Rust expression whose value is its result, of the type
    /// `result`, where the checker knows it. Each argument is given with its position as
    /// written, the parameter it goes to, and its value. The arguments are passed in the order
    /// the function's heading declares its parameters, the way `const` arguments are, but
    /// evaluated in the order they are written: where that order is different, they are
    /// evaluated first, in a block, into locals of their own, as a call statement's are.
    fn invoke(
        &self,
        scope: &Scope,
        declaration: &Declaration,
        called: Option<&str>,
        arguments: &[(usize, String, &Expression)],
        result: Option<&str>,
    ) -> Result<String, InternalError> {
        let (function, written) = self.callee(declaration, called)?;

        let mut evaluated: Vec<(usize, String)> = Vec::new();
        for parameter in &function.parameters {
            let Some(&(position, _, value)) = arguments
                .iter()
                .find(|(_, name, _)| *name == parameter.name.text)
            else {
                return internal(format!("no argument for `{}`", parameter.name.text));
            };
            // A Boolean passed where a relation of any of several types is taken is passed as
            // the relation it is.
            let ty = self.checked().type_text(&parameter.ty);
            let open = matches!(
                parameter.ty,
                TypeExpression::Relation {
                    others: Some(_),
                    ..
                }
            );
            let input = if open
                && self.checked().expression_type(&value.span()).as_deref() == Some("Boolean")
            {
                format!(
                    "&::detour_runtime::as_relation({})",
                    self.value(scope, value, "Boolean")?
                )
            } else {
                self.argument(scope, value, &ty)?
            };
            evaluated.push((position, input));
        }

        let in_order = evaluated.is_sorted_by_key(|(position, _)| *position);
        let local = |position: usize| format!("__argument{position}");
        let passed: Vec<String> = evaluated
            .iter()
            .map(|(position, input)| {
                if in_order {
                    input.clone()
                } else {
                    local(*position)
                }
            })
            .collect();
        let invocation = call(function, &written, &passed, result)?;
        if in_order {
            return Ok(invocation);
        }

        evaluated.sort_by_key(|(position, _)| *position);
        let lets: Vec<String> = evaluated
            .iter()
            .map(|(position, input)| format!("let {} = {input};", local(*position)))
            .collect();
        Ok(format!("{{ {} {invocation} }}", lets.join(" ")))
    }

    /// The relation literal whose text is `span`, as the runtime's relation of its tuples,
    /// whose attributes are in the order of their names, with the types of the literal's type.
    /// A tuple written as a literal is its values, each stored in the relation as a variable's
    /// value is, and any other tuple is the values of the tuple it is. A literal with no
    /// attributes is a Boolean, held as Booleans are: `true` if it has a tuple, since its tuples
    /// can only be the one with no attributes.
    fn relation_literal(
        &self,
        scope: &Scope,
        span: &Span,
        tuples: &[Expression],
    ) -> Result<String, InternalError> {
        let Some(ty) = self.checked().expression_type(span) else {
            return internal("a relation literal without a type");
        };
        if ty == "Boolean" {
            return Ok((!tuples.is_empty()).to_string());
        }
        let Some(TypeExpression::Relation {
            heading,
            others: None,
            ..
        }) = parse_type(&ty)
        else {
            return internal(format!("a relation literal of type `{ty}`"));
        };
        let mut types: Vec<(String, String)> = heading
            .iter()
            .map(|attribute| (attribute.name.text.clone(), attribute.ty.text()))
            .collect();
        types.sort();

        let tuple_type = tuple_type(types.clone());
        let mut rows = Vec::new();
        for tuple in tuples {
            rows.push(match tuple {
                Expression::Tuple(literal) => self.values(scope, &types, literal)?,
                other => format!(
                    "::detour_runtime::values_of({})",
                    self.argument(scope, other, &tuple_type)?
                ),
            });
        }

        Ok(format!(
            "::detour_runtime::relation(&[{}], ::std::vec![{}])",
            engine_attributes(&types)?,
            rows.join(", ")
        ))
    }

    /// A tuple literal, as the runtime's tuple, whose attributes are in the order of their names,
    /// with the types of their values. Each value is stored in the tuple, as a variable's value
    /// is.
    fn tuple_literal(&self, scope: &Scope, tuple: &TupleLiteral) -> Result<String, InternalError> {
        let mut types: Vec<(String, String)> = Vec::new();
        for attribute in &tuple.attributes {
            let Some(ty) = self.checked().expression_type(&attribute.value.span()) else {
                return internal(format!("`{}` has no type", attribute.name.text));
            };
            types.push((attribute.name.text.clone(), ty));
        }
        types.sort();

        Ok(format!(
            "::detour_runtime::tuple(&[{}], {})",
            engine_attributes(&types)?,
            self.values(scope, &types, tuple)?
        ))
    }

    /// A membership, `tuple in relation` or `value in relation`, as a Rust expression whose value
    /// is whether the relation has the tuple, or a tuple whose only attribute has the value, with
    /// the operands evaluated from left to right. A relation with no attributes, a Boolean, can
    /// only have the tuple with none, which it has if it has a tuple.
    fn membership(&self, scope: &Scope, membership: &Expression) -> Result<String, InternalError> {
        let Expression::Membership {
            element, relation, ..
        } = membership
        else {
            return internal("a membership that isn't one");
        };
        let (Some(element_type), Some(relation_type)) = (
            self.checked().expression_type(&element.span()),
            self.checked().expression_type(&relation.span()),
        ) else {
            return internal("a membership without types");
        };
        if relation_type == "Boolean" {
            return self.argument(scope, relation, "Boolean");
        }

        // A tuple of the relation's tuple type is one of its tuples, and anything else is the
        // value of its only attribute; the checker makes sure one of the two holds.
        let tuple = match parse_type(&element_type) {
            Some(TypeExpression::Tuple { heading, .. }) => {
                let attributes = heading
                    .iter()
                    .map(|attribute| (attribute.name.text.clone(), attribute.ty.text()));
                relation_type == detour_syntax::ast::relation_type(attributes)
            }
            _ => false,
        };
        Ok(if tuple {
            format!(
                "::detour_runtime::is_in({}, {})",
                self.argument(scope, element, &element_type)?,
                self.argument(scope, relation, &relation_type)?
            )
        } else {
            format!(
                "::detour_runtime::is_value_in(::detour_runtime::Value::from({}), {})",
                self.value(scope, element, &element_type)?,
                self.argument(scope, relation, &relation_type)?
            )
        })
    }

    /// An extraction, `tuple.attribute`, as a Rust expression whose value is the attribute's value,
    /// of its own, read from where it is among the tuple's values, which are in the order of its
    /// attributes' names.
    fn extracted(&self, scope: &Scope, extraction: &Expression) -> Result<String, InternalError> {
        let Expression::Extract {
            operand, attribute, ..
        } = extraction
        else {
            return internal("an extraction that isn't one");
        };
        let (Some(ty), Some(tuple_type)) = (
            self.checked().expression_type(&extraction.span()),
            self.checked().expression_type(&operand.span()),
        ) else {
            return internal("an extraction without a type");
        };
        // A tuple's attributes and a value's canonical components are both held in the order of
        // their names. A value's other components are worked out from its canonical ones.
        let parsed = parse_type(&tuple_type);
        let names: Vec<&str> = match (&parsed, self.canonical.get(tuple_type.as_str())) {
            (Some(TypeExpression::Tuple { heading, .. }), _) => {
                let mut names: Vec<&str> = heading.iter().map(|a| a.name.text.as_str()).collect();
                names.sort();
                names
            }
            (_, Some(_)) if self.read_through(&tuple_type, &attribute.text) => {
                self.use_type(&tuple_type);
                let module = match self.file.get() {
                    Source::Program => "self",
                    Source::Prelude => "crate::program",
                };
                return Ok(format!(
                    "{module}::__component_{tuple_type}_{}({})",
                    attribute.text,
                    self.argument(scope, operand, &tuple_type)?
                ));
            }
            (_, Some(canonical)) => canonical.iter().map(String::as_str).collect(),
            _ => return internal(format!("an extraction from `{tuple_type}`")),
        };
        let Some(position) = names.iter().position(|name| *name == attribute.text) else {
            return internal(format!("`{tuple_type}` without `{}`", attribute.text));
        };

        Ok(format!(
            "<{} as ::detour_runtime::FromValue>::from_value(&({}).values()[{position}])",
            rust_type(&ty)?,
            self.argument(scope, operand, &tuple_type)?
        ))
    }

    /// The values of `tuple`'s attributes, whose names and types are `types`, in their order, as
    /// a Rust vector of engine values. They are evaluated in the order they are written, so where
    /// that isn't the order of the attributes' names, they are evaluated first, in a block, into
    /// locals of their own, as a call's arguments are.
    fn values(
        &self,
        scope: &Scope,
        types: &[(String, String)],
        tuple: &TupleLiteral,
    ) -> Result<String, InternalError> {
        let mut evaluated: Vec<(usize, String)> = Vec::new();
        for (name, ty) in types {
            let Some((written, attribute)) = tuple
                .attributes
                .iter()
                .enumerate()
                .find(|(_, a)| a.name.text == *name)
            else {
                return internal(format!("a tuple without `{name}`"));
            };
            evaluated.push((written, self.value(scope, &attribute.value, ty)?));
        }

        let in_order = evaluated.is_sorted_by_key(|(written, _)| *written);
        let local = |written: usize| format!("__value{written}");
        let values: Vec<String> = evaluated
            .iter()
            .map(|(written, value)| {
                let value = if in_order {
                    value.clone()
                } else {
                    local(*written)
                };
                format!("::detour_runtime::Value::from({value})")
            })
            .collect();
        let row = format!("::std::vec![{}]", values.join(", "));
        if in_order {
            return Ok(row);
        }

        evaluated.sort_by_key(|(written, _)| *written);
        let lets: Vec<String> = evaluated
            .iter()
            .map(|(written, value)| format!("let {} = {value};", local(*written)))
            .collect();
        Ok(format!("{{ {} {row} }}", lets.join(" ")))
    }

    /// The place an argument for a `var` or `out` parameter refers to, which the checker
    /// ensures is a variable that may be changed.
    fn place(&self, scope: &Scope, value: &Expression) -> Result<String, InternalError> {
        match value {
            Expression::Name(name) => self.place_of(scope, name),
            _ => internal("only a variable can be passed to be changed"),
        }
    }

    /// The variable `name` as a place that can be changed: a `var` parameter, through its
    /// reference, or a variable the routine owns.
    fn place_of(&self, scope: &Scope, name: &Name) -> Result<String, InternalError> {
        let variable = identifier(&name.text);
        match self.variable(scope, name)?.0 {
            Held::Borrowed => Ok(format!("*{variable}")),
            Held::Owned => Ok(variable),
            Held::Shared | Held::Global | Held::Constant | Held::PreludeConstant => {
                internal(format!("`{}` can't be changed in place", name.text))
            }
        }
    }

    /// How the variable `name` is held, its type, and its keys.
    fn variable<'s>(
        &self,
        scope: &'s Scope,
        name: &Name,
    ) -> Result<&'s Variable<'s>, InternalError> {
        match scope.get(name.text.as_str()) {
            Some(variable) => Ok(variable),
            None => internal(format!("`{}` isn't in scope", name.text)),
        }
    }
}

/// How a routine holds one of its variables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Held {
    /// A `const` parameter: by value if its type is cheap to copy, and otherwise by reference.
    Shared,
    /// A `var` parameter: by mutable reference to the caller's variable.
    Borrowed,
    /// An `out` parameter or a local variable: as a Rust local of the routine's own.
    Owned,
    /// A global variable: in the program's database, which is read by copying.
    Global,
    /// One of the program's global constants: a static of the `program` module.
    Constant,
    /// One of the prelude's constants: a static of the `prelude` module.
    PreludeConstant,
}

/// A copy of the value of the global variable whose Rust name is `variable`.
fn global(variable: &str) -> String {
    format!("self::__read(|__database| __database.{variable}.clone())")
}

/// The variables in scope at some point in a routine, by name: how each is held, and its
/// Detour type.
type Scope<'a> = HashMap<&'a str, Variable<'a>>;

/// A variable in scope: how it is held, its Detour type, and its keys, if it is a local variable
/// whose values are relations, and was declared with some.
type Variable<'a> = (Held, String, &'a [Key]);

/// The keys of a variable declared without any.
const NO_KEYS: &[Key] = &[];

/// The Rust for those of `keys`, the keys of a variable, constant, or component of type `ty`,
/// that need checking, as `&[&["a"], &["b", "c"]]`, if any do. A key that names every attribute
/// holds of every relation, and so does every key of Boolean, the type of the relations with no
/// attributes.
fn keys_to_check(ty: &str, keys: &[Key]) -> Option<String> {
    let degree = match parse_type(ty) {
        Some(TypeExpression::Relation { heading, .. }) => heading.len(),
        _ => 0,
    };
    let checked: Vec<String> = keys
        .iter()
        .filter(|key| key.attributes.len() < degree)
        .map(|key| {
            let attributes: Vec<String> = key
                .attributes
                .iter()
                .map(|attribute| format!("{:?}", attribute.text))
                .collect();
            format!("&[{}]", attributes.join(", "))
        })
        .collect();
    if checked.is_empty() {
        None
    } else {
        Some(format!("&[{}]", checked.join(", ")))
    }
}

/// `value`, the Rust for a value of type `ty` given to the variable or constant called `name`,
/// whose keys are `keys`, checking those that need it.
fn keyed(value: String, name: &str, ty: &str, keys: &[Key]) -> String {
    match keys_to_check(ty, keys) {
        Some(keys) => format!("::detour_runtime::keyed({value}, {name:?}, {keys})"),
        None => value,
    }
}

/// A join being planned, with operands that wait for what it gives them (see
/// [`Generator::joined`]).
#[derive(Default)]
struct Plan<'e> {
    /// The join of the operands evaluated so far, with those that waited applied, if any.
    joined: Option<Joined>,
    /// Its attributes, with their types.
    heading: BTreeMap<String, String>,
    /// The operands that wait for what it doesn't have yet.
    waiting: Vec<&'e Expression>,
}

/// The Rust for the relation `plan` has joined, where nothing is left waiting.
fn finished(plan: Plan) -> Result<String, InternalError> {
    Ok(completely(plan)?.owned())
}

/// The relation `plan` has joined, where nothing is left waiting.
fn completely(plan: Plan) -> Result<Joined, InternalError> {
    if !plan.waiting.is_empty() {
        return internal("an operand that nothing gives what it needs");
    }
    match plan.joined {
        Some(joined) => Ok(joined),
        None => internal("a join with nothing in it"),
    }
}

/// Which tuples an `or`, an `xor`, or a union keeps of its operands'.
#[derive(Clone, Copy)]
enum Kept {
    /// Every one: `or` and `union`.
    Any,
    /// Every one, where no two operands have one in common, as they must not: `d_union`.
    Disjoint,
    /// Those that an odd number of the operands have: `xor` and `xunion`.
    Odd,
}

/// What `expression` keeps of its operands, and the operands, if it is an `or`, an `xor`, or a
/// union.
fn branches(expression: &Expression) -> Option<(Kept, Vec<&Expression>)> {
    let kept = |operator: BinaryOperator| match operator {
        BinaryOperator::Xor => Kept::Odd,
        _ => Kept::Any,
    };
    match expression {
        Expression::Binary {
            operator: operator @ (BinaryOperator::Or | BinaryOperator::Xor),
            left,
            right,
            ..
        } => Some((kept(*operator), vec![&**left, &**right])),
        Expression::Nary {
            operator: operator @ (BinaryOperator::Or | BinaryOperator::Xor),
            operands,
            ..
        } => Some((kept(*operator), operands.iter().collect())),
        Expression::Combination {
            operator, operands, ..
        } if operator.is_union() => {
            let kept = match operator {
                Combiner::DisjointUnion => Kept::Disjoint,
                Combiner::ExclusiveUnion => Kept::Odd,
                _ => Kept::Any,
            };
            Some((kept, operands.iter().collect()))
        }
        _ => None,
    }
}

/// What an expression is to the planning of joins (see [`Generator::joined`]).
enum Shape<'e> {
    /// A function used as a value, `not`, `implies`, `or`, or `xor` of relations with
    /// attributes, or a union, which waits for what the join around it gives it.
    Waits,
    /// `and` between two operands with attributes, which joins them.
    And(&'e Expression, &'e Expression),
    /// `and` of a list of operands with attributes, or `join`, `times`, or `intersect`.
    Joins(&'e [Expression]),
    /// `compose`, whose operands are a group of their own.
    Compose(&'e [Expression]),
    /// Anything else, which is evaluated on its own.
    Alone,
}

/// A relation, as Rust that gives it.
enum Joined {
    /// A reference to it.
    Borrowed(String),
    /// The relation itself.
    Owned(String),
}

impl Joined {
    /// The Rust for a reference to the relation.
    fn reference(&self) -> String {
        match self {
            Joined::Borrowed(rust) => rust.clone(),
            Joined::Owned(rust) => format!("&{rust}"),
        }
    }

    /// The Rust for the relation itself.
    fn owned(&self) -> String {
        match self {
            Joined::Borrowed(rust) => format!("({rust}).clone()"),
            Joined::Owned(rust) => rust.clone(),
        }
    }
}

/// The attributes of the relation type `ty`, with their types: none for a Boolean, or a type
/// that isn't a relation type.
fn attributes_of(ty: &str) -> BTreeMap<String, String> {
    match parse_type(ty) {
        Some(TypeExpression::Relation {
            heading,
            others: None,
            ..
        }) => heading
            .iter()
            .map(|attribute| (attribute.name.text.clone(), attribute.ty.text()))
            .collect(),
        _ => BTreeMap::new(),
    }
}

/// The Rust `let`s that give the attributes `reads` of the tuple `__tuple` the names of the
/// attributes, where `__at` says where in it each is, in their order. Each is held as a `const`
/// parameter is, by value if its type is cheap to copy, and otherwise by reference. The readers
/// give a reference to the value, but for an Integer, which they give as one of its own.
fn tuple_bindings(reads: &[(String, String)]) -> Vec<String> {
    reads
        .iter()
        .enumerate()
        .map(|(i, (name, ty))| {
            let (read, held) = match ty.as_str() {
                "Integer" => ("integer", "&"),
                "Text" => ("text", ""),
                "Binary" => ("binary", ""),
                "Boolean" => ("boolean", "*"),
                "Approximate" => ("approximate", "*"),
                ephemeral if EPHEMERAL.contains(&ephemeral) => ("ephemeral", ""),
                procedure if procedure.starts_with("Procedure {") => ("procedure", ""),
                tuple if tuple.starts_with("Tuple {") => ("tuple", ""),
                relation if relation.starts_with("Relation {") => ("relation", ""),
                _ => ("defined", ""),
            };
            format!(
                "let {} = {held}::detour_runtime::attribute::{read}(&__tuple[__at[{i}]]);",
                identifier(name)
            )
        })
        .collect()
}

/// An operator's heading as the [`BUILTINS`] table writes it: its name, then its parameters in
/// declaration order, as [`attribute`] writes them.
fn heading(operator: &Operator) -> String {
    let parameters: Vec<String> = operator.parameters.iter().map(attribute).collect();

    format!("{}{{{}}}", operator.name.text, parameters.join(", "))
}

/// A parameter as the tables write it: its mode unless `const`, its name, and its type.
fn attribute(parameter: &Parameter) -> String {
    let mode = match parameter.mode {
        Mode::Const => "",
        Mode::Var => "var ",
        Mode::Out => "out ",
    };

    format!("{mode}{}: {}", parameter.name.text, parameter.ty.text())
}

/// The field of what the runtime supplies behind the attribute `name` of the `program` heading.
fn supplied(name: &str) -> Result<&'static str, InternalError> {
    match SUPPLIED.iter().find(|(supplied, _)| *supplied == name) {
        Some((_, field)) => Ok(field),
        None => internal(format!("the runtime doesn't supply `{name}`")),
    }
}

/// Whether passing `value` as a `const` argument of a type that isn't cheap to copy would lend
/// one of the variables named in `variables`: a variable is lent, and so is either branch of an
/// `if` expression. Any other value is computed afresh.
fn lends(value: &Expression, variables: &[&str]) -> bool {
    match value {
        Expression::Name(name) => variables.contains(&name.text.as_str()),
        Expression::If {
            then, otherwise, ..
        } => lends(then, variables) || lends(otherwise, variables),
        _ => false,
    }
}

/// The value of `-operand`, where `operand` is an integer literal whose negation fits in a
/// machine word.
fn negative_literal(operand: &Expression) -> Option<i64> {
    match operand {
        Expression::Integer { digits, .. } => format!("-{digits}").parse::<i64>().ok(),
        _ => None,
    }
}

/// A literal as a Rust value.
fn literal(literal: &Expression) -> Result<String, InternalError> {
    match literal {
        Expression::Text { value, .. } => Ok(format!("::detour_runtime::Text::literal({value:?})")),
        // A Binary is made once, the first time its literal is evaluated, in a static of its own
        // in a block of its own, and shared after that.
        Expression::BinaryLiteral { bytes, .. } => {
            let bytes: Vec<String> = bytes.iter().map(|byte| format!("{byte:#04x}")).collect();
            Ok(format!(
                "{{ static LITERAL: ::std::sync::LazyLock<::detour_runtime::Binary> = \
                 ::std::sync::LazyLock::new(|| ::detour_runtime::Binary::from(::std::vec![{}])); \
                 (*LITERAL).clone() }}",
                bytes.join(", ")
            ))
        }
        // An Integer that fits in a machine word is made from one, and a larger one from its
        // digits, which the checker has read.
        Expression::Integer { digits, .. } => Ok(match digits.parse::<i64>() {
            Ok(value) => format!("::detour_runtime::Integer::from({value}_i64)"),
            Err(_) => format!("::detour_runtime::integer({digits:?})"),
        }),
        Expression::Approximate { digits, .. } => match digits.parse::<f64>() {
            // Written as Rust reads it back: the shortest digits that give the same number.
            Ok(value) if value.is_finite() => Ok(format!(
                "::detour_runtime::Approximate::literal({value:e}_f64)"
            )),
            _ => internal(format!("`{digits}` isn't a finite Approximate")),
        },
        Expression::Boolean { value, .. } => Ok(value.to_string()),
        _ => internal("not a literal"),
    }
}

/// How a built-in operator is written in Rust.
fn builtin(operator: &Operator) -> Result<Builtin, InternalError> {
    let heading = heading(operator);
    match BUILTINS.iter().find(|(h, _)| *h == heading) {
        Some((_, written)) => Ok(*written),
        None => internal(format!("the runtime has no `{heading}`")),
    }
}

/// The Rust type that represents a Detour type. Only the prelude declares types so far, and every
/// relation type, one with `...` in its heading included, is the engine's relation.
fn rust_type(name: &str) -> Result<String, InternalError> {
    if name.starts_with("Relation {") {
        return Ok("::detour_runtime::Relation".to_owned());
    }
    if EPHEMERAL.contains(&name) {
        return Ok("::detour_runtime::Ephemeral".to_owned());
    }
    if name.starts_with("Procedure {") {
        return Ok("::detour_runtime::Procedure".to_owned());
    }
    if name.starts_with("Tuple {") {
        return Ok("::detour_runtime::TupleValue".to_owned());
    }
    match name {
        "Boolean" => Ok("::core::primitive::bool".to_owned()),
        "Integer" => Ok("::detour_runtime::Integer".to_owned()),
        "Text" => Ok("::detour_runtime::Text".to_owned()),
        "Approximate" => Ok("::detour_runtime::Approximate".to_owned()),
        "Binary" => Ok("::detour_runtime::Binary".to_owned()),
        _ if is_defined(name) => Ok("::detour_runtime::DefinedValue".to_owned()),
        _ => internal(format!("no Rust type for `{name}`")),
    }
}

/// Whether the type called `name`, by its canonical text, is one with a definition. The checker
/// makes sure every type named is declared, and only the prelude declares types without
/// definitions, which are built in: so a name that isn't a built-in type's is one with a
/// definition. A test makes sure every built-in type of the prelude is among [`SCALARS`] and
/// [`EPHEMERAL`].
fn is_defined(name: &str) -> bool {
    !name.contains([' ', '{']) && !SCALARS.contains(&name) && !EPHEMERAL.contains(&name)
}

/// The engine's type for an attribute of a relation, by its canonical text: a built-in type, or
/// a relation type, built from its heading when the program runs. The text is Detour, so it is
/// parsed back into the type it is.
fn engine_type(name: &str) -> Result<String, InternalError> {
    let scalar = match name {
        "Boolean" => "Boolean",
        "Integer" => "Integer",
        "Text" => "Text",
        "Approximate" => "Approximate",
        "Binary" => "Binary",
        _ if EPHEMERAL.contains(&name) => "Ephemeral",
        _ if name.starts_with("Procedure {") => "Procedure",
        _ => {
            let (form, heading) = match parse_type(name) {
                Some(TypeExpression::Relation {
                    heading,
                    others: None,
                    ..
                }) => ("Relation", heading),
                Some(TypeExpression::Tuple { heading, .. }) => ("Tuple", heading),
                _ if is_defined(name) => {
                    return Ok(format!(
                        "::detour_runtime::Type::Defined(::std::sync::Arc::from(\"{name}\"))"
                    ));
                }
                _ => return internal(format!("no attribute type for `{name}`")),
            };
            let attributes: Vec<(String, String)> = heading
                .iter()
                .map(|attribute| (attribute.name.text.clone(), attribute.ty.text()))
                .collect();
            return Ok(format!(
                "::detour_runtime::Type::{form}(::detour_runtime::heading(&[{}]))",
                engine_attributes(&attributes)?
            ));
        }
    };

    Ok(format!("::detour_runtime::Type::{scalar}"))
}

/// The relation of the relation type `ty` with no tuples.
fn empty_relation(ty: &str) -> Result<String, InternalError> {
    let Some(TypeExpression::Relation {
        heading,
        others: None,
        ..
    }) = parse_type(ty)
    else {
        return internal(format!("`{ty}` isn't a relation type with attributes"));
    };
    let attributes: Vec<(String, String)> = heading
        .iter()
        .map(|attribute| (attribute.name.text.clone(), attribute.ty.text()))
        .collect();

    Ok(format!(
        "::detour_runtime::relation(&[{}], ::std::vec::Vec::new())",
        engine_attributes(&attributes)?
    ))
}

/// The attributes of a heading, with their names and types, as the runtime's functions that make
/// relations, tuples, and headings take them: `("name", type), ...`, with each type the
/// engine's.
fn engine_attributes(attributes: &[(String, String)]) -> Result<String, InternalError> {
    let mut written = Vec::new();
    for (name, ty) in attributes {
        written.push(format!("({name:?}, {})", engine_type(ty)?));
    }
    Ok(written.join(", "))
}

/// Whether values of a Detour type are cheap enough to copy that they are passed by value.
fn is_copy(name: &str) -> bool {
    matches!(name, "Boolean" | "Approximate") || EPHEMERAL.contains(&name)
}

/// The Rust names of `operators`, all of one file, by where their names are. Each keeps its
/// Detour name, unless several share it: overloads become `__show_1`, `__show_2`, and so on, in
/// the order they are declared.
/// A selector of a type with possible representations: as an operator, a function named after
/// the type, whose parameters are the components of a possible representation, its Rust name,
/// the constraint of that representation, if it has one, and the keys of its components, by
/// their positions, which it checks, and the file that declares the type.
struct Selector {
    operator: Operator,
    name: String,
    constraint: Option<Expression>,
    keys: Vec<Vec<Key>>,
    source: Source,
}

/// The selectors of the types the prelude and the program, `files`, declare with possible
/// representations: one for each of a type's possible representations, its own and its
/// supertypes'. A type with one has one, named after it; one with several, one for each,
/// numbered.
fn selectors(files: &[&File; 2]) -> Vec<Selector> {
    files
        .iter()
        .zip([Source::Prelude, Source::Program])
        .flat_map(|(file, source)| {
            file.items.iter().filter_map(move |item| match item {
                Item::Type(ty) => Some((&ty.name, source)),
                _ => None,
            })
        })
        .flat_map(|(name, source)| {
            let representations = representations(files, &name.text);
            let several = representations.len() > 1;
            representations
                .into_iter()
                .enumerate()
                .map(move |(i, (_, representation))| Selector {
                    operator: Operator {
                        kind: OperatorKind::Function,
                        name: name.clone(),
                        parameters: representation
                            .components
                            .iter()
                            .map(|component| Parameter {
                                mode: Mode::Const,
                                name: component.name.clone(),
                                ty: component.ty.clone(),
                                keys: Vec::new(),
                                span: component.span.clone(),
                            })
                            .collect(),
                        result: Some(TypeExpression::Named(name.clone())),
                        body: None,
                        span: representation.span.clone(),
                    },
                    name: if several {
                        format!("__select_{}_{}", name.text, i + 1)
                    } else {
                        format!("__select_{}", name.text)
                    },
                    constraint: representation.constraint.clone(),
                    keys: representation
                        .components
                        .iter()
                        .map(|component| component.keys.clone())
                        .collect(),
                    source,
                })
        })
        .collect()
}

/// The operations from `expression` down to where it names `name`, each with the position of its
/// operand on the way, outermost first, if `name` is reached through nothing but operations.
fn path_to<'e>(expression: &'e Expression, name: &str) -> Option<Vec<(&'e Expression, usize)>> {
    match expression {
        Expression::Name(named) if named.text == name => Some(Vec::new()),
        Expression::Binary { left, right, .. } => {
            [left, right]
                .into_iter()
                .enumerate()
                .find_map(|(position, operand)| {
                    let mut path = path_to(operand, name)?;
                    path.insert(0, (expression, position));
                    Some(path)
                })
        }
        Expression::Unary { operand, .. } => {
            let mut path = path_to(operand, name)?;
            path.insert(0, (expression, 0));
            Some(path)
        }
        _ => None,
    }
}

/// The engine's type for one of the prelude's scalar types an operator's relconst takes, by name.
fn engine_scalar(name: &str) -> Result<detour_algebra::Type, InternalError> {
    use detour_algebra::Type;
    match name {
        "Boolean" => Ok(Type::Boolean),
        "Integer" => Ok(Type::Integer),
        "Text" => Ok(Type::Text),
        "Approximate" => Ok(Type::Approximate),
        "Binary" => Ok(Type::Binary),
        _ => internal(format!("no relconst takes `{name}`")),
    }
}

/// The components of a value known so far, as it is worked out, by name, each with whether it
/// is held by reference, as a parameter that isn't cheap to copy is, rather than owned.
type Known = BTreeMap<String, bool>;

/// The Rust for the component `name`, of type `ty`, as an engine value, with its name, as the
/// value a selector makes is made of: copied if it is cheap to copy, and cloned otherwise.
fn component_value(name: &str, ty: &str) -> String {
    let variable = identifier(name);
    let value = if is_copy(ty) {
        variable
    } else {
        format!("{variable}.clone()")
    };
    format!("(\"{name}\", ::detour_runtime::Value::from({value}))")
}

fn rust_names<'c>(
    operators: impl Iterator<Item = &'c Operator> + Clone,
) -> HashMap<usize, (&'c Operator, String)> {
    let mut sharing: HashMap<&str, usize> = HashMap::new();
    for operator in operators.clone() {
        *sharing.entry(operator.name.text.as_str()).or_default() += 1;
    }
    let mut seen: HashMap<&str, usize> = HashMap::new();
    operators
        .map(|operator| {
            let name = operator.name.text.as_str();
            let rust = if sharing[name] == 1 {
                identifier(name)
            } else {
                let nth = seen.entry(name).or_default();
                *nth += 1;
                format!("__{name}_{nth}")
            };
            (operator.name.span.start, (operator, rust))
        })
        .collect()
}

/// A Detour name as a Rust identifier.
fn identifier(name: &str) -> String {
    if NOT_RAW.contains(&name) {
        format!("__{name}")
    } else if RUST_KEYWORDS.contains(&name) {
        format!("r#{name}")
    } else {
        name.to_owned()
    }
}

#[cfg(test)]
mod tests {
    use detour_check::{PRELUDE, check, check_prelude, check_with};

    use super::*;

    /// Asserts that `rust` contains `needle`, showing both where it doesn't.
    #[track_caller]
    fn contains(rust: &str, needle: &str) {
        assert!(
            rust.contains(needle),
            "the generated Rust doesn't contain\n{needle}\n\nIt is:\n{rust}"
        );
    }

    /// The Rust generated from `src`, which must have no problems. A program that calls `print`
    /// is given its declaration, a procedure with one Text parameter that does nothing, which
    /// tests pass Texts to.
    fn generated(src: &str) -> String {
        let src = if src.contains("call print{") {
            format!("{src}\nprocedure print{{line: Text}} [ ];")
        } else {
            src.to_owned()
        };
        let checked = check(&src);
        assert_eq!(checked.diagnostics, [], "{src}");
        generate(&checked, &check_prelude(PRELUDE), "test.detour").unwrap()
    }

    /// The Rust generated from `src`, checked against `prelude`, both of which must have no
    /// problems.
    fn generated_with(prelude: &str, src: &str) -> String {
        let checked = check_with(prelude, src);
        assert_eq!(checked.diagnostics, [], "{src}");
        let own = check_prelude(prelude);
        assert_eq!(own.diagnostics, [], "{prelude}");
        generate(&checked, &own, "test.detour").unwrap()
    }

    /// Prelude routines with bodies, beyond the prelude's own: one that calls another, and two
    /// procedures, one of which calls a procedure value.
    const ROUTINES: &str = "
        function has_any{relation: Relation {...}} -> Boolean [ exists{relation} ];
        procedure greet{stream: WriteStream, name: Text} [ call write_line{stream, line: name}; ];
        procedure twice{action: Procedure {}} [ call action{}; call action{}; ];";

    #[test]
    fn hello_world() {
        let src = include_str!("../../../examples/hello.detour");
        assert_eq!(
            generate(&check(src), &check_prelude(PRELUDE), "hello.detour").unwrap(),
            r#"// Generated by the Detour compiler from hello.detour. Don't edit it: change the Detour
// source instead.

#![allow(dead_code, non_camel_case_types, non_snake_case, uncommon_codepoints)]
#![allow(unreachable_code, unused_assignments, unused_labels, unused_mut, unused_parens)]
#![allow(unused_variables)]

fn main() -> ::std::process::ExitCode {
    ::detour_runtime::run(|supplied| program::__program(supplied.output))
}

/// The program's routines.
mod program {
    pub(super) fn __program(output: ::detour_runtime::Ephemeral) {
        ::detour_runtime::write_line(output, &::detour_runtime::Text::literal("Hello, world!"));
    }
}
"#
        );
    }

    #[test]
    fn the_program_gets_what_it_asks_for() {
        let rust = generated(
            "program {var exit_code} [ call keep{var exit_code}; ];
             procedure keep{var code: ExitCode} [ ];",
        );
        contains(
            &rust,
            "::detour_runtime::run(|supplied| program::__program(&mut supplied.exit_code))",
        );
        contains(
            &rust,
            "fn __program(exit_code: &mut ::detour_runtime::DefinedValue) {\n        \
             self::keep(&mut *exit_code);",
        );
    }

    #[test]
    fn an_alias_is_written_as_the_type_it_stands_for() {
        let rust = generated(
            "type alias Flag = Boolean;
             type alias Pets = Relation {name: Text};
             function both{f: Flag, pets: Pets} -> Flag [ f ];
             program {} [ var x := both{f: true, pets: Relation{ {name: \"Rex\"} }}; ];",
        );
        contains(
            &rust,
            "fn both(f: ::core::primitive::bool, pets: &::detour_runtime::Relation) -> \
             ::core::primitive::bool",
        );
    }

    #[test]
    fn a_parameter_without_a_type_is_given_the_preludes() {
        let rust = generated("program {var exit_code, output} [ ];");
        contains(
            &rust,
            "::detour_runtime::run(|supplied| program::__program(&mut supplied.exit_code, \
             supplied.output))",
        );
        contains(
            &rust,
            "fn __program(exit_code: &mut ::detour_runtime::DefinedValue, \
             output: ::detour_runtime::Ephemeral)",
        );
    }

    #[test]
    fn the_runtime_has_everything_the_prelude_declares() {
        let prelude = detour_syntax::parser::parse(PRELUDE).file;
        for item in &prelude.items {
            match item {
                // One with a body is Detour, and so not built in.
                Item::Operator(operator) => {
                    assert_eq!(
                        builtin(operator).is_ok(),
                        operator.body.is_none(),
                        "{}",
                        heading(operator)
                    );
                }
                Item::Program(program) => {
                    for parameter in &program.parameters {
                        assert!(parameter.ty.is_some(), "{}", parameter.name.text);
                        assert!(
                            supplied(&parameter.name.text).is_ok(),
                            "{}",
                            parameter.name.text
                        );
                    }
                }
                Item::Type(ty) => assert!(
                    ty.definition.is_some()
                        || SCALARS.contains(&ty.name.text.as_str())
                        || EPHEMERAL.contains(&ty.name.text.as_str()),
                    "{}",
                    ty.name.text
                ),
                Item::Global(global) => panic!("the prelude declares `{}`", global.name.text),
                // A constant and an implementation are Detour, and need nothing of the runtime.
                Item::Constant(_) | Item::Implementation(_) => {}
                // An alias needs nothing of its own: it is the type it stands for.
                Item::Alias(_) => {}
            }
        }
        for (heading, _) in LISTS {
            assert!(BUILTINS.iter().any(|(h, _)| h == heading), "{heading}");
        }
    }

    #[test]
    fn assignments() {
        let rust = generated(
            r#"procedure go{var n: Integer} [ n := 3; ]; program {} [];
               procedure p{n: Integer, var m: Integer, line: Text, var v: Text, out t: Text} [
                   m := n;
                   m := m;
                   t := "x";
                   t := line;
                   v := t;
                   t := v;
               ];"#,
        );
        contains(&rust, "*n = ::detour_runtime::Integer::from(3_i64);");
        contains(
            &rust,
            "        *m = n.clone();\n        \
             *m = m.clone();\n        \
             t = ::detour_runtime::Text::literal(\"x\");\n        \
             t = line.clone();\n        \
             *v = t;\n        \
             t = v.clone();\n        \
             t\n",
        );
    }

    #[test]
    fn local_variables() {
        let rust = generated(
            r#"program {} [
                   var a: Text;
                   var b: Text := "x";
                   var c := b;
                   call print{c};
                   a := c;
                   var n := 1;
                   var m := n;
                   call print{a};
               ];"#,
        );
        contains(
            &rust,
            "fn __program() {\n        \
             let mut a: ::detour_runtime::Text;\n        \
             let mut b: ::detour_runtime::Text = ::detour_runtime::Text::literal(\"x\");\n        \
             let mut c: ::detour_runtime::Text = b;\n        \
             self::print(&c);\n        \
             a = c;\n        \
             let mut n: ::detour_runtime::Integer = \
             ::detour_runtime::Integer::from(1_i64);\n        \
             let mut m: ::detour_runtime::Integer = n;\n        \
             self::print(&a);\n    }",
        );
    }

    #[test]
    fn operations() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   var a := 1 + 2 * 3;
                   var b := -a div +2 mod (a - -9223372036854775808);
                   var t := "x" || "y";
                   call print{t || "z"};
                   n := -b;
               ]; program {} [];"#,
        );
        contains(
            &rust,
            "let mut a: ::detour_runtime::Integer = ::detour_runtime::add(\
             &::detour_runtime::Integer::from(1_i64), &::detour_runtime::multiply(\
             &::detour_runtime::Integer::from(2_i64), &::detour_runtime::Integer::from(3_i64)));",
        );
        contains(
            &rust,
            "let mut b: ::detour_runtime::Integer = ::detour_runtime::modulo(\
             &::detour_runtime::divide(&::detour_runtime::negate(&a), \
             &::detour_runtime::identity(&::detour_runtime::Integer::from(2_i64))), \
             &::detour_runtime::subtract(&a, \
             &::detour_runtime::Integer::from(-9223372036854775808_i64)));",
        );
        contains(
            &rust,
            "let mut t: ::detour_runtime::Text = ::detour_runtime::concatenate(\
             &::detour_runtime::Text::literal(\"x\"), &::detour_runtime::Text::literal(\"y\"));",
        );
        contains(
            &rust,
            "self::print(&::detour_runtime::concatenate(&t, \
             &::detour_runtime::Text::literal(\"z\")));",
        );
        contains(&rust, "*n = ::detour_runtime::negate(&b);");
    }

    #[test]
    fn lists_of_operands() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   const a = 4;
                   const x = 1e16;
                   n := +{a, 2, a} - *{a, 2};
                   const y = +{x, 1e0, 1e0} * *{x, 2e0};
               ]; program {} [];"#,
        );
        // The operands are evaluated first, in order, and borrowed where they can be.
        contains(
            &rust,
            "*n = ::detour_runtime::subtract(&{ let __operand0 = &a; \
             let __operand1 = &::detour_runtime::Integer::from(2_i64); let __operand2 = &a; \
             ::detour_runtime::add(&::detour_runtime::add(__operand0, __operand1), __operand2) }, \
             &{ let __operand0 = &a; let __operand1 = &::detour_runtime::Integer::from(2_i64); \
             ::detour_runtime::multiply(__operand0, __operand1) });",
        );
        // A list of Approximates is summed, or multiplied, all at once, and rounded once.
        contains(
            &rust,
            "::detour_runtime::approximate::multiply({ let __operand0 = x; \
             let __operand1 = ::detour_runtime::Approximate::literal(1e0_f64); \
             let __operand2 = ::detour_runtime::Approximate::literal(1e0_f64); \
             ::detour_runtime::approximate::sum(&[__operand0, __operand1, __operand2]) }, \
             { let __operand0 = x; let __operand1 = ::detour_runtime::Approximate::literal(2e0_f64); \
             ::detour_runtime::approximate::product(&[__operand0, __operand1]) })",
        );
    }

    #[test]
    fn booleans() {
        let rust = generated(
            r#"program {} [
                   var n := 2;
                   var t := "a";
                   var b := n < 3 and not (t = "b") or false;
                   const c = b <> true;
                   const d = c implies n = 2;
               ];"#,
        );
        contains(
            &rust,
            "let d: ::core::primitive::bool = (!c || \
             (&n == &::detour_runtime::Integer::from(2_i64)));",
        );
        contains(
            &rust,
            "let mut b: ::core::primitive::bool = \
             (((&n < &::detour_runtime::Integer::from(3_i64)) && \
             (!(&t == &::detour_runtime::Text::literal(\"b\")))) || false);",
        );
        contains(&rust, "let c: ::core::primitive::bool = (b != true);");
    }

    #[test]
    fn if_expressions() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   var t := "a";
                   n := if t = "a" then 1 else 2;
                   var u := if n > 1 then t else "b";
                   call print{if n = 1 then u else if true then u || "!" else "c"};
               ]; program {} [];"#,
        );
        contains(
            &rust,
            "*n = (if (&t == &::detour_runtime::Text::literal(\"a\")) { \
             ::detour_runtime::Integer::from(1_i64) } else { \
             ::detour_runtime::Integer::from(2_i64) });",
        );
        contains(
            &rust,
            "let mut u: ::detour_runtime::Text = \
             (if (&*n > &::detour_runtime::Integer::from(1_i64)) \
             { t } else { \
             ::detour_runtime::Text::literal(\"b\") });",
        );
        contains(
            &rust,
            "        let mut __t0;\n        let mut __t1;\n        self::print(\
             (if (&*n == &::detour_runtime::Integer::from(1_i64)) { &u } else { \
             (if true { __t0 = \
             ::detour_runtime::concatenate(&u, &::detour_runtime::Text::literal(\"!\")); &__t0 } \
             else { __t1 = ::detour_runtime::Text::literal(\"c\"); &__t1 }) }));",
        );
    }

    #[test]
    fn if_statements() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   var t: Text;
                   if n = 0 then [
                       t := "zero";
                   ] else if n < 0 then [
                       var negative := "negative";
                       t := negative;
                   ] else [
                       t := "positive";
                       if true then [ ];
                   ];
                   call print{t};
               ]; program {} [];"#,
        );
        contains(&rust,
            "        if (&*n == &::detour_runtime::Integer::from(0_i64)) {
            t = ::detour_runtime::Text::literal(\"zero\");
        } else if (&*n < &::detour_runtime::Integer::from(0_i64)) {
            let mut negative: ::detour_runtime::Text = ::detour_runtime::Text::literal(\"negative\");
            t = negative;
        } else {
            t = ::detour_runtime::Text::literal(\"positive\");
            if true {
            }
        }
        self::print(&t);"
        );
    }

    #[test]
    fn loops() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   while n < 3 loop [
                       n := n + 1;
                       if n = 2 then [ continue; ];
                       loop [
                           if true then [ break; ];
                           continue;
                       ] while false;
                   ];
               ]; program {} [];"#,
        );
        contains(
            &rust,
            "        '__loop0: while (&*n < &::detour_runtime::Integer::from(3_i64)) {
            *n = ::detour_runtime::add(&*n, \
                &::detour_runtime::Integer::from(1_i64));
            if (&*n == &::detour_runtime::Integer::from(2_i64)) {
                continue '__loop0;
            }
            '__loop1: loop {
                '__body1: {
                    if true {
                        break '__loop1;
                    }
                    break '__body1;
                }
                if !(false) {
                    break '__loop1;
                }
            }
        }",
        );
    }

    #[test]
    fn a_procedure_value_is_its_procedure_and_its_bound_arguments() {
        let rust = generated(
            r#"program {output} [
                   const greet = say{stream: output, greeting: "Hi"};
                   call greet{name: "Bo"};
               ];
               procedure say{stream: WriteStream, greeting: Text, name: Text} [ ];"#,
        );
        contains(
            &rust,
            "let greet: ::detour_runtime::Procedure = ::detour_runtime::Procedure::new(0, \
             ::std::vec![(\"stream\", ::detour_runtime::Value::from(output)), \
             (\"greeting\", ::detour_runtime::Value::from(\
             ::detour_runtime::Text::literal(\"Hi\")))]);",
        );
        contains(
            &rust,
            "self::__call(&greet, ::std::vec![(\"name\", ::detour_runtime::Value::from(\
             ::detour_runtime::Text::literal(\"Bo\")))]);",
        );
        contains(
            &rust,
            "0 => self::say(<::detour_runtime::Ephemeral as ::detour_runtime::FromValue>::\
             from_value(&argument(\"stream\")), &<::detour_runtime::Text as \
             ::detour_runtime::FromValue>::from_value(&argument(\"greeting\")), \
             &<::detour_runtime::Text as ::detour_runtime::FromValue>::from_value(\
             &argument(\"name\"))),",
        );
    }

    #[test]
    fn a_tuple_is_the_runtimes_tuple_of_its_values() {
        let rust = generated(
            r#"program {} [
                   const p = {y: "up", x: 1};
                   const r = Relation{ {at: p} };
                   var same := p = {x: 1, y: "up"};
                   call take{t: p};
               ];
               procedure take{t: Tuple {x: Integer, y: Text}} [ ];"#,
        );
        // Its values are evaluated in the order they are written.
        contains(
            &rust,
            "let p: ::detour_runtime::TupleValue = ::detour_runtime::tuple(&[(\"x\", \
             ::detour_runtime::Type::Integer), (\"y\", ::detour_runtime::Type::Text)], \
             { let __value0 = ::detour_runtime::Text::literal(\"up\"); \
             let __value1 = ::detour_runtime::Integer::from(1_i64); \
             ::std::vec![::detour_runtime::Value::from(__value1), \
             ::detour_runtime::Value::from(__value0)] });",
        );
        contains(
            &rust,
            "::detour_runtime::relation(&[(\"at\", ::detour_runtime::Type::Tuple(\
             ::detour_runtime::heading(&[(\"x\", ::detour_runtime::Type::Integer), \
             (\"y\", ::detour_runtime::Type::Text)])))], \
             ::std::vec![::std::vec![::detour_runtime::Value::from(p.clone())]]);",
        );
        contains(&rust, "(&p == &::detour_runtime::tuple(");
        contains(&rust, "fn take(t: &::detour_runtime::TupleValue)");

        // An attribute is read from where it is among the tuple's values, in its name's order.
        let rust = generated("program {} [ const p = {b: \"x\", a: 1}; const n = p.a; ];");
        contains(
            &rust,
            "let n: ::detour_runtime::Integer = <::detour_runtime::Integer as \
             ::detour_runtime::FromValue>::from_value(&(&p).values()[0]);",
        );

        // `in` asks the runtime, but of a Boolean, which can only have the tuple with no
        // attributes, it is the Boolean.
        let rust = generated(
            "program {} [ const r = Relation{ {a: 1} }; var x := {a: 1} in r; var y := {} in x; ];",
        );
        contains(
            &rust,
            "let mut x: ::core::primitive::bool = ::detour_runtime::is_in(\
             &::detour_runtime::tuple(&[(\"a\", ::detour_runtime::Type::Integer)], \
             ::std::vec![::detour_runtime::Value::from(::detour_runtime::Integer::from(1_i64))]), \
             &r);",
        );
        contains(&rust, "let mut y: ::core::primitive::bool = x;");
        let rust = generated("program {} [ const r = Relation{ {a: 1} }; var x := 1 in r; ];");
        contains(
            &rust,
            "::detour_runtime::is_value_in(::detour_runtime::Value::from(\
             ::detour_runtime::Integer::from(1_i64)), &r)",
        );

        // `wrap` and `unwrap` are the runtime's.
        let rust = generated(
            "program {} [ const r = Relation{ {a: 1, b: 2} } wrap {a, b} as t unwrap t; ];",
        );
        contains(
            &rust,
            "::detour_runtime::unwrap(&::detour_runtime::wrap(&::detour_runtime::relation(",
        );
        contains(&rust, "&[\"a\", \"b\"], \"t\"), \"t\")");

        // A relation literal's tuple that isn't a literal gives the relation its values.
        let rust = generated("program {} [ const p = {a: 1}; const r = Relation{p, {a: 2}}; ];");
        contains(
            &rust,
            "::detour_runtime::relation(&[(\"a\", ::detour_runtime::Type::Integer)], \
             ::std::vec![::detour_runtime::values_of(&p), \
             ::std::vec![::detour_runtime::Value::from(::detour_runtime::Integer::from(2_i64))]]);",
        );
    }

    #[test]
    fn a_selector_checks_its_constraints_before_it_gives_the_value() {
        let rust = generated(
            "type Length {\n    {value: Approximate}\n        constraint value >= 0e0,\n};\n\
             program {} [ const a = Length{3e0}; var v := a.value; ];",
        );
        contains(
            &rust,
            "    pub(super) fn __select_Length_constraint(value: ::detour_runtime::Approximate) \
             -> ::core::primitive::bool {\n        \
             (value >= ::detour_runtime::Approximate::literal(0e0_f64))\n    }\n",
        );
        contains(
            &rust,
            "    pub(super) fn __select_Length(value: ::detour_runtime::Approximate) \
             -> ::detour_runtime::DefinedValue {\n        \
             if !self::__select_Length_constraint(value) {\n            \
             ::detour_runtime::unmet(\"Length\", \
             ::std::vec![(\"value\", ::detour_runtime::Value::from(value))]);\n        }\n        \
             ::detour_runtime::select(\"Length\", \
             ::std::vec![(\"value\", ::detour_runtime::Value::from(value))])\n    }\n",
        );
        contains(
            &rust,
            "self::__select_Length(::detour_runtime::Approximate::literal(3e0_f64))",
        );
        contains(
            &rust,
            "<::detour_runtime::Approximate as ::detour_runtime::FromValue>::from_value(&(&a).values()[0])",
        );
    }

    #[test]
    fn a_selector_works_out_the_canonical_components_and_a_reader_the_others() {
        // Selected by `half`, a Double works out its canonical `whole` with the definition, and
        // `half` read from it is worked out from `whole`.
        let rust = generated(
            "type Double {\n    {whole: Integer},\n    {half: Integer},\n};\n\
             implementation for type Double {\n    whole = half * 2,\n    half = whole div 2,\n}\n\
             canonical {whole};\n\
             procedure go{var n: Integer} [ n := Double{half: 3}.half; ]; program {} [];",
        );
        contains(
            &rust,
            "    pub(super) fn __select_Double_2(half: &::detour_runtime::Integer) \
             -> ::detour_runtime::DefinedValue {\n        \
             let whole: ::detour_runtime::Integer = self::__define_Double_whole(half);\n        \
             ::detour_runtime::select(\"Double\", \
             ::std::vec![(\"whole\", ::detour_runtime::Value::from(whole.clone()))])\n    }\n",
        );
        contains(
            &rust,
            "    pub(super) fn __define_Double_whole(half: &::detour_runtime::Integer) \
             -> ::detour_runtime::Integer {",
        );
        contains(
            &rust,
            "    pub(super) fn __component_Double_half(value: &::detour_runtime::DefinedValue) \
             -> ::detour_runtime::Integer {\n        \
             let whole: ::detour_runtime::Integer = <::detour_runtime::Integer as \
             ::detour_runtime::FromValue>::from_value(&value.values()[0]);\n        \
             let half: ::detour_runtime::Integer = self::__define_Double_half(&whole);\n        \
             half\n    }\n",
        );
        contains(
            &rust,
            "self::__component_Double_half(&self::__select_Double_2(",
        );
    }

    #[test]
    fn a_definition_worked_out_backwards_runs_its_relconsts_from_other_keys() {
        // Selected by `stop`, a Bound works out its canonical `high` by running `+` backwards,
        // from its key {right, add}.
        let rust = generated(
            "type Bound {\n    {high: Integer},\n    {stop: Integer},\n};\n\
             implementation for type Bound {\n    stop = high + 1,\n}\ncanonical {high};\n\
             procedure go{var n: Integer} [ n := Bound{stop: 6}.high; ]; program {} [];",
        );
        contains(
            &rust,
            "    pub(super) fn __solve_Bound_high_by_stop(stop: &::detour_runtime::Integer) \
             -> ::detour_runtime::Integer {\n        \
             let __value = ::detour_runtime::Value::from(stop.clone());\n        \
             let __value = ::detour_runtime::solve(::detour_runtime::Operator::Add, &[1, 2], \
             ::std::vec![::detour_runtime::Value::from(::detour_runtime::Integer::from(1_i64)), \
             __value], 0, \"Bound\", \"high\");\n        \
             <::detour_runtime::Integer as ::detour_runtime::FromValue>::from_value(&__value)\n    }\n",
        );
        contains(
            &rust,
            "        let high: ::detour_runtime::Integer = self::__solve_Bound_high_by_stop(stop);\n",
        );
    }

    #[test]
    fn constants_are_statics_worked_out_when_first_read() {
        // A program's constants are statics of its module, and the prelude's of the prelude's,
        // which has only those the program reads, here `pi`, through `tau`.
        let rust = generated(
            "const limit = 3;\nconst tau = 2e0 * pi;\n\
             procedure go{var n: Integer} [ n := limit; var t := tau; ]; program {} [];",
        );
        contains(
            &rust,
            "    pub(super) static __constant_limit: ::std::sync::LazyLock<::detour_runtime::Integer> =\n        \
             ::std::sync::LazyLock::new(|| { ::detour_runtime::Integer::from(3_i64) });\n",
        );
        contains(&rust, "*crate::prelude::__constant_pi");
        contains(&rust, "*n = (*self::__constant_limit).clone();");
        contains(
            &rust,
            "let mut t: ::detour_runtime::Approximate = *self::__constant_tau;",
        );
        contains(
            &rust,
            "mod prelude {\n    /// The constant `pi`, worked out the first time it is read.\n",
        );

        let rust = generated(
            "const limit = 3;\nprocedure go{var n: Integer} [ n := limit; ]; program {} [];",
        );
        assert!(!rust.contains("mod prelude"), "{rust}");

        // A prelude's constant declared without a type has its value's.
        let rust = generated_with(
            &format!("{PRELUDE}const tau = 2e0 * pi;"),
            "program {} [ var t := tau; ];",
        );
        contains(
            &rust,
            "pub(super) static __constant_tau: ::std::sync::LazyLock<::detour_runtime::Approximate>",
        );
        contains(&rust, "*crate::prelude::__constant_pi");
    }

    #[test]
    fn to_text_is_built_in_but_for_a_text_which_is_itself() {
        let rust = generated(
            "program {output} [ call write_line{stream: output, \
             line: to_text{1} || to_text{2e0} || to_text{true} || to_text{\"t\"}}; ];",
        );
        contains(&rust, "::detour_runtime::to_text::integer(&");
        contains(&rust, "::detour_runtime::to_text::approximate(");
        contains(&rust, "::detour_runtime::to_text::boolean(");
        contains(&rust, "crate::prelude::to_text(");
        contains(
            &rust,
            "    pub(super) fn to_text(value: &::detour_runtime::Text) -> ::detour_runtime::Text {",
        );
    }

    #[test]
    fn a_prelude_type_has_its_selectors_generated_where_it_is_used() {
        // A type of the prelude's, with a constraint, and a routine that selects one of its
        // values. Its selector is generated in the program's module, with the program's types'
        // functions, and only where it is used.
        let prelude = format!(
            "{PRELUDE}\
             type Code {{\n    {{code: Integer}}\n        constraint code >= 0 and code <= 255,\n}};\n\
             function code_of{{n: Integer}} -> Code [ Code{{code: n}} ];\n"
        );
        let rust = generated_with(
            &prelude,
            "procedure go{var n: Integer} [ n := Code{code: 3}.code + code_of{n: 4}.code; ];\n\
             program {} [];",
        );
        contains(
            &rust,
            "    pub(super) fn __select_Code_constraint(code: &::detour_runtime::Integer) \
             -> ::core::primitive::bool {",
        );
        contains(
            &rust,
            "    pub(super) fn __select_Code(code: &::detour_runtime::Integer) \
             -> ::detour_runtime::DefinedValue {",
        );
        contains(&rust, "self::__select_Code(");
        contains(&rust, "crate::program::__select_Code(");
        assert!(
            rust.find("fn __select_Code(") < rust.find("mod prelude"),
            "the selector is in the program's module: {rust}"
        );

        // A program that doesn't use the type doesn't have its selector.
        let rust = generated_with(&prelude, "program {} [];");
        assert!(!rust.contains("__select_Code"), "{rust}");
    }

    #[test]
    fn a_prelude_routine_with_a_body_is_generated_where_it_is_used() {
        let rust = generated(
            r#"program {output} [
                   if exists{Relation{ {a: 1} }} then [
                       call write_line{stream: output, line: "yes"};
                   ];
               ];"#,
        );
        contains(&rust, "if crate::prelude::exists(&");
        contains(
            &rust,
            "\n/// The prelude's constants and routines with bodies that the program uses.\n\
             mod prelude {\n    \
             pub(super) fn exists(relation: &::detour_runtime::Relation) -> \
             ::core::primitive::bool {\n        \
             ::detour_runtime::as_boolean(&::detour_runtime::project(relation, &[]))\n    }\n}\n",
        );
    }

    #[test]
    fn prelude_routines_are_generated_however_they_are_reached() {
        // `exists` only through `has_any`, and `greet` only through the procedure value that
        // `twice` calls, which it calls through the program's `__call`.
        let rust = generated_with(
            &format!("{PRELUDE}{ROUTINES}"),
            r#"program {output} [
                   if has_any{Relation{ {a: 1} }} then [
                       call twice{action: greet{stream: output, name: "Bo"}};
                   ];
               ];"#,
        );
        for routine in ["exists", "has_any", "greet", "twice"] {
            contains(&rust, &format!("    pub(super) fn {routine}("));
        }
        contains(&rust, "crate::prelude::exists(relation)");
        contains(&rust, "crate::program::__call(action, ::std::vec![]);");
        contains(&rust, "0 => crate::prelude::greet(");
    }

    #[test]
    fn the_prelude_must_be_the_one_the_program_was_checked_against() {
        let src = "program {} [ ];";
        assert_eq!(
            generate(
                &check(src),
                &check_prelude(&format!("{PRELUDE}{ROUTINES}")),
                "test.detour"
            ),
            Err(InternalError(
                "the program was checked against another prelude".to_owned()
            ))
        );
    }

    #[test]
    fn global_variables_are_in_a_database() {
        let rust = generated(
            "var left: Integer := 3;
             var names: Relation {name: Text};
             program {} [
                 transaction [
                     left := left - 1;
                     var copy := left;
                 ];
             ];",
        );
        contains(
            &rust,
            "::detour_runtime::run(|_| { ::std::sync::LazyLock::force(&program::__DATABASE); \
             program::__program(); })",
        );
        contains(
            &rust,
            "    pub(super) struct __Database {
        left: ::detour_runtime::Integer,
        names: ::detour_runtime::Relation,
    }",
        );
        contains(
            &rust,
            "let __left: ::detour_runtime::Integer = ::detour_runtime::Integer::from(3_i64);",
        );
        contains(&rust, "__Database { left: __left, names: __names }");
        contains(
            &rust,
            "{ let __value: ::detour_runtime::Integer = ::detour_runtime::subtract(\
             &self::__read(|__database| __database.left.clone()), \
             &::detour_runtime::Integer::from(1_i64)); \
             self::__write(|__database| __database.left = __value); }",
        );
        contains(
            &rust,
            "let mut copy: ::detour_runtime::Integer = \
             self::__read(|__database| __database.left.clone());",
        );
    }

    #[test]
    fn a_transaction_is_a_block_that_commit_leaves() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   transaction [
                       n := 1;
                       transaction [ commit; ];
                       if n = 1 then [ commit; ];
                       n := 2;
                   ];
               ]; program {} [];"#,
        );
        contains(
            &rust,
            "        '__transaction0: {
            *n = ::detour_runtime::Integer::from(1_i64);
            '__transaction1: {
                break '__transaction1;
            }
            if (&*n == &::detour_runtime::Integer::from(1_i64)) {
                break '__transaction0;
            }
            *n = ::detour_runtime::Integer::from(2_i64);
        }",
        );
    }

    #[test]
    fn a_loop_with_no_condition_is_a_plain_loop() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   loop [
                       n := n + 1;
                       if n = 2 then [ continue; ];
                       if n = 3 then [ break; ];
                   ];
               ]; program {} [];"#,
        );
        contains(
            &rust,
            "        '__loop0: loop {
            *n = ::detour_runtime::add(&*n, \
                &::detour_runtime::Integer::from(1_i64));
            if (&*n == &::detour_runtime::Integer::from(2_i64)) {
                continue '__loop0;
            }
            if (&*n == &::detour_runtime::Integer::from(3_i64)) {
                break '__loop0;
            }
        }",
        );
    }

    #[test]
    fn arguments_are_evaluated_in_the_order_they_are_written() {
        // In the heading's order already, so passed as they are.
        let rust = generated(
            "procedure p{a: Integer, b: Text} []; program {} [ call p{a: 1, b: \"x\"}; ];",
        );
        contains(
            &rust,
            "self::p(&::detour_runtime::Integer::from(1_i64), \
             &::detour_runtime::Text::literal(\"x\"));",
        );

        // Written in another order, so evaluated first, in that order.
        let rust = generated(
            "procedure p{a: Integer, b: Text} []; program {} [ call p{b: \"x\", a: 1}; ];",
        );
        contains(
            &rust,
            "{ let __argument0 = &::detour_runtime::Text::literal(\"x\"); \
             let __argument1 = &::detour_runtime::Integer::from(1_i64); \
             self::p(__argument1, __argument0); }",
        );
    }

    #[test]
    fn approximates() {
        let rust = generated(
            "program {} [ var a := 1.50e3; var b := -a / 3e0 * +a; var c := a < 2e-1 - b; ];",
        );
        contains(
            &rust,
            "let mut a: ::detour_runtime::Approximate = \
             ::detour_runtime::Approximate::literal(1.5e3_f64);",
        );
        contains(
            &rust,
            "::detour_runtime::approximate::multiply(\
             ::detour_runtime::approximate::divide(\
             ::detour_runtime::approximate::negate(a), \
             ::detour_runtime::Approximate::literal(3e0_f64)), a)",
        );
        contains(
            &rust,
            "(a < ::detour_runtime::approximate::subtract(\
             ::detour_runtime::Approximate::literal(2e-1_f64), b))",
        );
    }

    #[test]
    fn named_loops() {
        let rust = generated(
            r#"procedure go{var n: Integer} [
                   loop as outer [
                       while true loop as inner [
                           if n = 1 then [ continue outer; ];
                           if n = 2 then [ break outer; ];
                           continue inner;
                       ];
                   ] while false;
               ]; program {} [];"#,
        );
        contains(
            &rust,
            "                    if (&*n == &::detour_runtime::Integer::from(1_i64)) {
                        break '__body0;
                    }
                    if (&*n == &::detour_runtime::Integer::from(2_i64)) {
                        break '__loop0;
                    }
                    continue '__loop1;",
        );
    }

    #[test]
    fn local_constants() {
        let rust = generated(
            r#"program {} [
                   const a = "x";
                   const n = 1;
                   var b := a;
                   call print{b};
               ];"#,
        );
        contains(
            &rust,
            "let a: ::detour_runtime::Text = ::detour_runtime::Text::literal(\"x\");\n        \
             let n: ::detour_runtime::Integer = ::detour_runtime::Integer::from(1_i64);\n        \
             let mut b: ::detour_runtime::Text = a;\n",
        );
    }

    #[test]
    fn values_still_needed_are_cloned() {
        let rust = generated(
            r#"program {} [
                   var b: Text := "x";
                   var c := b;
                   call print{b};
                   call print{c};
               ];"#,
        );
        contains(&rust, "let mut c: ::detour_runtime::Text = b.clone();");
    }

    #[test]
    fn names_that_rust_would_take_differently() {
        let rust = generated(
            "program {} [ ];
             procedure type{} [ ];
             procedure self{} [ ];
             procedure show{n: Integer} [ ];
             procedure show{t: Text} [ ];",
        );
        contains(&rust, "fn r#type()");
        contains(&rust, "fn __self()");
        contains(&rust, "fn __show_1(n: &::detour_runtime::Integer)");
        contains(&rust, "fn __show_2(t: &::detour_runtime::Text)");
    }

    #[test]
    fn functions() {
        // A function returns the value its body ends with, and a call of it is an expression,
        // whose arguments are passed as `const` arguments are, in the order written.
        let rust = generated(
            "program {} [ call print{shout{line: \"hi\", times: 2}}; ];
             function shout{line: Text, times: Integer} -> Text [
                 var loud := line || \"!\";
                 if times > 1 then shout{line: loud, times: times - 1} else loud
             ];
             function twice{n: Integer} -> Integer [ n * 2 ];",
        );
        contains(
            &rust,
            "fn shout(line: &::detour_runtime::Text, times: &::detour_runtime::Integer) -> \
             ::detour_runtime::Text {",
        );
        contains(
            &rust,
            "(if (times > &::detour_runtime::Integer::from(1_i64)) { self::shout(&loud, \
             &::detour_runtime::subtract(times, &::detour_runtime::Integer::from(1_i64))) } \
             else { loud })\n    }",
        );
        contains(
            &rust,
            "self::print(&self::shout(&::detour_runtime::Text::literal(\"hi\"), \
             &::detour_runtime::Integer::from(2_i64)));",
        );
        contains(
            &rust,
            "fn twice(n: &::detour_runtime::Integer) -> ::detour_runtime::Integer {\n        \
             ::detour_runtime::multiply(n, &::detour_runtime::Integer::from(2_i64))\n    }",
        );

        // Written out of the heading's order, the arguments are evaluated first.
        let rust = generated(
            "program {} [ var t := pair{b: \"x\", a: 1} || \"y\"; ];
             function pair{a: Integer, b: Text} -> Text [ b ];",
        );
        contains(
            &rust,
            "let mut t: ::detour_runtime::Text = ::detour_runtime::concatenate(&{ let __argument0 = &::detour_runtime::Text::literal(\"x\"); \
             let __argument1 = &::detour_runtime::Integer::from(1_i64); \
             self::pair(__argument1, __argument0) }, \
             &::detour_runtime::Text::literal(\"y\"));",
        );
    }

    #[test]
    fn relations() {
        // A literal's attributes are in the order of their names, and its values are stored in
        // it as they would be in variables, evaluated in the order they are written. A relation
        // is passed by reference, like a Text.
        let rust = generated(
            "program {} [
                 var r := Relation{ {b: \"x\", a: 1} };
                 var n := count{r} + count{Relation {} {}};
             ];",
        );
        contains(
            &rust,
            "let mut r: ::detour_runtime::Relation = ::detour_runtime::relation(\
             &[(\"a\", ::detour_runtime::Type::Integer), (\"b\", ::detour_runtime::Type::Text)], \
             ::std::vec![{ let __value0 = ::detour_runtime::Text::literal(\"x\"); \
             let __value1 = ::detour_runtime::Integer::from(1_i64); \
             ::std::vec![::detour_runtime::Value::from(__value1), \
             ::detour_runtime::Value::from(__value0)] }]);",
        );
        contains(
            &rust,
            "::detour_runtime::add(&::detour_runtime::count(&r), \
             &::detour_runtime::count(&::detour_runtime::as_relation(false)))",
        );

        // An attribute whose values are relations has a relation type, built from its heading.
        let rust = generated(
            "program {} [ const pets = Relation{ {pet: \"cat\"} }; \
             const owners = Relation{ {name: \"Ann\", pets} }; ];",
        );
        contains(
            &rust,
            "(\"pets\", ::detour_runtime::Type::Relation(::detour_runtime::heading(\
             &[(\"pet\", ::detour_runtime::Type::Text)])))",
        );
        contains(&rust, "::detour_runtime::Value::from(pets.clone())");

        // The relations with no attributes are Booleans, held as Booleans are.
        let rust = generated("program {} [ var b := Relation{ {} } and not Relation {} {}; ];");
        contains(
            &rust,
            "let mut b: ::core::primitive::bool = (true && (!false));",
        );
    }

    #[test]
    fn streams_are_supplied_and_passed_by_value() {
        // A stream is ephemeral, a number, which is cheap to copy.
        let rust = generated(
            "program {input, output} [
                 var line: Relation {line: Text};
                 call read_line{stream: input, out line};
                 call write_line{stream: output, line: \"hi\"};
             ];",
        );
        contains(
            &rust,
            "::detour_runtime::run(|supplied| program::__program(supplied.input, supplied.output))",
        );
        contains(
            &rust,
            "pub(super) fn __program(input: ::detour_runtime::Ephemeral, \
             output: ::detour_runtime::Ephemeral)",
        );
        contains(&rust, "line = ::detour_runtime::read_line(input);");
        contains(
            &rust,
            "::detour_runtime::write_line(output, &::detour_runtime::Text::literal(\"hi\"));",
        );
    }

    #[test]
    fn tuple_from_takes_a_boolean_as_the_relation_it_is() {
        let rust = generated("program {} [ var t := tuple_from{true}; ];");
        contains(
            &rust,
            "let mut t: ::detour_runtime::TupleValue = \
             ::detour_runtime::tuple_from(&::detour_runtime::as_relation(true));",
        );
    }

    #[test]
    fn value_from_is_given_its_result_type() {
        // The runtime's function is generic, and Rust can't always tell which type it gives, as
        // between two calls, so the call says.
        let rust = generated(
            "program {} [
                 var same := value_from{Relation{ {x: 1} }} = value_from{Relation{ {y: 1} }};
                 var line := value_from{Relation{ {line: \"hi\"} }};
             ];",
        );
        contains(
            &rust,
            "::detour_runtime::value_from::<::detour_runtime::Integer>(",
        );
        contains(
            &rust,
            "let mut line: ::detour_runtime::Text = \
             ::detour_runtime::value_from::<::detour_runtime::Text>(",
        );
    }

    #[test]
    fn comparisons_of_relations() {
        // `=` and `<>` are Rust's equality of relations, and the order is the runtime's, but
        // between Booleans, which are Rust's.
        let rust = generated(
            "program {} [
                 const a = Relation{ {n: 1} };
                 const b = Relation{ {n: 1}, {n: 2} };
                 var same := a = b;
                 var subset := a <= b;
                 var larger := b > a;
                 var order := false < true;
             ];",
        );
        contains(&rust, "let mut same: ::core::primitive::bool = (&a == &b);");
        contains(
            &rust,
            "let mut subset: ::core::primitive::bool = ::detour_runtime::subset(&a, &b);",
        );
        contains(
            &rust,
            "let mut larger: ::core::primitive::bool = ::detour_runtime::proper_superset(&b, &a);",
        );
        contains(
            &rust,
            "let mut order: ::core::primitive::bool = (false < true);",
        );
    }

    #[test]
    fn aggregates() {
        // An aggregate calls the runtime's function for its overload, with the relation.
        let rust = generated(
            "program {} [
                 const pets = Relation{ {name: \"Ann\", legs: 4} };
                 const total = sum{pets rename {legs as sum}};
                 const first = min{pets rename {name as min}};
             ];",
        );
        contains(
            &rust,
            "::detour_runtime::aggregate::sum_integers(&::detour_runtime::rename(&pets, \
             &[(\"legs\", \"sum\")]))",
        );
        contains(&rust, "::detour_runtime::aggregate::min_text(");
    }

    #[test]
    fn where_restricts() {
        // The condition is worked out for each tuple by a closure that holds its attributes,
        // as `extend`'s values are, and a Boolean's `where` is `&&`.
        let rust = generated(
            "program {} [
                 const pets = Relation{ {name: \"Ann\", legs: 4} };
                 const four = pets where legs = 4;
                 var flag := true where 1 < 2;
             ];",
        );
        contains(
            &rust,
            "let four: ::detour_runtime::Relation = ::detour_runtime::restrict(&pets, \
             &[\"legs\", \"name\"], |__tuple, __at| { \
             let legs = &::detour_runtime::attribute::integer(&__tuple[__at[0]]); \
             let name = ::detour_runtime::attribute::text(&__tuple[__at[1]]); \
             (legs == &::detour_runtime::Integer::from(4_i64)) });",
        );
        contains(
            &rust,
            "let mut flag: ::core::primitive::bool = (true && \
             (&::detour_runtime::Integer::from(1_i64) < &::detour_runtime::Integer::from(2_i64)));",
        );
    }

    #[test]
    fn images() {
        // The image's operand is matched with the values that the closure holds of the
        // attributes it shares with the tuple in scope.
        let rust = generated(
            "program {} [
                 const owners = Relation{ {name: \"Ann\"} };
                 const owned = Relation{ {name: \"Ann\", pet: \"cat\"} };
                 const counted = owners extend {pets := count{image owned}};
                 const owning = owners extend {any := image (owned project {name})};
             ];",
        );
        contains(
            &rust,
            "::detour_runtime::count(&::detour_runtime::image(&owned, \
             &[(\"name\", ::detour_runtime::Value::from(name.clone()))]))",
        );
        contains(
            &rust,
            "::detour_runtime::as_boolean(&::detour_runtime::image(\
             &::detour_runtime::project(&owned, &[(\"name\", \"name\")]), \
             &[(\"name\", ::detour_runtime::Value::from(name.clone()))]))",
        );
    }

    #[test]
    fn implies_of_relations() {
        // `implies` keeps the tuples given it that its left operand doesn't have, or that its
        // right one, evaluated only with those its left one has, has; between Booleans it is
        // still `!a || b`.
        let rust = generated(
            "program {} [
                 const pets = Relation{ {pet: \"cat\"} };
                 const cats = Relation{ {pet: \"cat\"} };
                 const ruled = pets and (cats implies pets);
                 var plain := true implies false;
             ];",
        );
        contains(
            &rust,
            "{ let __implies = __left; let __if = &::detour_runtime::join(&[__implies, &cats]); \
             if ::detour_runtime::is_empty(__if) { (__implies).clone() } else { \
             ::detour_runtime::minus(__implies, &::detour_runtime::minus(__if, \
             &::detour_runtime::join(&[__if, &pets]))) } }",
        );
        contains(
            &rust,
            "let mut plain: ::core::primitive::bool = (!true || false);",
        );
    }

    #[test]
    fn unions_and_xor() {
        // Each union is the runtime's, of its operands, and `xor` of relations with attributes
        // is planned as `or` is.
        let rust = generated(
            "program {} [
                 const a = Relation{ {n: 1} };
                 const b = Relation{ {n: 2} };
                 const either = a union b;
                 const apart = d_union{a, b, a union b};
                 const odd = a xunion b;
                 const kept = a and (a xor b);
             ];",
        );
        contains(
            &rust,
            "let either: ::detour_runtime::Relation = ::detour_runtime::or(&[&a, &b]);",
        );
        contains(
            &rust,
            "::detour_runtime::d_union(&[&a, &b, &::detour_runtime::or(&[&a, &b])]);",
        );
        contains(
            &rust,
            "let odd: ::detour_runtime::Relation = ::detour_runtime::xor(&[&a, &b]);",
        );
        contains(
            &rust,
            "{ let __or = __left; ::detour_runtime::xor(&[&::detour_runtime::join(&[__or, &a]), \
             &::detour_runtime::join(&[__or, &b])]) }",
        );

        // Between Booleans, `xor` is Rust's `!=`, or `^` for a list.
        let rust = generated("program {} [ var b := true xor false; var c := xor{b, b, true}; ];");
        contains(
            &rust,
            "let mut b: ::core::primitive::bool = (true != false);",
        );
        contains(
            &rust,
            "let mut c: ::core::primitive::bool = (b ^ b ^ true);",
        );
    }

    #[test]
    fn tclose() {
        let rust = generated(
            "program {} [
                 const parent = Relation{ {up: 1, down: 2} };
                 const ancestors = parent tclose join parent;
             ];",
        );
        contains(
            &rust,
            "::detour_runtime::join(&[&::detour_runtime::tclose(&parent), &parent])",
        );
    }

    #[test]
    fn not_and_or_of_relations() {
        // `not` keeps the tuples of the join around it that its operand, evaluated with them,
        // doesn't have, and `or` is the union of its operands, each evaluated with them.
        let rust = generated(
            "program {} [
                 const nums = Relation{ {a: 1}, {a: 2} };
                 const one = Relation{ {a: 1} };
                 const others = nums and not one;
                 const some = nums and (one or nums);
             ];",
        );
        contains(
            &rust,
            "{ let __not = __left; ::detour_runtime::minus(__not, \
             &::detour_runtime::join(&[__not, &one])) }",
        );
        contains(
            &rust,
            "{ let __or = __left; ::detour_runtime::or(&[&::detour_runtime::join(&[__or, &one]), \
             &::detour_runtime::join(&[__or, &nums])]) }",
        );

        // Attributes that nothing gives go through every value of their types.
        let rust = generated("program {} [ const unflagged = not Relation{ {f: true} }; ];");
        contains(
            &rust,
            "{ let __not = &::detour_runtime::values(\"f\", ::detour_runtime::Type::Boolean); \
             ::detour_runtime::minus(__not, &::detour_runtime::join(&[__not, ",
        );

        // Between Booleans, they are still Rust's.
        let rust = generated("program {} [ var b := not (1 < 2) or false; ];");
        contains(
            &rust,
            "let mut b: ::core::primitive::bool = ((!(&::detour_runtime::Integer::from(1_i64) < \
             &::detour_runtime::Integer::from(2_i64))) || false);",
        );
    }

    #[test]
    fn functions_as_values() {
        // A function joined with a relation that gives it its parameters is called for each of
        // the relation's tuples, as soon as it has them.
        let rust = generated(
            "function area{width: Integer, height: Integer} -> Integer [ width * height ];
             program {} [
                 const sizes = Relation{ {width: 2, height: 3} };
                 const areas = area and sizes;
             ];",
        );
        contains(
            &rust,
            "let areas: ::detour_runtime::Relation = ::detour_runtime::apply(&sizes, \
             &[\"width\", \"height\"], (\"area\", ::detour_runtime::Type::Integer), \
             |__tuple, __at| { \
             let width = &::detour_runtime::attribute::integer(&__tuple[__at[0]]); \
             let height = &::detour_runtime::attribute::integer(&__tuple[__at[1]]); \
             Some(::detour_runtime::Value::from(self::area(width, height))) });",
        );

        // A parameter that nothing gives goes through every value of its type, and `and`
        // tests its left operand before evaluating a right one that isn't only functions.
        let rust = generated(
            "function pick{flag: Boolean, n: Integer} -> Integer [ if flag then n else 0 - n ];
             program {} [
                 const picked = Relation{ {n: 5} } and pick and Relation{ {pick: 5} };
             ];",
        );
        contains(
            &rust,
            "{ let __left = &::detour_runtime::apply(&::detour_runtime::join(&[&\
             ::detour_runtime::relation(&[(\"n\", ::detour_runtime::Type::Integer)], ",
        );
        contains(
            &rust,
            "&::detour_runtime::values(\"flag\", ::detour_runtime::Type::Boolean)]), \
             &[\"flag\", \"n\"], (\"pick\", ::detour_runtime::Type::Integer)",
        );
        contains(&rust, "if ::detour_runtime::is_empty(__left) {");

        // `compose` keeps the attributes of its type.
        let rust = generated(
            "function twice{n: Integer} -> Integer [ n * 2 ];
             program {} [ const doubled = Relation{ {n: 1} } compose twice; ];",
        );
        contains(&rust, "&[(\"twice\", \"twice\")])");
    }

    #[test]
    fn parameters_by_mode() {
        let rust = generated(
            "program {} [ ];
             procedure say{line: Text, times: Integer} [ call print{line}; ];
             procedure keep{var v: Text} [ call print{v}; call keep{var v}; ];
             procedure give{out y: Text} [ call give{out y}; call print{y}; ];",
        );
        contains(
            &rust,
            "fn say(line: &::detour_runtime::Text, times: &::detour_runtime::Integer) {\n        \
             self::print(line);",
        );
        contains(
            &rust,
            "fn keep(v: &mut ::detour_runtime::Text) {\n        \
             self::print(&*v);\n        self::keep(&mut *v);",
        );
        contains(
            &rust,
            "fn give() -> ::detour_runtime::Text {\n        \
             let mut y: ::detour_runtime::Text;\n        \
             y = self::give();\n        \
             self::print(&y);\n        \
             y\n    }",
        );
    }
}
