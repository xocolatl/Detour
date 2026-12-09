//! The runtime every compiled Detour program links with.
//!
//! The compiler turns a program into Rust that calls into this crate: for the operators the
//! prelude declares without a body, and to start the program, handing it what the prelude's
//! `program` declaration says the runtime supplies (see [`run`]). The values a program works
//! with are the relational engine's own (see [`Integer`], [`Text`], [`Approximate`],
//! [`Ephemeral`], and [`Relation`]), so they move between a program and its relations without
//! being converted.
//!
//! A value of an ephemeral type, such as a stream, is the number of something the runtime has
//! open while the program runs. Programs never see the numbers, since an ephemeral value has
//! no literal. The standard streams are numbered as the operating system numbers them: 0 for
//! standard input, 1 for standard output, and 2 for standard error.
//!
//! A parameter the prelude declares as `const` is taken by reference, since the operator never
//! changes it: a call passes what it already has, and a literal costs nothing.
//!
//! Errors halt the program. Until rollback is designed, a runtime error writes a message to
//! standard error and ends the program with a failure status (see [`fail`]).

use std::collections::HashSet;
use std::io::{self, BufRead, Write};
use std::process::{self, ExitCode};

use detour_algebra::{Attribute, Relconst, Undefined, operators};

pub use detour_algebra::{
    Approximate, Binary, DefinedValue, Ephemeral, Heading, Integer, Operator, Procedure, Relation,
    Text, TupleValue, Type, Value,
};

/// What the runtime supplies to a program: one field for each attribute of the heading of the
/// prelude's `program` declaration. A program's own `program` takes whichever of them it asks
/// for, in the way the prelude declares them.
#[derive(Debug)]
pub struct Supplied {
    /// `var exit_code: ExitCode`: the status the process ends with, a value of the prelude's
    /// type ExitCode, whose only component, `code`, is from 0 to 255.
    pub exit_code: DefinedValue,
    /// `const input: ReadStream`: standard input.
    pub input: Ephemeral,
    /// `const output: WriteStream`: standard output.
    pub output: Ephemeral,
    /// `const error: WriteStream`: standard error.
    pub error: Ephemeral,
    /// `const environment: Environment`, `Relation {name: Text, value: Binary}`: the environment
    /// variables the program started with (see [`environment`]).
    pub environment: Relation,
}

/// The standard streams, numbered as the operating system numbers them.
const INPUT: Ephemeral = Ephemeral(0);
const OUTPUT: Ephemeral = Ephemeral(1);
const ERROR: Ephemeral = Ephemeral(2);

/// Runs a program, given its `program` declaration as a function of what the runtime supplies,
/// and returns the status the process should end with. The generated `main` function of every
/// program is just a call to this.
pub fn run(program: impl FnOnce(&mut Supplied)) -> ExitCode {
    let mut supplied = Supplied {
        exit_code: select("ExitCode", vec![("code", Value::from(Integer::from(0)))]),
        input: INPUT,
        output: OUTPUT,
        error: ERROR,
        environment: environment(),
    };
    program(&mut supplied);

    // Everything written so far must reach its destination before the program ends, and a
    // failure to deliver it is an error like any other.
    if let Err(error) = io::stdout().flush() {
        fail(&format!("couldn't write to standard output: {error}"));
    }

    // A process's exit status is a single byte, as an ExitCode's code is, by its type's
    // constraint, which every value of it meets.
    let code = <Integer as FromValue>::from_value(&supplied.exit_code.values()[0]);
    let status = code
        .to_i64()
        .and_then(|code| u8::try_from(code).ok())
        .expect("an ExitCode's code, which is from 0 to 255");
    ExitCode::from(status)
}

/// The process's environment variables, as a relation of their names, Texts, and their values,
/// Binaries, which a program decodes as it needs (see the prelude's `decode`). A variable whose
/// name isn't UTF-8 is left out, since a Text can't hold it. Should a name be there twice, the
/// first is the variable, as the operating system's own lookup has it, so each name is in the
/// relation once.
fn environment() -> Relation {
    let mut seen = HashSet::new();
    let mut variables: Vec<Vec<Value>> = Vec::new();
    for (name, value) in std::env::vars_os() {
        let (Some(name), Some(value)) = (name.to_str(), value_bytes(&value)) else {
            continue;
        };
        if seen.insert(name.to_owned()) {
            variables.push(vec![Value::from(name), Value::from(Binary::from(value))]);
        }
    }
    relation(&[("name", Type::Text), ("value", Type::Binary)], variables)
}

/// The bytes of an environment variable's value, exactly as the process was given them.
#[cfg(unix)]
fn value_bytes(value: &std::ffi::OsStr) -> Option<Vec<u8>> {
    use std::os::unix::ffi::OsStrExt;
    Some(value.as_bytes().to_vec())
}

/// The bytes of an environment variable's value where the operating system keeps values as text
/// of its own, as Windows does: its UTF-8, where it is Unicode, and otherwise none, which leaves
/// the variable out.
#[cfg(not(unix))]
fn value_bytes(value: &std::ffi::OsStr) -> Option<Vec<u8>> {
    value.to_str().map(|value| value.as_bytes().to_vec())
}

/// `procedure write{stream: WriteStream, text: Text}`: writes `text` to `stream`.
pub fn write(stream: Ephemeral, text: &Text) {
    written(stream, |out| out.write_all(text.as_bytes()));
}

/// `procedure write_line{stream: WriteStream, line: Text}`: writes `line` to `stream`, followed
/// by a line break.
pub fn write_line(stream: Ephemeral, line: &Text) {
    // Holding the stream's lock for both writes keeps the line in one piece when several
    // threads write at once: otherwise another thread's output could land between the text
    // and the line break.
    written(stream, |out| put_line(out, line));
}

/// Writes to `stream`, the standard output or the standard error, with `write`, holding the
/// stream's lock throughout. A failure to write is an error. Only the runtime makes ephemeral
/// values, and the checker passes only streams that can be written to, so no other value can
/// get here.
fn written(stream: Ephemeral, write: impl FnOnce(&mut dyn Write) -> io::Result<()>) {
    let (result, name) = match stream {
        OUTPUT => (write(&mut io::stdout().lock()), "standard output"),
        ERROR => (write(&mut io::stderr().lock()), "standard error"),
        other => unreachable!("{other} isn't a stream that can be written to"),
    };
    if let Err(error) = result {
        fail(&format!("couldn't write to {name}: {error}"));
    }
}

/// `procedure read_line{stream: ReadStream, out line: Relation {line: Text}}`: the next line of
/// `stream`, without its line break, as the one tuple of a relation, or no tuples at the end of
/// the stream. A line ends with a line feed, or a carriage return and a line feed. Whatever has
/// been written to standard output is written out first, so that a prompt written without a
/// line break shows before the program waits for the answer.
pub fn read_line(stream: Ephemeral) -> Relation {
    assert_eq!(
        stream, INPUT,
        "only standard input can be read from, so far"
    );
    if let Err(error) = io::stdout().flush() {
        fail(&format!("couldn't write to standard output: {error}"));
    }

    let mut line = String::new();
    let read = match io::stdin().lock().read_line(&mut line) {
        Ok(read) => read,
        Err(error) => fail(&format!("couldn't read standard input: {error}")),
    };
    let tuples = if read == 0 {
        Vec::new()
    } else {
        if line.ends_with('\n') {
            line.pop();
            if line.ends_with('\r') {
                line.pop();
            }
        }
        vec![vec![Value::from(Text::from(line))]]
    };
    Relation::new(vec![Attribute::new("line", Type::Text)], tuples)
        .expect("a line, of the attribute's type")
}

// The operators on Integer and Text, which the engine defines (see `detour_algebra::operators`).
// An Integer can be any whole number, so the only operation here that can have no result is a
// division by zero, which is an error where a value is needed, and halts the program.

/// An Integer literal too large for an `i64`, from its digits, which the checker has read.
pub fn integer(digits: &str) -> Integer {
    Integer::from_digits(digits).expect("an Integer literal's digits")
}

/// Integer unary `+`, which is its operand.
#[inline]
pub fn identity(operand: &Integer) -> Integer {
    operand.clone()
}

/// Integer `+`.
#[inline]
pub fn add(left: &Integer, right: &Integer) -> Integer {
    operators::add(left, right)
}

/// Integer `-`, with two operands.
#[inline]
pub fn subtract(left: &Integer, right: &Integer) -> Integer {
    operators::subtract(left, right)
}

/// Integer `-`, with one operand.
#[inline]
pub fn negate(operand: &Integer) -> Integer {
    operators::negate(operand)
}

/// Integer `*`.
#[inline]
pub fn multiply(left: &Integer, right: &Integer) -> Integer {
    operators::multiply(left, right)
}

/// Integer `div`.
#[inline]
pub fn divide(left: &Integer, right: &Integer) -> Integer {
    defined(operators::divide(left, right), "an Integer")
}

/// Integer `mod`.
#[inline]
pub fn modulo(left: &Integer, right: &Integer) -> Integer {
    defined(operators::modulo(left, right), "an Integer")
}

/// Text `||`.
#[inline]
pub fn concatenate(left: &Text, right: &Text) -> Text {
    operators::concatenate(left, right)
}

/// The result of a call of the built-in function `function`, which has none for some arguments,
/// as `decode` has none for bytes that aren't valid in the encoding: a call needs one, so it
/// halts the program where it has none for these.
pub fn partial<T>(result: Option<T>, function: &str) -> T {
    result.unwrap_or_else(|| {
        fail(&format!(
            "`{function}` has no result for the arguments it was given"
        ))
    })
}

/// Decoding Binaries as Texts, and encoding Texts as Binaries, in the encodings of the prelude's
/// `encodings`, each by the name its `Encoding` has. Each has no result where the bytes aren't
/// valid in the encoding, or the Text has a character the encoding hasn't.
pub mod encoding {
    use detour_algebra::{Binary, DefinedValue, Text, Value};

    /// The name of `encoding`, its only component, which its constraint makes one of those the
    /// functions below know.
    fn name(encoding: &DefinedValue) -> &str {
        match encoding.values() {
            [Value::Text(name)] => name.as_str(),
            _ => unreachable!("an Encoding without its name"),
        }
    }

    /// `decode{value, encoding}`: UTF-8 decodes only bytes that are valid UTF-8, and Latin-1,
    /// ISO-8859-1, decodes any bytes, each as the character whose code point it is.
    pub fn decode(value: &Binary, encoding: &DefinedValue) -> Option<Text> {
        match name(encoding) {
            "UTF-8" => std::str::from_utf8(value).ok().map(Text::from),
            "ISO-8859-1" => Some(Text::from(
                value
                    .iter()
                    .map(|&byte| char::from(byte))
                    .collect::<String>(),
            )),
            other => unreachable!("an Encoding named {other:?}"),
        }
    }

    /// `encode{value, encoding}`: UTF-8 encodes any Text, and Latin-1 only one whose characters
    /// are all up to U+00FF, each as the byte that is its code point.
    pub fn encode(value: &Text, encoding: &DefinedValue) -> Option<Binary> {
        match name(encoding) {
            "UTF-8" => Some(Binary::from(value.as_bytes().to_vec())),
            "ISO-8859-1" => value
                .chars()
                .map(|c| u8::try_from(u32::from(c)).ok())
                .collect::<Option<Vec<u8>>>()
                .map(Binary::from),
            other => unreachable!("an Encoding named {other:?}"),
        }
    }
}

/// Binary's operations.
pub mod binary {
    use detour_algebra::{Binary, operators};

    /// Binary `||`.
    #[inline]
    pub fn concatenate(left: &Binary, right: &Binary) -> Binary {
        operators::concatenate_binary(left, right)
    }
}

/// `to_text{value}`: the text of a value of one of the built-in types, its literal. A Text's is
/// itself, which the prelude says in Detour.
pub mod to_text {
    use detour_algebra::{Approximate, Binary, Integer, Text};

    /// A Boolean's text: `true` or `false`.
    #[inline]
    pub fn boolean(value: bool) -> Text {
        Text::from(if value { "true" } else { "false" })
    }

    /// An Integer's text: its digits, after `-` where it is negative.
    #[inline]
    pub fn integer(value: &Integer) -> Text {
        Text::from(value.to_string())
    }

    /// An Approximate's text: the shortest literal that reads back as the same value, which
    /// always has an exponent, as `5e-1` and `5.25e0` do.
    #[inline]
    pub fn approximate(value: Approximate) -> Text {
        Text::from(value.to_string())
    }

    /// A Binary's text: `x"`, two lower-case hexadecimal digits for each byte, and `"`.
    #[inline]
    pub fn binary(value: &Binary) -> Text {
        Text::from(value.to_string())
    }
}

/// The value of a relation literal: the relation whose heading has these attributes, in the order
/// of their names, and these tuples, each with its values in that order. Equal tuples are one.
pub fn relation(heading: &[(&str, Type)], tuples: Vec<Vec<Value>>) -> Relation {
    let layout = heading
        .iter()
        .map(|(name, ty)| Attribute::new(name, ty.clone()))
        .collect();

    // The checker makes sure every tuple has the heading's attributes, with values of their
    // types, which is all the engine requires of a relation.
    Relation::new(layout, tuples).expect("a relation literal that the checker accepted")
}

/// A tuple literal, as the tuple with the attributes of `heading`, in the order of their names,
/// and `values`, one for each, in the same order.
pub fn tuple(heading: &[(&str, Type)], values: Vec<Value>) -> TupleValue {
    // The checker makes sure the tuple has a value of each attribute's type, and no attribute
    // twice, which is all the engine requires of a tuple.
    TupleValue::new(self::heading(heading), values).expect("a tuple literal the checker accepted")
}

/// The value of the type called `ty` that a selector makes, with `components`, each by name.
pub fn select(ty: &str, components: Vec<(&str, Value)>) -> DefinedValue {
    // The checker makes sure each component is given once, with a value of its type.
    DefinedValue::new(ty, components).expect("a selection the checker accepted")
}

/// Halts the program because the selector of a possible representation of the type called `ty`
/// was given `components`, each by name, that don't meet the representation's constraint, so
/// that they select no value of the type.
pub fn unmet(ty: &str, components: Vec<(&str, Value)>) -> ! {
    let given = DefinedValue::new(ty, components).expect("components the checker accepted");
    fail(&format!("{given} doesn't meet a constraint of `{ty}`"))
}

/// Halts the program because `value` is of each of `subtypes`, immediate subtypes of its type by
/// their constraints of their own, and no type is a subtype of them all, so it has no most
/// specific type.
pub fn overlapping(value: &DefinedValue, subtypes: &[&str]) -> ! {
    let names: Vec<String> = subtypes.iter().map(|name| format!("`{name}`")).collect();
    let (listed, all) = match names.as_slice() {
        [one, two] => (format!("{one} and {two}"), "both"),
        [rest @ .., last] => (format!("{}, and {last}", rest.join(", ")), "them all"),
        [] => (String::new(), "them all"),
    };
    fail(&format!(
        "{value} is of the types {listed}, and no type is a subtype of {all}, so it has no most \
         specific type"
    ))
}

/// The value of the role numbered `wanted` of `operator`'s relconst, worked out from `known`, the
/// values of the roles of `key`, one of its keys, in role order, as a type's implementation works
/// a definition out backwards for the component `component` of the type called `ty`. Where the
/// relconst has no tuple with those values, the components given work out no value of the type,
/// which halts the program.
pub fn solve(
    operator: Operator,
    key: &[usize],
    known: Vec<Value>,
    wanted: usize,
    ty: &str,
    component: &str,
) -> Value {
    let known: Vec<&Value> = known.iter().collect();
    let mut out = Vec::new();
    if !operator.evaluate(key, &known, &mut out) {
        fail(&format!(
            "no `{component}` of a `{ty}` works out from the components given"
        ));
    }
    let at = (0..operator.roles().len())
        .filter(|role| !key.contains(role))
        .position(|role| role == wanted)
        .expect("a role outside the key");
    out.swap_remove(at)
}

/// The values of `tuple`'s attributes, in the order of their names, as a tuple of a relation
/// with its heading has them.
pub fn values_of(tuple: &TupleValue) -> Vec<Value> {
    tuple.values().to_vec()
}

/// The heading of a relation type or a tuple type with these attributes, in any order, for the
/// type of an attribute whose values are relations or tuples.
pub fn heading(attributes: &[(&str, Type)]) -> Heading {
    let attributes = attributes
        .iter()
        .map(|(name, ty)| Attribute::new(name, ty.clone()))
        .collect();

    // The checker makes sure no two of a heading's attributes have the same name.
    Heading::new(attributes).expect("a heading that the checker accepted")
}

/// The relation a Boolean is, where any relation is taken: TABLE_DEE, whose one tuple has no
/// attributes, for `true`, and TABLE_DUM, with no tuples, for `false`.
pub fn as_relation(value: bool) -> Relation {
    let tuples: Vec<Vec<Value>> = if value { vec![Vec::new()] } else { Vec::new() };
    Relation::new(Vec::new(), tuples).expect("a relation with no attributes")
}

/// `relation group {names} as name`: `relation` with the attributes `names` gathered into the
/// relation-valued attribute `name`.
pub fn group(relation: &Relation, names: &[&str], name: &str) -> Relation {
    // The checker makes sure `relation` has every attribute in `names`, and keeps none called
    // `name`, which is all the engine requires.
    relation
        .group(names, name)
        .expect("a grouping that the checker accepted")
}

/// `relation ungroup name`: `relation` with its relation-valued attribute `name` spread out.
pub fn ungroup(relation: &Relation, name: &str) -> Relation {
    // The checker makes sure `name` is an attribute of `relation` whose values are relations,
    // none of whose attributes `relation` keeps, which is all the engine requires.
    relation
        .ungroup(name)
        .expect("an ungrouping that the checker accepted")
}

/// `relation wrap {names} as name`: `relation` with its attributes `names` gathered into one,
/// `name`, whose values are tuples.
pub fn wrap(relation: &Relation, names: &[&str], name: &str) -> Relation {
    // The checker makes sure `relation` has every attribute in `names`, and keeps none called
    // `name`, which is all the engine requires.
    relation
        .wrap(names, name)
        .expect("a wrapping that the checker accepted")
}

/// `relation unwrap name`: `relation` with its tuple-valued attribute `name` spread out.
pub fn unwrap(relation: &Relation, name: &str) -> Relation {
    // The checker makes sure `name` is an attribute of `relation` whose values are tuples, none
    // of whose attributes `relation` keeps, which is all the engine requires.
    relation
        .unwrap(name)
        .expect("an unwrapping that the checker accepted")
}

/// `image relation`: the tuples of `relation` that agree with the tuple in scope, whose values
/// of the attributes they share are `tuple`, without those attributes.
pub fn image(relation: &Relation, tuple: &[(&str, Value)]) -> Relation {
    // The checker makes sure `relation` has each attribute of `tuple`, with a value of its type.
    let layout = tuple
        .iter()
        .map(|(name, _)| relation.layout()[positions(relation, &[name])[0]].clone())
        .collect();
    let values: Vec<Value> = tuple.iter().map(|(_, value)| value.clone()).collect();
    Relation::new(layout, [values])
        .and_then(|matched| relation.compose(&matched))
        .expect("an image that the checker accepted")
}

/// `relation tclose`: ◄TCLOSE►, the transitive closure of `relation`, which has two attributes
/// of the same type: every pair of values that a chain of its tuples leads from one to the
/// other, whichever attribute is taken to lead to the other, since the closure of the reversed
/// relation is the closure reversed.
pub fn tclose(relation: &Relation) -> Relation {
    // The checker makes sure `relation` has two attributes, of the same type, which is all the
    // engine requires.
    relation
        .tclose()
        .expect("a transitive closure that the checker accepted")
}

/// `relation project {a, b as c}`: `relation` with only the first attribute of each pair in
/// `attributes`, renamed to the second.
pub fn project(relation: &Relation, attributes: &[(&str, &str)]) -> Relation {
    // The checker makes sure `relation` has each attribute named, and that no two of them end
    // up with one name.
    let kept: Vec<&str> = attributes.iter().map(|(attribute, _)| *attribute).collect();
    relation
        .project(&kept)
        .and_then(|projected| projected.rename_all(attributes))
        .expect("a projection that the checker accepted")
}

/// `relation remove {a, b}`: `relation` without the attributes `attributes`.
pub fn remove(relation: &Relation, attributes: &[&str]) -> Relation {
    // The checker makes sure `relation` has each attribute named.
    relation
        .remove(attributes)
        .expect("a removal that the checker accepted")
}

/// `relation rename {a as b}`: `relation` with the first attribute of each pair in
/// `attributes` renamed to the second, all at once.
pub fn rename(relation: &Relation, attributes: &[(&str, &str)]) -> Relation {
    // The checker makes sure `relation` has each attribute named, and that no two of its
    // attributes end up with one name.
    relation
        .rename_all(attributes)
        .expect("a renaming that the checker accepted")
}

/// `left join right`, `times`, and `intersect`, and their forms in braces: ◄AND► of
/// `relations`, at least two, which join on the attributes they share.
pub fn join(relations: &[&Relation]) -> Relation {
    // The checker makes sure the relations give each attribute they share the same type, which
    // is all the engine requires.
    let (first, rest) = relations
        .split_first()
        .expect("a combination with operands");
    rest.iter().fold((*first).clone(), |joined, next| {
        joined
            .and(next)
            .expect("a combination that the checker accepted")
    })
}

/// `r or s`, and its form in braces, where each operand has every attribute of the result,
/// which the code generated for `or` makes sure of: the union of `relations`, at least two.
pub fn or(relations: &[&Relation]) -> Relation {
    let (first, rest) = relations.split_first().expect("an `or` with operands");
    rest.iter().fold((*first).clone(), |union, next| {
        union
            .or(next)
            .expect("operands with the same attributes, of the same types")
    })
}

/// `r d_union s`, and its form in braces: the union of `relations`, at least two, which have
/// the same attributes, where no two of them may have a tuple in common, and it is an error that
/// ends the program if two do.
pub fn d_union(relations: &[&Relation]) -> Relation {
    let (first, rest) = relations.split_first().expect("a `d_union` with operands");
    rest.iter().fold((*first).clone(), |union, next| {
        let common = union
            .and(next)
            .expect("operands with the same attributes, of the same types");
        if common.cardinality() > 0 {
            fail("`d_union` can't take a tuple that more than one of its operands has");
        }
        union
            .or(next)
            .expect("operands with the same attributes, of the same types")
    })
}

/// `r xor s`, `r xunion s`, and their forms in braces, where each operand has every attribute
/// of the result, which the code generated for them makes sure of: the tuples that an odd number
/// of `relations`, at least two, have.
pub fn xor(relations: &[&Relation]) -> Relation {
    let (first, rest) = relations.split_first().expect("an `xor` with operands");
    rest.iter().fold((*first).clone(), |odd, next| {
        let only_odd = odd
            .and_not(next)
            .expect("operands with the same attributes, of the same types");
        let only_next = next
            .and_not(&odd)
            .expect("operands with the same attributes, of the same types");
        only_odd
            .or(&only_next)
            .expect("operands with the same attributes, of the same types")
    })
}

/// `left matching right`: the tuples of `left` that match a tuple of `right` on the attributes
/// they share.
pub fn matching(left: &Relation, right: &Relation) -> Relation {
    // The checker makes sure the relations share an attribute, and give each one they share
    // the same type, which is all the engine requires.
    right
        .project(&shared(left, right))
        .and_then(|matched| left.and(&matched))
        .expect("a restriction that the checker accepted")
}

/// `left not matching right`: the tuples of `left` that match no tuple of `right` on the
/// attributes they share.
pub fn not_matching(left: &Relation, right: &Relation) -> Relation {
    right
        .project(&shared(left, right))
        .and_then(|matched| left.and_not(&matched))
        .expect("a restriction that the checker accepted")
}

/// `d_insert left right`'s new value of `left`: the tuples of both, where none of `right`'s may
/// be in `left` already, and it is an error if one is, since it says to insert what is there.
pub fn disjoint_insert(left: &Relation, right: &Relation) -> Relation {
    let common = left
        .and(right)
        .expect("operands with the same attributes, of the same types");
    if common.cardinality() > 0 {
        fail("`d_insert` can't insert what is there already, but a tuple it was given is");
    }
    left.or(right)
        .expect("operands with the same attributes, of the same types")
}

/// `i_delete left matching right`'s new value of `left`: the tuples of `left` that match no tuple
/// of `right`, where every tuple of `right` must match one of `left`'s, and it is an error if one
/// doesn't, since it says to delete what isn't there.
pub fn included_not_matching(left: &Relation, right: &Relation) -> Relation {
    if not_matching(right, left).cardinality() > 0 {
        fail("`i_delete` can't delete what isn't there, but a tuple it was given matches none");
    }
    not_matching(left, right)
}

/// `relation`, the value given to the variable or constant called `name`, whose keys are
/// `keys`, each by its attributes: halts the program if two of its tuples agree on all of the
/// attributes of one of them.
pub fn keyed(relation: Relation, name: &str, keys: &[&[&str]]) -> Relation {
    check_keys(&relation, name, keys);
    relation
}

/// Halts the program if two tuples of `relation`, the value of the variable called `name`, whose
/// keys are `keys`, agree on all of the attributes of one of them.
pub fn check_keys(relation: &Relation, name: &str, keys: &[&[&str]]) {
    if let Some(key) = broken_key(relation, keys) {
        fail(&format!(
            "`{name}` would have two tuples that agree on `key {{{}}}`",
            key.join(", ")
        ));
    }
}

/// Whether no two tuples of `relation` agree on all of the attributes of any of `keys`, as the
/// keys of a possible representation's component require of it.
pub fn keys_hold(relation: &Relation, keys: &[&[&str]]) -> bool {
    broken_key(relation, keys).is_none()
}

/// The first of `keys` on all of whose attributes two tuples of `relation` agree, if any.
fn broken_key<'k>(relation: &Relation, keys: &[&'k [&'k str]]) -> Option<&'k [&'k str]> {
    keys.iter().copied().find(|key| {
        let positions: Vec<usize> = key
            .iter()
            .map(|attribute| {
                relation
                    .position(attribute)
                    .expect("a key the checker accepted")
            })
            .collect();
        let mut seen: HashSet<Vec<&Value>> = HashSet::new();
        !relation
            .tuples()
            .iter()
            .all(|tuple| seen.insert(positions.iter().map(|&position| &tuple[position]).collect()))
    })
}

/// `left minus right`: the tuples of `left` that aren't in `right`, which has the same
/// attributes.
pub fn minus(left: &Relation, right: &Relation) -> Relation {
    left.and_not(right)
        .expect("a restriction that the checker accepted")
}

/// `left i_minus right`: the same as `minus`, where every tuple of `right` must be in `left`,
/// and it is an error if one isn't.
pub fn included_minus(left: &Relation, right: &Relation) -> Relation {
    let missing = right
        .and_not(left)
        .expect("a restriction that the checker accepted");
    if missing.cardinality() > 0 {
        fail("`i_minus` can't take away a tuple its left operand doesn't have");
    }
    minus(left, right)
}

/// The attributes that `left` and `right` share.
fn shared<'r>(left: &Relation, right: &'r Relation) -> Vec<&'r str> {
    right
        .layout()
        .iter()
        .map(|attribute| &*attribute.name)
        .filter(|name| left.position(name).is_some())
        .collect()
}

/// `left compose right`: ◄COMPOSE►, which joins the relations on the attributes they share and
/// drops those.
pub fn compose(left: &Relation, right: &Relation) -> Relation {
    // The checker makes sure the relations give each attribute they share the same type.
    left.compose(right)
        .expect("a composition that the checker accepted")
}

/// `relation extend {a := value}`: each tuple of `relation` with the attributes `heading`
/// added, with the values that `values` computes from it. `values` is given the tuple's values,
/// and where in them the attributes `reads` are, in that order.
pub fn extend(
    relation: &Relation,
    reads: &[&str],
    heading: &[(&str, Type)],
    values: impl Fn(&[Value], &[usize]) -> Vec<Value>,
) -> Relation {
    // The checker makes sure `relation` has the attributes `reads`, and none of `heading`, and
    // that the values have the heading's types.
    let at = positions(relation, reads);
    relation
        .extend(&attributes(heading), |tuple| values(tuple, &at))
        .expect("an extension that the checker accepted")
}

/// `relation where condition`: the tuples of `relation` for which `condition` holds, which it
/// works out from each tuple. `condition` is given the tuple's values, and where in them the
/// attributes `reads` are, in that order.
pub fn restrict(
    relation: &Relation,
    reads: &[&str],
    condition: impl Fn(&[Value], &[usize]) -> bool,
) -> Relation {
    // The checker makes sure `relation` has the attributes `reads`.
    let at = positions(relation, reads);
    relation.restrict(|tuple| condition(tuple, &at))
}

/// `relation replace {a := value}`: each tuple of `relation` with the values of the attributes
/// `heading` replaced by those that `values` computes from it, of the heading's types. `values` is
/// given the tuple's values, and where in them the attributes `reads` are, in that order.
pub fn replace(
    relation: &Relation,
    reads: &[&str],
    heading: &[(&str, Type)],
    values: impl Fn(&[Value], &[usize]) -> Vec<Value>,
) -> Relation {
    // The checker makes sure `relation` has the attributes `reads` and those of `heading`, and
    // that the values have the heading's types.
    let at = positions(relation, reads);
    relation
        .replace(&attributes(heading), |tuple| values(tuple, &at))
        .expect("a replacement that the checker accepted")
}

/// `relation and function`, for a function used as a value, to which `relation` gives the
/// parameters `reads`: each tuple of `relation` with the function's result as the attribute
/// `result`, of type `ty`, which `value` computes from the tuple, given where in it the
/// parameters are, in that order, where the function has a result for them. A built-in function
/// that has none for some arguments, as `decode` has none for bytes that aren't valid in the
/// encoding, has no tuple for them. Where `relation` has that attribute already, the tuples kept
/// are those whose value of it is the result.
pub fn apply(
    relation: &Relation,
    reads: &[&str],
    (result, ty): (&str, Type),
    value: impl Fn(&[Value], &[usize]) -> Option<Value>,
) -> Relation {
    // The checker makes sure `relation` has the attributes `reads`, and gives `result` the
    // type `ty` if it has it.
    let at = positions(relation, reads);
    if relation.position(result).is_none() {
        return relation
            .extend_where(&[Attribute::new(result, ty)], |tuple| {
                value(tuple, &at).map(|computed| vec![computed])
            })
            .expect("a function's result that the checker accepted");
    }

    // The result goes into an attribute of its own, which no name in a program can be, to be
    // compared with the one `relation` has.
    const COMPUTED: &str = "__result";
    relation
        .extend_where(&[Attribute::new(COMPUTED, ty)], |tuple| {
            value(tuple, &at).map(|computed| vec![computed])
        })
        .and_then(|extended| extended.and_relconst(&Relconst::equal(result, COMPUTED)))
        .and_then(|kept| kept.remove(&[COMPUTED]))
        .expect("a function's result that the checker accepted")
}

/// Every value of the type `ty`, as the relation whose one attribute is `name`: for the parameter
/// of a function used as a value that nothing gives it, since the type has finitely many values.
/// More than [`Type::LISTED`] are too many to go through, as Approximates are, which is an error
/// that ends the program.
pub fn values(name: &str, ty: Type) -> Relation {
    let Some(values) = ty.values() else {
        fail(&format!(
            "there are more than {} values of {ty}, too many to go through",
            Type::LISTED
        ));
    };
    Relation::new(
        vec![Attribute::new(name, ty)],
        values.into_iter().map(|value| vec![value]),
    )
    .expect("values of the attribute's own type")
}

/// Where the attributes `names` are in `relation`'s tuples.
fn positions(relation: &Relation, names: &[&str]) -> Vec<usize> {
    names
        .iter()
        .map(|name| {
            relation
                .position(name)
                .expect("an attribute that the checker found")
        })
        .collect()
}

/// The attributes of `heading`.
fn attributes(heading: &[(&str, Type)]) -> Vec<Attribute> {
    heading
        .iter()
        .map(|(name, ty)| Attribute::new(name, ty.clone()))
        .collect()
}

/// The values of a tuple's attributes, of each type, as the values that `extend` and `replace`
/// compute read them. The checker makes sure each attribute is read as its own type.
pub mod attribute {
    use detour_algebra::{
        Approximate, Binary, DefinedValue, Ephemeral, Integer, Procedure, Relation, Text,
        TupleValue, Value,
    };

    /// An Integer, which a value holds in one of two forms (see [`Value`]), so it is given
    /// here as one Integer, of its own.
    pub fn integer(value: &Value) -> Integer {
        value
            .integer()
            .unwrap_or_else(|| unreachable!("{value} read as an Integer"))
    }

    pub fn text(value: &Value) -> &Text {
        match value {
            Value::Text(text) => text,
            other => unreachable!("{other} read as a Text"),
        }
    }

    pub fn binary(value: &Value) -> &Binary {
        match value {
            Value::Binary(binary) => binary,
            other => unreachable!("{other} read as a Binary"),
        }
    }

    pub fn boolean(value: &Value) -> &bool {
        match value {
            Value::Boolean(boolean) => boolean,
            other => unreachable!("{other} read as a Boolean"),
        }
    }

    pub fn approximate(value: &Value) -> &Approximate {
        match value {
            Value::Approximate(approximate) => approximate,
            other => unreachable!("{other} read as an Approximate"),
        }
    }

    pub fn relation(value: &Value) -> &Relation {
        match value {
            Value::Relation(relation) => relation.relation(),
            other => unreachable!("{other} read as a relation"),
        }
    }

    pub fn ephemeral(value: &Value) -> Ephemeral {
        match value {
            Value::Ephemeral(ephemeral) => *ephemeral,
            other => unreachable!("{other} read as an ephemeral value"),
        }
    }

    pub fn procedure(value: &Value) -> &Procedure {
        match value {
            Value::Procedure(procedure) => procedure,
            other => unreachable!("{other} read as a procedure value"),
        }
    }

    pub fn tuple(value: &Value) -> &TupleValue {
        match value {
            Value::Tuple(tuple) => tuple,
            other => unreachable!("{other} read as a tuple"),
        }
    }

    pub fn defined(value: &Value) -> &DefinedValue {
        match value {
            Value::Defined(defined) => defined,
            other => unreachable!("{other} read as a value of a type with a definition"),
        }
    }
}

/// A Rust type that holds the values of a Detour type, read from the engine's values as
/// [`attribute`] reads them, for a built-in whose result can be of any type.
pub trait FromValue {
    fn from_value(value: &Value) -> Self;
}

impl FromValue for Integer {
    fn from_value(value: &Value) -> Self {
        attribute::integer(value)
    }
}

impl FromValue for Text {
    fn from_value(value: &Value) -> Self {
        attribute::text(value).clone()
    }
}

impl FromValue for Binary {
    fn from_value(value: &Value) -> Self {
        attribute::binary(value).clone()
    }
}

impl FromValue for bool {
    fn from_value(value: &Value) -> Self {
        *attribute::boolean(value)
    }
}

impl FromValue for Approximate {
    fn from_value(value: &Value) -> Self {
        *attribute::approximate(value)
    }
}

impl FromValue for Relation {
    fn from_value(value: &Value) -> Self {
        attribute::relation(value).clone()
    }
}

impl FromValue for Ephemeral {
    fn from_value(value: &Value) -> Self {
        attribute::ephemeral(value)
    }
}

impl FromValue for Procedure {
    fn from_value(value: &Value) -> Self {
        attribute::procedure(value).clone()
    }
}

impl FromValue for TupleValue {
    fn from_value(value: &Value) -> Self {
        attribute::tuple(value).clone()
    }
}

impl FromValue for DefinedValue {
    fn from_value(value: &Value) -> Self {
        attribute::defined(value).clone()
    }
}

/// `value_from{relation}`: the value of the only attribute of `relation`'s only tuple. The
/// checker makes sure `relation` has one attribute, of the type `T` holds. A relation with no
/// tuples, or more than one, has no such value, which is an error.
pub fn value_from<T: FromValue>(relation: &Relation) -> T {
    match relation.tuples() {
        [tuple] => T::from_value(&tuple[0]),
        [] => fail("`value_from` of a relation with no tuples has no value"),
        _ => fail("`value_from` of a relation with more than one tuple has no single value"),
    }
}

/// `Relation{tuple}`: the relation whose one tuple is `tuple`, which an operation of the
/// relational chain on a tuple works on, and gives the one tuple of (see [`tuple_from`]).
pub fn relation_of(tuple: &TupleValue) -> Relation {
    Relation::new(
        tuple.heading().attributes().to_vec(),
        [tuple.values().to_vec()],
    )
    .expect("a tuple's own heading and values")
}

/// The one tuple of `relation`, the `join`, `times`, or `compose`, as `operator` says, of the
/// relations of tuples, which has none where the tuples disagree on an attribute they share,
/// which is an error.
pub fn combined_tuple(relation: &Relation, operator: &str) -> TupleValue {
    if relation.tuples().is_empty() {
        fail(&format!(
            "`{operator}` of tuples that disagree on an attribute they share has no tuple"
        ));
    }
    tuple_from(relation)
}

/// `tuple_from{relation}`: the only tuple of `relation`, as a tuple of its heading. A relation
/// with no tuples, or more than one, has no such tuple, which is an error.
pub fn tuple_from(relation: &Relation) -> TupleValue {
    let [tuple] = relation.tuples() else {
        if relation.tuples().is_empty() {
            fail("`tuple_from` of a relation with no tuples has no tuple");
        }
        fail("`tuple_from` of a relation with more than one tuple has no single tuple");
    };
    // A relation can be laid out in any order, and a tuple's values are in its heading's, which
    // is the order of the attributes' names.
    let heading = Heading::new(relation.layout().to_vec()).expect("a relation's own heading");
    let values = heading
        .attributes()
        .iter()
        .map(|attribute| tuple[positions(relation, &[&attribute.name])[0]].clone())
        .collect();
    TupleValue::new(heading, values).expect("a relation's own tuple")
}

/// The Boolean that a relation with no attributes is: `true` for TABLE_DEE, whose one tuple has
/// no attributes, and `false` for TABLE_DUM, with no tuples.
pub fn as_boolean(relation: &Relation) -> bool {
    relation.cardinality() > 0
}

/// Whether `relation` has no tuples.
pub fn is_empty(relation: &Relation) -> bool {
    relation.cardinality() == 0
}

/// `left <= right` between relations, which have the same attributes: whether every tuple of
/// `left` is in `right`.
pub fn subset(left: &Relation, right: &Relation) -> bool {
    left.and_not(right)
        .expect("a comparison that the checker accepted")
        .cardinality()
        == 0
}

/// `tuple in relation`: whether `relation` has `tuple`, which the checker makes sure has the
/// relation's attributes.
pub fn is_in(tuple: &TupleValue, relation: &Relation) -> bool {
    relation.contains(tuple)
}

/// `value in relation`: whether `relation`, which the checker makes sure has one attribute, of
/// `value`'s type or a supertype of it, has a tuple whose value it is.
pub fn is_value_in(value: Value, relation: &Relation) -> bool {
    relation.has(&[&value])
}

/// `left < right`: whether every tuple of `left` is in `right`, which has others too.
pub fn proper_subset(left: &Relation, right: &Relation) -> bool {
    left.cardinality() < right.cardinality() && subset(left, right)
}

/// `left >= right`: whether every tuple of `right` is in `left`.
pub fn superset(left: &Relation, right: &Relation) -> bool {
    subset(right, left)
}

/// `left > right`: whether every tuple of `right` is in `left`, which has others too.
pub fn proper_superset(left: &Relation, right: &Relation) -> bool {
    proper_subset(right, left)
}

/// `count{relation}`: the number of tuples in `relation`.
pub fn count(relation: &Relation) -> Integer {
    let cardinality =
        i64::try_from(relation.cardinality()).expect("a relation that fits in memory");
    Integer::from(cardinality)
}

/// The aggregates. Each takes a relation with an attribute named after it, and works on that
/// attribute's values, one for each of the relation's tuples, so a value that several tuples have
/// counts each time. The checker makes sure the relation has the attribute, of the type the
/// function takes.
pub mod aggregate {
    use std::cmp::Ordering;

    use detour_algebra::{Approximate, Integer, Relation, Text, Value, operators::approximate};

    use super::{attribute, defined, fail};

    /// The values of the attribute `name` in `relation`'s tuples, one for each tuple.
    fn values<'r>(relation: &'r Relation, name: &str) -> impl Iterator<Item = &'r Value> {
        let at = relation
            .position(name)
            .expect("an attribute that the checker found");
        relation.tuples().iter().map(move |tuple| &tuple[at])
    }

    /// The greatest value of `name`, or where `greatest` is false, the least. There is none of
    /// no tuples, which is an error.
    fn most<'r>(relation: &'r Relation, name: &str, greatest: bool) -> &'r Value {
        let pick = |left: &&Value, right: &&Value| -> Ordering {
            let ordering = left.cmp(right);
            if greatest {
                ordering
            } else {
                ordering.reverse()
            }
        };
        values(relation, name).max_by(pick).unwrap_or_else(|| {
            fail(&format!(
                "`{name}` of a relation with no tuples has no value"
            ))
        })
    }

    /// `sum{relation}` of Integers, which is 0 of no tuples.
    pub fn sum_integers(relation: &Relation) -> Integer {
        values(relation, "sum").fold(Integer::from(0), |sum, value| {
            sum.add(&attribute::integer(value))
        })
    }

    /// `sum{relation}` of Approximates: the exact sum, rounded once, which is 0 of no tuples.
    pub fn sum_approximates(relation: &Relation) -> Approximate {
        defined(
            approximate::sum(values(relation, "sum").map(|value| *attribute::approximate(value))),
            "an Approximate",
        )
    }

    /// `avg{relation}`: the exact sum divided by the number of tuples, rounded once. There is
    /// none of no tuples, which is an error.
    pub fn avg(relation: &Relation) -> Approximate {
        if relation.cardinality() == 0 {
            fail("`avg` of a relation with no tuples has no value");
        }
        defined(
            approximate::average(
                values(relation, "avg").map(|value| *attribute::approximate(value)),
            ),
            "an Approximate",
        )
    }

    /// `max{relation}` of Integers.
    pub fn max_integer(relation: &Relation) -> Integer {
        attribute::integer(most(relation, "max", true))
    }

    /// `max{relation}` of Approximates.
    pub fn max_approximate(relation: &Relation) -> Approximate {
        *attribute::approximate(most(relation, "max", true))
    }

    /// `max{relation}` of Texts.
    pub fn max_text(relation: &Relation) -> Text {
        attribute::text(most(relation, "max", true)).clone()
    }

    /// `min{relation}` of Integers.
    pub fn min_integer(relation: &Relation) -> Integer {
        attribute::integer(most(relation, "min", false))
    }

    /// `min{relation}` of Approximates.
    pub fn min_approximate(relation: &Relation) -> Approximate {
        *attribute::approximate(most(relation, "min", false))
    }

    /// `min{relation}` of Texts.
    pub fn min_text(relation: &Relation) -> Text {
        attribute::text(most(relation, "min", false)).clone()
    }

    /// `all{relation}`: whether every tuple's `all` is true, which it is of no tuples.
    pub fn all(relation: &Relation) -> bool {
        values(relation, "all").all(|value| *attribute::boolean(value))
    }

    /// `any{relation}`: whether some tuple's `any` is true, which none is of no tuples.
    pub fn any(relation: &Relation) -> bool {
        values(relation, "any").any(|value| *attribute::boolean(value))
    }
}

/// The operators on Approximates, which the engine defines as PostgreSQL does for `double
/// precision` (see `detour_algebra::operators::approximate`).
pub mod approximate {
    use detour_algebra::Approximate;
    use detour_algebra::operators::approximate;

    use super::defined;

    /// Approximate `+`.
    #[inline]
    pub fn add(left: Approximate, right: Approximate) -> Approximate {
        defined(approximate::add(left, right), "an Approximate")
    }

    /// Approximate `-`, with two operands.
    #[inline]
    pub fn subtract(left: Approximate, right: Approximate) -> Approximate {
        defined(approximate::subtract(left, right), "an Approximate")
    }

    /// Approximate `-`, with one operand.
    #[inline]
    pub fn negate(operand: Approximate) -> Approximate {
        approximate::negate(operand)
    }

    /// Approximate `*`.
    #[inline]
    pub fn multiply(left: Approximate, right: Approximate) -> Approximate {
        defined(approximate::multiply(left, right), "an Approximate")
    }

    /// Approximate `/`.
    #[inline]
    pub fn divide(left: Approximate, right: Approximate) -> Approximate {
        defined(approximate::divide(left, right), "an Approximate")
    }

    /// Approximate `+{...}`: the exact sum of `operands`, rounded once.
    pub fn sum(operands: &[Approximate]) -> Approximate {
        defined(approximate::sum(operands.iter().copied()), "an Approximate")
    }

    /// Approximate `*{...}`: the exact product of `operands`, rounded once.
    pub fn product(operands: &[Approximate]) -> Approximate {
        defined(
            approximate::product(operands.iter().copied()),
            "an Approximate",
        )
    }

    /// `sqrt{operand}`.
    #[inline]
    pub fn sqrt(operand: Approximate) -> Approximate {
        defined(approximate::sqrt(operand), "an Approximate")
    }

    /// `sin{operand}`.
    #[inline]
    pub fn sin(operand: Approximate) -> Approximate {
        approximate::sin(operand)
    }

    /// `cos{operand}`.
    #[inline]
    pub fn cos(operand: Approximate) -> Approximate {
        approximate::cos(operand)
    }

    /// `atan2{y, x}`.
    #[inline]
    pub fn atan2(y: Approximate, x: Approximate) -> Approximate {
        defined(approximate::atan2(y, x), "an Approximate")
    }
}

/// The result of an operation whose results are `kind`, such as "an Integer", or the error that
/// halts the program if it has none.
#[inline]
fn defined<T>(result: Result<T, Undefined>, kind: &str) -> T {
    match result {
        Ok(value) => value,
        Err(Undefined::TooLarge) => fail(&format!("the result is too large for {kind}")),
        Err(Undefined::TooSmall) => fail(&format!("the result is too close to zero for {kind}")),
        Err(Undefined::DivisionByZero) => fail("division by zero"),
        Err(Undefined::NegativeSquareRoot) => fail("square root of a negative number"),
    }
}

/// Writes `line` and a line break to `out`.
fn put_line(out: &mut dyn Write, line: &str) -> io::Result<()> {
    out.write_all(line.as_bytes())?;
    out.write_all(b"\n")
}

/// Halts the program because of an error: writes `message` to standard error and ends the
/// process with a failure status. Every runtime error ends the program this way until rollback
/// is designed.
pub fn fail(message: &str) -> ! {
    // If even standard error can't be written to, there's nowhere left to report that, and the
    // failure status still tells the story.
    let _ = writeln!(io::stderr(), "error: {message}");

    process::exit(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_ends_with_a_line_break() {
        let mut out = Vec::new();
        put_line(&mut out, "Hello, world!").unwrap();
        assert_eq!(out, b"Hello, world!\n");
    }
}
