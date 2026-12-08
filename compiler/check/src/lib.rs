//! Checking a program against the prelude and against itself.
//!
//! The checker is relational. It gathers what the syntax trees of the prelude and the program
//! say into relations of facts, one relation per kind of fact (see [`facts`]). Each rule is
//! then a relational expression over those facts whose result is the set of violations of the
//! rule (see [`rules`]): a call to an unknown procedure, for example, is a call ◄AND► the
//! complement of the procedure names. Only turning violations into messages is plain Rust.
//!
//! Besides the problems, checking works out what the stages after it need: the operator each
//! call resolves to, the parameter each of its arguments goes to, the type of each local
//! variable, where a variable's value can be moved rather than copied, and the function each
//! function's name used as a value stands for, with the parameters something must give it. Those stages get the
//! syntax trees from here too, so that nothing is parsed or worked out twice.
//!
//! The checker works on whatever the parser managed to build, so a program with syntax errors
//! is still checked as far as it goes, and its diagnostics come back together with the
//! parser's, in source order.
//!
//! A program is checked against the prelude, which is trusted. The prelude can also be checked
//! on its own (see [`check_prelude`]), which is what the editor does when the prelude itself is
//! open.

mod facts;
mod rules;

use detour_algebra::{Attribute, Relation, Type, Value};
use std::collections::{HashMap, HashSet, VecDeque};

use detour_syntax::ast::{
    AttributeType, File, Item, Representation, Span, TypeDeclaration, TypeExpression,
};
use detour_syntax::parser::{Diagnostic, parse};

use crate::facts::{Aliases, Facts};
use crate::rules::Outcome;

/// Where the prelude's source is, so that tools can recognize it: the editor checks it as a
/// prelude rather than as a program.
pub const PRELUDE_PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../prelude/prelude.detour");

/// The prelude: the declarations every program can use without declaring them.
pub const PRELUDE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../prelude/prelude.detour"
));

/// The possible representations of the type called `ty`, among the types `files` declare, each
/// with the declaration of the type whose definition gives it: the type's own, in the order its
/// definition gives them, and then its supertypes', which are its too, nearer supertypes first,
/// each type's once, even in a cycle of supertypes, which the checker reports.
pub fn representations<'f>(
    files: &[&'f File],
    ty: &str,
) -> Vec<(&'f TypeDeclaration, &'f Representation)> {
    let mut declarations: HashMap<&str, &TypeDeclaration> = HashMap::new();
    for item in files.iter().flat_map(|file| &file.items) {
        if let Item::Type(declaration) = item {
            declarations
                .entry(declaration.name.text.as_str())
                .or_insert(declaration);
        }
    }

    let mut found = Vec::new();
    let mut seen: HashSet<&str> = HashSet::new();
    let mut waiting: VecDeque<&str> = VecDeque::from([ty]);
    while let Some(name) = waiting.pop_front() {
        if !seen.insert(name) {
            continue;
        }
        let Some(&declaration) = declarations.get(name) else {
            continue;
        };
        if let Some(definition) = &declaration.definition {
            for representation in &definition.representations {
                found.push((declaration, representation));
            }
        }
        waiting.extend(declaration.supertypes.iter().map(|s| s.text.as_str()));
    }
    found
}

/// The components of the possible representations that the type called `ty` has from its
/// supertypes, each name once, where [`representations`] first gives it. A subtype's constraint
/// of its own says by these which of its supertypes' values are its.
pub fn inherited_components<'f>(files: &[&'f File], ty: &str) -> Vec<&'f AttributeType> {
    let mut seen: HashSet<&str> = HashSet::new();
    representations(files, ty)
        .into_iter()
        .filter(|(declaration, _)| declaration.name.text != ty)
        .flat_map(|(_, representation)| &representation.components)
        .filter(|component| seen.insert(component.name.text.as_str()))
        .collect()
}

/// What checking a program produces.
pub struct Checked {
    /// Every problem, from the parser and the checker, in source order.
    pub diagnostics: Vec<Diagnostic>,
    /// `{call, file, operator}`: each call, statement or expression, that resolved to exactly
    /// one operator. `call` is the byte position of the name the call calls in the program,
    /// `file` is `"prelude"` or `"program"`, and `operator` is the byte position of the
    /// operator's name in that file.
    pub calls: Relation,
    /// `{argument, parameter}`: the parameter each argument of a resolved call goes to.
    /// `argument` is the byte position where the argument starts in the program.
    pub arguments: Relation,
    /// `{local, type}`: the type of each local or global variable, declared or inferred. `local`
    /// is the byte position of the variable's name in its declaration.
    pub locals: Relation,
    /// `{expression}`: the variables read for their values whose values can be moved rather
    /// than copied, since nothing needs them afterwards. `expression` is the byte position of
    /// the variable's name where it is read.
    pub moves: Relation,
    /// `{start, end, type}`: the type of every expression whose type is known, by the byte
    /// range of its text in the program. No two expressions have the same range.
    pub types: Relation,
    /// `{start, end, file, function}`: each operation whose operator calls a function, and the
    /// overload of that function its operands fit, and each function's name used as a value,
    /// and the function, by the byte range of the operation's or the name's text in the program.
    /// `file` is `"prelude"` or `"program"`, and `function` is the byte position of the
    /// function's name in that file.
    pub functions: Relation,
    /// `{start, end, attribute}`: what the join around each function used as a value, `not`,
    /// and `or` must give it, since the types have infinitely many values, by the byte range of
    /// its text in the program: a function's parameters, the attributes of a `not`'s operand,
    /// and the attributes that not every operand of an `or` has.
    pub needs: Relation,
    /// `{use, file, type}`: each use of a declared type's name, and the type. `use` is the byte
    /// position of the name where it is used in the checked file, `file` is `"prelude"` or
    /// `"program"`, and `type` is the byte position of the type's name in its declaration
    /// there.
    pub type_uses: Relation,
    /// `{type, component, uses}`: each component the checked file's type implementations
    /// define, and each component its definition's value uses, by name.
    pub definition_uses: Relation,
    /// `{type, component, solved}`: each component the checked file's type implementations
    /// define, and each component its definition can be worked out backwards for, given that one
    /// and the others it uses.
    pub solvable: Relation,
    /// `{type, component}`: the canonical components of each type with a definition, which the
    /// values whose most specific type it is hold: those its implementation names, those of its
    /// only possible representation, or its supertype's.
    pub canonical: Relation,
    /// The prelude's syntax tree.
    pub prelude: File,
    /// The program's syntax tree, as far as it parsed. It is empty when the prelude is checked
    /// on its own.
    pub program: File,
    /// What each alias of the prelude and the program stands for.
    aliases: Aliases,
}

/// The file a declaration is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Source {
    Prelude,
    Program,
}

/// Where something is declared: its file, and the byte position of its name there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub source: Source,
    pub position: usize,
}

impl Checked {
    /// The operator that the call whose name starts at `position` resolved to, if it
    /// resolved to exactly one.
    pub fn resolution(&self, position: usize) -> Option<Declaration> {
        declaration(&self.calls.and(&at("call", position)).ok()?, "operator")
    }

    /// The type whose name is used at `position`, or the alias.
    pub fn type_declaration(&self, position: usize) -> Option<Declaration> {
        declaration(&self.type_uses.and(&at("use", position)).ok()?, "type")
    }

    /// The canonical text of the type `ty` written in the prelude or the program: the text the
    /// checker knows it by, with each alias's name replaced by the type it stands for.
    pub fn type_text(&self, ty: &TypeExpression) -> String {
        self.aliases.text(ty)
    }

    /// The function that the operation whose text is the byte range `span` of the program
    /// calls, if its operator calls one and its operands fit one of the function's overloads,
    /// or that the name there stands for, if it is a function's name used as a value.
    pub fn function(&self, span: &Span) -> Option<Declaration> {
        declaration(&self.functions.and(&range(span)).ok()?, "function")
    }

    /// What the join around the function used as a value, `not`, or `or` whose text is the byte
    /// range `span` of the program must give it.
    pub fn needs(&self, span: &Span) -> Vec<String> {
        let Ok(found) = self.needs.and(&range(span)) else {
            return Vec::new();
        };
        let Some(at) = found.position("attribute") else {
            return Vec::new();
        };
        found
            .tuples()
            .iter()
            .filter_map(|tuple| match &tuple[at] {
                Value::Text(parameter) => Some(parameter.to_string()),
                _ => None,
            })
            .collect()
    }

    /// The components that the definition of `component` in the implementation of the type
    /// called `ty` uses, by name, in the order of their names.
    pub fn definition_uses(&self, ty: &str, component: &str) -> Vec<String> {
        let mut uses: Vec<String> = Vec::new();
        for tuple in self.definition_uses.tuples() {
            let text = |name: &str| match self.definition_uses.position(name).map(|at| &tuple[at]) {
                Some(Value::Text(text)) => text.to_string(),
                _ => String::new(),
            };
            if text("type") == ty && text("component") == component {
                uses.push(text("uses"));
            }
        }
        uses.sort();
        uses
    }

    /// The components that the definition of `component` in the implementation of the type
    /// called `ty` can be worked out backwards for, by name, in the order of their names.
    pub fn solvable(&self, ty: &str, component: &str) -> Vec<String> {
        let mut solved: Vec<String> = Vec::new();
        for tuple in self.solvable.tuples() {
            let text = |name: &str| match self.solvable.position(name).map(|at| &tuple[at]) {
                Some(Value::Text(text)) => text.to_string(),
                _ => String::new(),
            };
            if text("type") == ty && text("component") == component {
                solved.push(text("solved"));
            }
        }
        solved.sort();
        solved
    }

    /// The canonical components of the type called `ty`, by name, in the order of their names,
    /// which is the order its values hold them in.
    pub fn canonical(&self, ty: &str) -> Vec<String> {
        let mut canonical: Vec<String> = Vec::new();
        for tuple in self.canonical.tuples() {
            let text = |name: &str| match self.canonical.position(name).map(|at| &tuple[at]) {
                Some(Value::Text(text)) => text.to_string(),
                _ => String::new(),
            };
            if text("type") == ty {
                canonical.push(text("component"));
            }
        }
        canonical.sort();
        canonical
    }

    /// The type of the local or global variable whose name is at `position` in its declaration.
    pub fn local_type(&self, position: usize) -> Option<String> {
        let found = self.locals.and(&at("local", position)).ok()?;
        let tuple = found.tuples().first()?;
        match &tuple[found.position("type")?] {
            Value::Text(ty) => Some(ty.to_string()),
            _ => None,
        }
    }

    /// The type of the expression whose text is the byte range `span` of the program.
    pub fn expression_type(&self, span: &Span) -> Option<String> {
        let found = self.types.and(&range(span)).ok()?;
        let tuple = found.tuples().first()?;
        match &tuple[found.position("type")?] {
            Value::Text(ty) => Some(ty.to_string()),
            _ => None,
        }
    }

    /// Whether the variable read at `position` can be moved from rather than copied.
    pub fn moves(&self, position: usize) -> bool {
        self.moves
            .and(&at("expression", position))
            .is_ok_and(|found| found.cardinality() > 0)
    }

    /// The parameter that the argument starting at `position` goes to, if its call resolved.
    pub fn parameter(&self, position: usize) -> Option<String> {
        let found = self.arguments.and(&at("argument", position)).ok()?;
        let tuple = found.tuples().first()?;
        match &tuple[found.position("parameter")?] {
            Value::Text(parameter) => Some(parameter.to_string()),
            _ => None,
        }
    }
}

/// The declaration that the first tuple of `found` points at, by its `file` attribute and the
/// position in `attribute`.
fn declaration(found: &Relation, attribute: &str) -> Option<Declaration> {
    let tuple = found.tuples().first()?;
    let value = |name: &str| found.position(name).map(|at| &tuple[at]);

    let source = match value("file")? {
        Value::Text(file) if file.as_str() == facts::PRELUDE => Source::Prelude,
        _ => Source::Program,
    };
    let Value::Integer(position) = value(attribute)? else {
        return None;
    };

    Some(Declaration {
        source,
        position: *position as usize,
    })
}

/// The single-tuple relation `{start, end}`, for looking an expression up by its text.
fn range(span: &Span) -> Relation {
    Relation::new(
        vec![
            Attribute::new("start", Type::Integer),
            Attribute::new("end", Type::Integer),
        ],
        [vec![
            Value::from(span.start as i64),
            Value::from(span.end as i64),
        ]],
    )
    .expect("two integers of the attributes' own type")
}

/// The single-tuple relation `{attribute: position}`, for looking something up by position.
fn at(attribute: &str, position: usize) -> Relation {
    Relation::new(
        vec![Attribute::new(attribute, Type::Integer)],
        [vec![Value::from(position as i64)]],
    )
    .expect("one integer of the attribute's own type")
}

/// Checks `program` against the prelude and itself.
pub fn check(program: &str) -> Checked {
    check_with(PRELUDE, program)
}

/// Checks `program` against `prelude` instead of the real prelude. Only a prelude can declare
/// built-ins, so this is how tests give a program built-ins of their own.
pub fn check_with(prelude: &str, program: &str) -> Checked {
    let prelude = parse(prelude);
    debug_assert!(
        prelude.diagnostics.is_empty(),
        "the prelude doesn't parse: {:?}",
        prelude.diagnostics
    );

    let program = parse(program);
    checked(prelude.file, Some(program.file), program.diagnostics)
}

/// Checks a prelude on its own, as the editor does when the prelude itself is open.
///
/// The prelude is checked by the same rules as a program, with two differences. Declaring
/// built-ins is what a prelude is for. Its `program` declaration says what the runtime supplies
/// rather than where a program starts, so there is at most one, and it has no body.
pub fn check_prelude(prelude: &str) -> Checked {
    let prelude = parse(prelude);
    checked(prelude.file, None, prelude.diagnostics)
}

/// Checks the program, or without one, the prelude on its own. `diagnostics` are the parser's,
/// for the file being checked.
fn checked(prelude: File, program: Option<File>, mut diagnostics: Vec<Diagnostic>) -> Checked {
    // A relational operation can only fail here if the checker itself is wrong, since every
    // relation it works on is one it built. Such a failure is reported rather than allowed to
    // bring down the editor, and nothing is taken to have resolved.
    let files: Vec<&File> = [Some(&prelude), program.as_ref()]
        .into_iter()
        .flatten()
        .collect();
    let aliases = Aliases::new(&files);
    let constant_types = match &program {
        Some(_) => constant_types(&prelude),
        None => HashMap::new(),
    };
    let gathered = Facts::gather(&prelude, program.as_ref(), &aliases, &constant_types)
        .and_then(|f| rules::apply(&f));
    let outcome = gathered.unwrap_or_else(|error| Outcome {
        diagnostics: vec![Diagnostic {
            span: 0..0,
            message: format!("internal error in the checker: {error}"),
        }],
        calls: empty(&[
            ("call", Type::Integer),
            ("file", Type::Text),
            ("operator", Type::Integer),
        ]),
        arguments: empty(&[("argument", Type::Integer), ("parameter", Type::Text)]),
        locals: empty(&[("local", Type::Integer), ("type", Type::Text)]),
        moves: empty(&[("expression", Type::Integer)]),
        types: empty(&[
            ("start", Type::Integer),
            ("end", Type::Integer),
            ("type", Type::Text),
        ]),
        functions: empty(&[
            ("start", Type::Integer),
            ("end", Type::Integer),
            ("file", Type::Text),
            ("function", Type::Integer),
        ]),
        needs: empty(&[
            ("start", Type::Integer),
            ("end", Type::Integer),
            ("attribute", Type::Text),
        ]),
        type_uses: empty(&[
            ("use", Type::Integer),
            ("file", Type::Text),
            ("type", Type::Integer),
        ]),
        definition_uses: empty(&[
            ("type", Type::Text),
            ("component", Type::Text),
            ("uses", Type::Text),
        ]),
        solvable: empty(&[
            ("type", Type::Text),
            ("component", Type::Text),
            ("solved", Type::Text),
        ]),
        canonical: empty(&[("type", Type::Text), ("component", Type::Text)]),
    });
    diagnostics.extend(outcome.diagnostics);

    diagnostics.sort_by(|a, b| {
        (a.span.start, a.span.end, &a.message).cmp(&(b.span.start, b.span.end, &b.message))
    });
    diagnostics.dedup();

    Checked {
        diagnostics,
        calls: outcome.calls,
        arguments: outcome.arguments,
        locals: outcome.locals,
        moves: outcome.moves,
        types: outcome.types,
        functions: outcome.functions,
        needs: outcome.needs,
        type_uses: outcome.type_uses,
        definition_uses: outcome.definition_uses,
        solvable: outcome.solvable,
        canonical: outcome.canonical,
        prelude,
        program: program.unwrap_or_default(),
        aliases,
    }
}

/// The types of `prelude`'s constants declared without one, by name. A program is checked
/// against what the prelude declares, not against how the prelude works out its constants'
/// values, so those types are what the prelude checked on its own gives them. By convention the
/// prelude writes every type out, so that it reads easily, and then this has nothing to check.
fn constant_types(prelude: &File) -> HashMap<String, String> {
    let untyped: Vec<(&str, usize)> = prelude
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Constant(constant) if constant.ty.is_none() => {
                Some((constant.name.text.as_str(), constant.name.span.start))
            }
            _ => None,
        })
        .collect();
    if untyped.is_empty() {
        return HashMap::new();
    }

    let own = checked(prelude.clone(), None, Vec::new());
    untyped
        .into_iter()
        .filter_map(|(name, start)| Some((name.to_owned(), own.local_type(start)?)))
        .collect()
}

/// An empty relation with the given heading.
fn empty(heading: &[(&str, Type)]) -> Relation {
    let layout = heading
        .iter()
        .map(|(name, ty)| Attribute::new(name, ty.clone()))
        .collect();

    Relation::new(layout, Vec::<Vec<Value>>::new()).expect("a heading without duplicates")
}
