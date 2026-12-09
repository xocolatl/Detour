//! The checker's rules, each a relational expression over the facts whose result is the set of
//! the rule's violations.
//!
//! The rules cover what the language has so far:
//!
//! - only the prelude declares built-ins, so a program's operators all have bodies and its types
//!   all have definitions;
//! - every type a heading names exists, and no two types share a name;
//! - no heading names two parameters alike, and a function's parameters are all `const`;
//! - the program has exactly one `program` declaration, with a body, and its heading asks only
//!   for what the prelude's `program` says the runtime supplies, declared the same way;
//! - every variable a statement uses is in scope, a local variable or constant from the
//!   statement after its declaration, and no two variables or constants in a routine share a
//!   name;
//! - a local variable's value, if it is declared with one, has its declared type;
//! - every call names an operator of its kind, a `call` statement a procedure and a call
//!   expression a function, and its arguments fit exactly one of the operators of that kind
//!   with that name;
//! - a function's body ends with its result, a value of its result type, and calls no
//!   procedure;
//! - only a variable that may be changed is passed as `var` or `out`, and no variable is passed
//!   that way twice in one call;
//! - only a variable that may be changed is assigned, and only a value of its type, which rules
//!   out constants and `const` parameters;
//! - a variable has a value before it is read, and an `out` parameter has one before its
//!   procedure returns or the program ends;
//! - `tclose` takes a relation with two attributes of the same type;
//! - `image` takes a relation where a tuple is in scope, which shares attributes with it;
//! - `and`, `or`, `xor`, `not`, and `implies` take relations, of any types, which give each
//!   attribute they share one type, and the unions take relations with the same attributes;
//! - every operator calls a function that is declared, a program's overloads of those
//!   functions take a type the program declares, and every operand has a type its operator
//!   takes;
//! - a function's name used as a value names exactly one function, which stands for a relation;
//! - the join around each function used as a value, `not`, `implies`, `or`, `xor`, and union
//!   gives it every attribute it needs whose type has infinitely many values, so that it has
//!   finitely many tuples.
//!
//! The same rules check the prelude when it is checked on its own, as the editor does when the
//! prelude itself is open, with two differences: declaring built-ins is what the prelude is
//! for, and its `program` declaration says what the runtime supplies rather than where a
//! program starts, so it has no body.
//!
//! Besides the violations, the rules work out what the stages after checking need: which
//! operator each call resolves to, the type of each local variable, and where a variable's value
//! can be moved rather than copied.
//!
//! An operator other than the language's own calls the function that the table of symbols
//! names, such as `add` for `+`, passing its operands as the parameters `left` and `right`, or
//! `operand`. The overloads of that function are the types the operator takes.
//!
//! Fitting arguments to a heading follows the language's rules. A named argument goes to the
//! parameter of that name. An unnamed variable goes to the parameter named like it, if there is
//! one: `{line}` is shorthand for `{line: line}`. Otherwise an unnamed argument goes to the only
//! parameter of a heading that has one, provided it is the call's only argument. A heading fits
//! when every argument goes to exactly one parameter, every parameter gets exactly one argument,
//! and the types and modes agree.
//!
//! The expressions are written with the operators as methods (see `detour_algebra`), so that
//! each reads in the order it is worked out: `f.parameters.project(&["routine"])?.and(...)?`.

use std::collections::{BTreeMap, BTreeSet};

use detour_algebra::{Attribute, Error, Relation, Relconst, Tuple, Type, Value};
use detour_syntax::ast::{
    Generator, Span, TypeExpression, open_relation_type, procedure_type, relation_type, tuple_type,
};
use detour_syntax::parser::{Diagnostic, parse_type};

use crate::facts::{Facts, PRELUDE, PROGRAM, heading_of};

/// What applying the rules produces: the violations, and the calls that resolved.
pub(crate) struct Outcome {
    pub diagnostics: Vec<Diagnostic>,
    /// `{call, file, operator}`, as described for [`crate::Checked::calls`].
    pub calls: Relation,
    /// `{argument, parameter}`, as described for [`crate::Checked::arguments`].
    pub arguments: Relation,
    /// `{local, type}`, as described for [`crate::Checked::locals`].
    pub locals: Relation,
    /// `{expression}`, as described for [`crate::Checked::moves`].
    pub moves: Relation,
    /// `{start, end, type}`, as described for [`crate::Checked::types`].
    pub types: Relation,
    /// `{start, end, file, function}`, as described for [`crate::Checked::functions`].
    pub functions: Relation,
    /// `{start, end, attribute}`, as described for [`crate::Checked::needs`].
    pub needs: Relation,
    /// `{use, file, type}`, as described for [`crate::Checked::type_uses`].
    pub type_uses: Relation,
    /// `{type, component, uses}`, as described for [`crate::Checked::definition_uses`].
    pub definition_uses: Relation,
    /// `{type, component, solved}`, as described for [`crate::Checked::solvable`].
    pub solvable: Relation,
    /// `{type, component}`, as described for [`crate::Checked::canonical`].
    pub canonical: Relation,
}

pub(crate) fn apply(f: &Facts) -> Result<Outcome, Error> {
    let mut found = Vec::new();
    let catalog = Catalog::new(f)?;
    let bindings = Bindings::gather(f)?;
    let v = Variables::work_out(f, &catalog, &bindings)?;
    builtins(f, &mut found)?;
    open_headings(f, &mut found)?;
    holes(f, &mut found)?;
    types(f, &mut found)?;
    parameters(f, &mut found)?;
    program(f, &mut found)?;
    literals(f, &mut found)?;
    operations(f, &v, &catalog, &mut found)?;
    nary_operations(f, &v, &catalog, &mut found)?;
    conditionals(f, &v, &mut found)?;
    scope(f, &v, &mut found)?;
    locals(f, &v, &mut found)?;
    assignments(f, &v, &mut found)?;
    globals(f, &v, &mut found)?;
    keys(f, &v, &mut found)?;
    definite_assignment(f, &v, &mut found)?;
    function_bodies(f, &v, &mut found)?;
    relation_literals(f, &v, &mut found)?;
    extractions(f, &v, &mut found)?;
    definitions(f, &v, &mut found)?;
    let (definition_uses, solvable, canonical) = implementations(f, &v, &catalog, &mut found)?;
    memberships(f, &v, &mut found)?;
    shorthand_operands(f, &v, &mut found)?;
    relational_chain(f, &v, &mut found)?;
    combinations(f, &v, &mut found)?;
    restrictions(f, &v, &mut found)?;
    negations(f, &v, &mut found)?;
    images(f, &v, &mut found)?;
    function_values(f, &v, &mut found)?;
    let finiteness = Finiteness::work_out(f, &v)?;
    infinite_relations(f, &v, &finiteness, &mut found)?;
    let (calls, arguments, resolved) = calls(f, &v, &bindings, &mut found)?;

    // The stages after checking find local variables and expressions in the syntax trees by
    // where they start, in the file checked: the prelude's constants are declared in another.
    /*
        const locals: Relation {local: Integer, type: Text} =
            join{
                union{f.locals project {declaration}, f.globals project {declaration}},
                v.types,
                f.declarations,
            }
            where file = f.checked
            project {start as local, type};
    */
    let locals = f
        .locals
        .project(&["declaration"])?
        .or(&f.globals.project(&["declaration"])?)?
        .and(&v.types)?
        .and(
            &f.declarations
                .and(&constant("file", f.checked))?
                .project(&["declaration", "start"])?,
        )?
        .project(&["start", "type"])?
        .rename("start", "local")?;
    /*
        const moves: Relation {expression: Integer} =
            moves{f, v}
            join f.expression_spans
            project {start as expression};
    */
    let moves = moves(f, &v)?
        .and(&f.expression_spans.project(&["expression", "start"])?)?
        .project(&["start"])?
        .rename("start", "expression")?;

    /*
        const types: Relation {start: Integer, end: Integer, type: Text} =
            v.expression_types
            join f.expression_spans
            project {start, end, type};
    */
    let types = v
        .expression_types
        .and(&f.expression_spans)?
        .project(&["start", "end", "type"])?;

    // The function each operation calls is the overload its operands fit, which is the routine
    // its signature is numbered as, and the same goes for an operator applied to a list of
    // operands, which calls it on each operand in turn. The language's own operators call none.
    // A function's name used as a value stands for the function.
    /*
        const applied: Relation {expression: Integer, signature: Integer} =
            union{
                fitting{f, catalog, types: v.expression_types}
                    join f.operations
                    matching f.symbols
                    project {expression, signature},
                nary_signatures{f, catalog, types: v.expression_types}
                    matching (f.nary matching (f.symbols where arity = 2))
                    project {expression, signature},
                v.function_values.resolved project {expression, routine as signature},
            };

        const functions: Relation {start: Integer, end: Integer, file: Text, function: Integer} =
            applied
            join (f.declarations project {declaration as signature, file, start as function})
            join f.expression_spans
            project {start, end, file, function};
    */
    let applied = fitting(f, &catalog, &v.expression_types)?
        .and(&f.operations.and(&f.symbols)?.project(&["expression"])?)?
        .project(&["expression", "signature"])?
        .or(&nary_signatures(f, &catalog, &v.expression_types)?
            .and(
                &f.nary
                    .and(
                        &f.symbols
                            .and(&constant("arity", 2))?
                            .project(&["operator"])?,
                    )?
                    .project(&["expression"])?,
            )?
            .project(&["expression", "signature"])?)?
        .or(&v
            .function_values
            .resolved
            .project(&["expression", "routine"])?
            .rename("routine", "signature")?)?;
    constants_from_themselves(f, &v, &applied, &resolved, &mut found)?;
    let functions = applied
        .rename("signature", "declaration")?
        .and(&f.declarations.project(&["declaration", "file", "start"])?)?
        .rename("start", "function")?
        .and(&f.expression_spans)?
        .project(&["start", "end", "file", "function"])?;

    /*
        const needs: Relation {start: Integer, end: Integer, attribute: Text} =
            finiteness.needs join f.expression_spans project {start, end, attribute};
    */
    let needs =
        finiteness
            .needs
            .and(&f.expression_spans)?
            .project(&["start", "end", "attribute"])?;

    // Each use of a type's name, or an alias's, and where the type or the alias is declared.
    /*
        const type_uses: Relation {use: Integer, file: Text, type: Integer} =
            f.type_uses
            join f.use_spans
            project {start as use, type as name}
            join ((f.types union f.aliases)
                join f.declarations
                project {type as name, file, start as type})
            project {use, file, type};
    */
    let declared = f
        .types
        .or(&f.aliases)?
        .and(&f.declarations.project(&["declaration", "file", "start"])?)?
        .project(&["type", "file", "start"])?
        .rename_all(&[("type", "name"), ("start", "type")])?;
    let type_uses = f
        .type_uses
        .and(&f.use_spans)?
        .project(&["start", "type"])?
        .rename_all(&[("start", "use"), ("type", "name")])?
        .and(&declared)?
        .project(&["use", "file", "type"])?;

    Ok(Outcome {
        diagnostics: found,
        calls,
        arguments,
        locals,
        moves,
        types,
        functions,
        needs,
        type_uses,
        definition_uses,
        solvable,
        canonical,
    })
}

/// Built-ins declared in the program. Only the prelude declares built-ins, since nothing would
/// implement one that a program declared.
fn builtins(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    if f.checked == PRELUDE {
        return Ok(());
    }

    /*
        const operators: Relation {
            declaration: Integer, name: Text, file: Text, start: Integer, end: Integer,
        } = f.operators
            project {routine as declaration, name}
            join f.declarations
            where file = f.checked;

        const bodiless: Relation {
            declaration: Integer, name: Text, file: Text, start: Integer, end: Integer,
        } = operators
            not matching (f.bodies rename {routine as declaration})
            not matching (f.selectors project {routine as declaration});
    */
    let operators = in_checked(
        &f.operators
            .project(&["routine", "name"])?
            .rename("routine", "declaration")?,
        f,
    )?;
    let bodiless = operators
        .and_not(&f.bodies.rename("routine", "declaration")?)?
        .and_not(
            &f.selectors
                .project(&["routine"])?
                .rename("routine", "declaration")?,
        )?;
    report(found, &bodiless, |row| {
        format!(
            "`{}` has no body; only the prelude declares built-in operators",
            row.text("name")
        )
    });

    // A type a program declares without a definition has no selector of its own, and nothing
    // else could make a value of it. Without supertypes, its values are its subtypes': it is a
    // dummy type, which needs a subtype, or it has no values at all. With several, they are the
    // values its supertypes have in common (see `definitions`). With one, they would be all of
    // that supertype's, so a type with possible representations needs a constraint of its own to
    // be a subtype's, and a subtype of another type without a definition isn't supported yet.
    /*
        const undefined: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = f.types
            not matching f.defined
            join f.declarations
            where file = f.checked;

        const empty: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = undefined
            not matching f.supertypes
            not matching (f.supertypes project {supertype as type});

        const single: Relation {type: Text, supertype: Text} =
            f.supertypes
            not matching (f.supertypes where count{f.supertypes{type}} > 1);

        const whole: Relation {
            type: Text, supertype: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = undefined join single matching (f.selectors project {type as supertype});

        const unsupported: Relation {
            type: Text, supertype: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = undefined join single not matching (f.selectors project {type as supertype});
    */
    let undefined = in_checked(&f.types.and_not(&f.defined)?, f)?;
    let empty = undefined
        .and_not(&f.supertypes.project(&["type"])?)?
        .and_not(
            &f.supertypes
                .project(&["supertype"])?
                .rename("supertype", "type")?,
        )?;
    report(found, &empty, |row| {
        format!(
            "`{}` has no definition and no subtypes, so it has no values",
            row.text("type")
        )
    });
    let single = f
        .supertypes
        .and_not(&more_than_one(&f.supertypes, "supertype", &["type"])?)?;
    let represented = f
        .selectors
        .project(&["type"])?
        .rename("type", "supertype")?;
    let whole = undefined.and(&single)?.and(&represented)?;
    report(found, &whole, |row| {
        format!(
            "`{}` would have every value of `{}`, its only supertype, so it needs a definition \
             with a constraint of its own",
            row.text("type"),
            row.text("supertype")
        )
    });
    let unsupported = undefined.and(&single)?.and_not(&represented)?;
    report(found, &unsupported, |row| {
        format!(
            "`{}` has a supertype but no definition, which a program's types can't have yet",
            row.text("type")
        )
    });

    Ok(())
}

/// `...` in a heading, for any other attributes, is for the parameters of the prelude's functions,
/// for now. Only the checked file's headings are gathered.
fn open_headings(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const misplaced: Relation {use: Integer, place: Text, start: Integer, end: Integer} =
            if f.checked = "prelude"
            then f.open_headings where place <> "function parameter" join f.use_spans
            else f.open_headings join f.use_spans;
    */
    let open_headings = if f.checked == PRELUDE {
        f.open_headings
            .and_not(&constant("place", "function parameter"))?
    } else {
        f.open_headings.clone()
    };
    let misplaced = open_headings.and(&f.use_spans)?;
    report(found, &misplaced, |_| {
        "`...` is only for the parameters of the prelude's functions, for now".to_owned()
    });
    Ok(())
}

/// Type variables, `type T`, and parameters' headings, `heading of p`, are for the signatures of
/// the prelude's functions, and an attribute named `_`, for one of any name, for their
/// parameters, for now. Only the checked file's are gathered. A type variable in a function's
/// result must be in one of its parameters too, since the arguments are what give it a type, and
/// a heading must be a parameter's, since its argument is what gives it one.
fn holes(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const signature: Relation {place: Text} =
            Relation{ {place: "function parameter"}, {place: "result"} };

        const misplaced_variables: Relation {
            use: Integer, variable: Text, place: Text, start: Integer, end: Integer,
        } = if f.checked = "prelude"
            then f.type_variables not matching signature join f.use_spans
            else f.type_variables join f.use_spans;

        const misplaced_names: Relation {use: Integer, place: Text, start: Integer, end: Integer} =
            if f.checked = "prelude"
            then f.any_names where place <> "function parameter" join f.use_spans
            else f.any_names join f.use_spans;
    */
    let (variables, names) = if f.checked == PRELUDE {
        let signature = constant("place", "function parameter").or(&constant("place", "result"))?;
        (
            f.type_variables.and_not(&signature)?,
            f.any_names
                .and_not(&constant("place", "function parameter"))?,
        )
    } else {
        (f.type_variables.clone(), f.any_names.clone())
    };
    report(found, &variables.and(&f.use_spans)?, |row| {
        if row.text("variable").starts_with("heading of ") {
            "`heading of` is only for the signatures of the prelude's functions, for now".to_owned()
        } else {
            "type variables are only for the signatures of the prelude's functions, for now"
                .to_owned()
        }
    });
    report(found, &names.and(&f.use_spans)?, |_| {
        "`_` is only for the parameters of the prelude's functions, for now".to_owned()
    });

    // A routine's parameters give its type variables types, and each its own heading.
    /*
        const given: Relation {routine: Integer, variable: Text} = union{
            f.parameters join variables_of_types{f.parameters project {type}}
                project {routine, variable},
            headings_of_parameters{f.parameters project {routine, parameter}},
        };

        const unbound: Relation {
            declaration: Integer, variable: Text, file: Text, start: Integer, end: Integer,
        } = union{
            f.results join variables_of_types{f.results project {type}},
            f.parameters join variables_of_types{f.parameters project {type}},
        }
            project {routine as declaration, variable}
            not matching (given rename {routine as declaration})
            join f.declarations
            where file = f.checked;
    */
    let given = f
        .parameters
        .and(&variables_of_types(&f.parameters.project(&["type"])?)?)?
        .project(&["routine", "variable"])?
        .or(&headings_of_parameters(
            &f.parameters.project(&["routine", "parameter"])?,
        )?)?;
    let used = |declared: &Relation| -> Result<Relation, Error> {
        declared
            .and(&variables_of_types(&declared.project(&["type"])?)?)?
            .project(&["routine", "variable"])
    };
    let unbound = used(&f.results)?
        .or(&used(&f.parameters)?)?
        .and_not(&given)?
        .rename("routine", "declaration")?;
    report(found, &in_checked(&unbound, f)?, |row| {
        let variable = row.text("variable");
        match variable.strip_prefix("heading of ") {
            Some(parameter) => {
                format!("there is no parameter `{parameter}` to take a heading from")
            }
            None => {
                format!(
                    "`type {variable}` must be in a parameter's type too, which gives it its type"
                )
            }
        }
    });

    Ok(())
}

/// Whether `ty` has type variables or attributes named `_` in it, at any depth: holes, which an
/// argument fills.
fn has_holes(ty: &TypeExpression) -> bool {
    match ty {
        TypeExpression::Named(_) => false,
        TypeExpression::Variable { .. } | TypeExpression::HeadingOf { .. } => true,
        TypeExpression::Relation { heading, .. } => heading
            .iter()
            .any(|attribute| attribute.name.text == "_" || has_holes(&attribute.ty)),
        TypeExpression::Procedure { heading, .. } | TypeExpression::Tuple { heading, .. } => {
            heading.iter().any(|attribute| has_holes(&attribute.ty))
        }
    }
}

/// `{type}`: those of the `type`s of `types` that have holes (see [`has_holes`]).
fn holed_types(types: &Relation) -> Result<Relation, Error> {
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        let ty = row.text("type");
        if parse_type(ty).is_some_and(|parsed| has_holes(&parsed)) {
            rows.push(vec![ty.into()]);
        }
    }
    Relation::new(vec![Attribute::new("type", Type::Text)], rows)
}

/// What [`matched_types`] finds.
struct Matched {
    /// `{parameter_type, type}`: the pairs whose parameter type has type variables or `_`.
    patterned: Relation,
    /// `{parameter_type, type}`: those whose argument type matches the parameter type.
    matching: Relation,
    /// `{parameter_type, type, variable, given}`: the type each matching argument type gives
    /// each type variable in its parameter type.
    given: Relation,
}

/// Matches each argument type, `type`, of `pairs` (`{parameter_type, type}`) against its
/// parameter type, where that has type variables or `_` in it. A type variable matches any type,
/// and is given it; another parameter's heading matches a relation type or a tuple type, as it is
/// written with, and is given its heading, as the tuple type of it, which the other parameter's
/// argument must give it too (see [`Bindings::given`]); an attribute named `_` matches a
/// heading's only attribute, whatever its name; `...` matches any other attributes; and anything
/// else must be the same. One variable must be given one type, or one heading, wherever it is in
/// a parameter type.
fn matched_types(pairs: &Relation) -> Result<Matched, Error> {
    /// Whether `actual` matches `pattern`, adding to `given` what it gives the variables.
    fn matches(
        pattern: &TypeExpression,
        actual: &str,
        given: &mut BTreeMap<String, String>,
    ) -> bool {
        match pattern {
            TypeExpression::Named(name) => name.text == actual,
            // A procedure type matches one with the same parameters, of matching types, and a
            // tuple type one with the same attributes.
            TypeExpression::Procedure { heading, .. } | TypeExpression::Tuple { heading, .. } => {
                let parameters = match (pattern, parse_type(actual)) {
                    (
                        TypeExpression::Procedure { .. },
                        Some(TypeExpression::Procedure { heading, .. }),
                    )
                    | (TypeExpression::Tuple { .. }, Some(TypeExpression::Tuple { heading, .. })) => {
                        heading
                    }
                    _ => return false,
                };
                parameters.len() == heading.len()
                    && heading.iter().all(|wanted| {
                        parameters
                            .iter()
                            .find(|parameter| parameter.name.text == wanted.name.text)
                            .is_some_and(|parameter| {
                                matches(&wanted.ty, &parameter.ty.text(), given)
                            })
                    })
            }
            TypeExpression::Variable { name, .. } => match given.get(&name.text) {
                Some(earlier) => earlier == actual,
                None => {
                    given.insert(name.text.clone(), actual.to_owned());
                    true
                }
            },
            // The relations with no attributes are written `Boolean`.
            TypeExpression::HeadingOf {
                generator,
                parameter,
                ..
            } => {
                let heading = match (generator, parse_type(actual)) {
                    (
                        Generator::Relation,
                        Some(TypeExpression::Relation {
                            heading,
                            others: None,
                            ..
                        }),
                    )
                    | (Generator::Tuple, Some(TypeExpression::Tuple { heading, .. })) => heading,
                    (Generator::Relation, _) if actual == "Boolean" => Vec::new(),
                    _ => return false,
                };
                let heading = tuple_type(
                    heading
                        .iter()
                        .map(|attribute| (attribute.name.text.clone(), attribute.ty.text())),
                );
                let key = heading_of(&parameter.text);
                match given.get(&key) {
                    Some(earlier) => *earlier == heading,
                    None => {
                        given.insert(key, heading);
                        true
                    }
                }
            }
            TypeExpression::Relation {
                heading, others, ..
            } => {
                // The relations with no attributes are written `Boolean`.
                let attributes = match parse_type(actual) {
                    Some(TypeExpression::Relation {
                        heading,
                        others: None,
                        ..
                    }) => heading,
                    _ if actual == "Boolean" => Vec::new(),
                    _ => return false,
                };
                if let [only] = heading.as_slice()
                    && only.name.text == "_"
                {
                    return match attributes.as_slice() {
                        [sole] => matches(&only.ty, &sole.ty.text(), given),
                        _ => false,
                    };
                }
                if others.is_none() && attributes.len() != heading.len() {
                    return false;
                }
                heading.iter().all(|wanted| {
                    attributes
                        .iter()
                        .find(|attribute| attribute.name.text == wanted.name.text)
                        .is_some_and(|attribute| matches(&wanted.ty, &attribute.ty.text(), given))
                })
            }
        }
    }

    let mut patterned: Vec<Vec<Value>> = Vec::new();
    let mut matching: Vec<Vec<Value>> = Vec::new();
    let mut given_rows: Vec<Vec<Value>> = Vec::new();
    for tuple in pairs.tuples() {
        let row = Row {
            relation: pairs,
            tuple,
        };
        let (parameter_type, ty) = (row.text("parameter_type"), row.text("type"));
        let Some(pattern) = parse_type(parameter_type).filter(has_holes) else {
            continue;
        };
        patterned.push(vec![parameter_type.into(), ty.into()]);
        let mut given = BTreeMap::new();
        if matches(&pattern, ty, &mut given) {
            matching.push(vec![parameter_type.into(), ty.into()]);
            for (variable, bound) in given {
                given_rows.push(vec![
                    parameter_type.into(),
                    ty.into(),
                    variable.into(),
                    bound.into(),
                ]);
            }
        }
    }

    let pair = || {
        vec![
            Attribute::new("parameter_type", Type::Text),
            Attribute::new("type", Type::Text),
        ]
    };
    let mut given_heading = pair();
    given_heading.push(Attribute::new("variable", Type::Text));
    given_heading.push(Attribute::new("given", Type::Text));
    Ok(Matched {
        patterned: Relation::new(pair(), patterned)?,
        matching: Relation::new(pair(), matching)?,
        given: Relation::new(given_heading, given_rows)?,
    })
}

/// `{expression, type}`: the type of each of `results` (`{call, candidate, expression, type}`),
/// whose types have type variables, with each variable replaced by the type `given`
/// (`{call, candidate, variable, given}`) gives it in that call. A result whose variables aren't
/// each given one type has none.
fn instantiated(results: &Relation, given: &Relation) -> Result<Relation, Error> {
    fn replaced(ty: &TypeExpression, given: &BTreeMap<String, Vec<String>>) -> Option<String> {
        match ty {
            TypeExpression::Named(name) => Some(name.text.clone()),
            TypeExpression::Variable { name, .. } => match given.get(&name.text)?.as_slice() {
                [only] => Some(only.clone()),
                _ => None,
            },
            // A heading is given as the tuple type of it.
            TypeExpression::HeadingOf {
                generator,
                parameter,
                ..
            } => {
                let [heading] = given.get(&heading_of(&parameter.text))?.as_slice() else {
                    return None;
                };
                match (generator, parse_type(heading)?) {
                    (Generator::Tuple, _) => Some(heading.clone()),
                    (Generator::Relation, TypeExpression::Tuple { heading, .. }) => {
                        Some(relation_type(heading.iter().map(|attribute| {
                            (attribute.name.text.clone(), attribute.ty.text())
                        })))
                    }
                    (Generator::Relation, _) => None,
                }
            }
            TypeExpression::Relation {
                heading, others, ..
            } => {
                let attributes = heading
                    .iter()
                    .map(|attribute| {
                        Some((attribute.name.text.clone(), replaced(&attribute.ty, given)?))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(if others.is_some() {
                    open_relation_type(attributes)
                } else {
                    relation_type(attributes)
                })
            }
            TypeExpression::Procedure { heading, .. } => {
                let parameters = heading
                    .iter()
                    .map(|parameter| {
                        Some((parameter.name.text.clone(), replaced(&parameter.ty, given)?))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(procedure_type(parameters))
            }
            TypeExpression::Tuple { heading, .. } => {
                let attributes = heading
                    .iter()
                    .map(|attribute| {
                        Some((attribute.name.text.clone(), replaced(&attribute.ty, given)?))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(tuple_type(attributes))
            }
        }
    }

    let mut by_call: BTreeMap<(i64, i64), BTreeMap<String, Vec<String>>> = BTreeMap::new();
    for tuple in given.tuples() {
        let row = Row {
            relation: given,
            tuple,
        };
        by_call
            .entry((row.integer("call"), row.integer("candidate")))
            .or_default()
            .entry(row.text("variable").to_owned())
            .or_default()
            .push(row.text("given").to_owned());
    }

    let none = BTreeMap::new();
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in results.tuples() {
        let row = Row {
            relation: results,
            tuple,
        };
        let variables = by_call
            .get(&(row.integer("call"), row.integer("candidate")))
            .unwrap_or(&none);
        if let Some(ty) = parse_type(row.text("type")).and_then(|ty| replaced(&ty, variables)) {
            rows.push(vec![row.integer("expression").into(), ty.into()]);
        }
    }
    Relation::new(
        vec![
            Attribute::new("expression", Type::Integer),
            Attribute::new("type", Type::Text),
        ],
        rows,
    )
}

/// `{routine, variable}`: for each of `parameters` (`{routine, parameter}`), its heading, as the
/// variables of types know it (see [`heading_of`]).
fn headings_of_parameters(parameters: &Relation) -> Result<Relation, Error> {
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in parameters.tuples() {
        let row = Row {
            relation: parameters,
            tuple,
        };
        rows.push(vec![
            row.integer("routine").into(),
            heading_of(row.text("parameter")).into(),
        ]);
    }
    Relation::new(
        vec![
            Attribute::new("routine", Type::Integer),
            Attribute::new("variable", Type::Text),
        ],
        rows,
    )
}

/// `{parameter, type, variable, given}`: for each of `arguments` (`{parameter, type}`) of a
/// relation type, a Boolean among them, or a tuple type, the heading it gives its parameter's
/// `heading of`, as the tuple type of the heading.
fn headings_of_arguments(arguments: &Relation) -> Result<Relation, Error> {
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in arguments.tuples() {
        let row = Row {
            relation: arguments,
            tuple,
        };
        let (parameter, ty) = (row.text("parameter"), row.text("type"));
        let heading = match parse_type(ty) {
            Some(TypeExpression::Relation {
                heading,
                others: None,
                ..
            })
            | Some(TypeExpression::Tuple { heading, .. }) => heading,
            _ if ty == "Boolean" => Vec::new(),
            _ => continue,
        };
        let given = tuple_type(
            heading
                .iter()
                .map(|attribute| (attribute.name.text.clone(), attribute.ty.text())),
        );
        rows.push(vec![
            parameter.into(),
            ty.into(),
            heading_of(parameter).into(),
            given.into(),
        ]);
    }
    Relation::new(
        vec![
            Attribute::new("parameter", Type::Text),
            Attribute::new("type", Type::Text),
            Attribute::new("variable", Type::Text),
            Attribute::new("given", Type::Text),
        ],
        rows,
    )
}

/// `{type, variable}`: the type variables that each of the `type`s of `types` is written with,
/// at any depth.
fn variables_of_types(types: &Relation) -> Result<Relation, Error> {
    fn collect(ty: &TypeExpression, found: &mut Vec<String>) {
        match ty {
            TypeExpression::Named(_) => {}
            TypeExpression::Variable { name, .. } => found.push(name.text.clone()),
            TypeExpression::HeadingOf { parameter, .. } => {
                found.push(heading_of(&parameter.text));
            }
            TypeExpression::Relation { heading, .. }
            | TypeExpression::Procedure { heading, .. }
            | TypeExpression::Tuple { heading, .. } => {
                for attribute in heading {
                    collect(&attribute.ty, found);
                }
            }
        }
    }

    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        let ty = row.text("type");
        let mut variables = Vec::new();
        if let Some(parsed) = parse_type(ty) {
            collect(&parsed, &mut variables);
        }
        for variable in variables {
            rows.push(vec![ty.into(), variable.into()]);
        }
    }
    Relation::new(
        vec![
            Attribute::new("type", Type::Text),
            Attribute::new("variable", Type::Text),
        ],
        rows,
    )
}

/// Unknown types in headings, and types declared more than once.
fn types(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    // A name is a type's or an alias's.
    /*
        const named: Relation {type: Text, declaration: Integer} = f.types union f.aliases;

        const unknown: Relation {use: Integer, type: Text, start: Integer, end: Integer} =
            f.type_uses not matching named join f.use_spans;
    */
    let named = f.types.or(&f.aliases)?;
    let unknown = f
        .type_uses
        .and_not(&named.project(&["type"])?)?
        .and(&f.use_spans)?;
    report(found, &unknown, |row| {
        format!("there is no type named `{}`", row.text("type"))
    });

    // Two declarations of one name, reported where the program makes them.
    /*
        const duplicates: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = named
            where count{named{type}} > 1
            join f.declarations
            where file = f.checked;
    */
    let duplicates = named
        .and(&named.rename("declaration", "other")?)?
        .and_relconst(&Relconst::not_equal("declaration", "other"))?
        .project(&["type", "declaration"])?;
    let duplicates = in_checked(&duplicates, f)?;
    report(found, &duplicates, |row| {
        format!("there is more than one type named `{}`", row.text("type"))
    });

    // A type can't be its own supertype, by way of the types it is declared under.
    /*
        const own_supertypes: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = proper_supertypes{f}
            where type = supertype
            project {type}
            join f.types
            join f.declarations
            where file = f.checked;
    */
    let own_supertypes = proper_supertypes(f)?
        .and_relconst(&Relconst::equal("type", "supertype"))?
        .project(&["type"])?
        .and(&f.types)?;
    let own_supertypes = in_checked(&own_supertypes, f)?;
    report(found, &own_supertypes, |row| {
        format!(
            "`{}` is its own supertype, by way of the types it is declared under",
            row.text("type")
        )
    });

    // An alias can't stand for a type written with itself, directly or through other aliases,
    // since types aren't recursive.
    /*
        const own_aliases: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = f.alias_uses
            matching (f.aliases project {type})
            tclose
            where alias = type
            project {type}
            join f.aliases
            join f.declarations
            where file = f.checked;
    */
    let own_aliases = f
        .alias_uses
        .and(&f.aliases.project(&["type"])?)?
        .tclose()?
        .and_relconst(&Relconst::equal("alias", "type"))?
        .project(&["type"])?
        .and(&f.aliases)?;
    let own_aliases = in_checked(&own_aliases, f)?;
    report(found, &own_aliases, |row| {
        format!(
            "`{}` stands for a type written with `{}` itself",
            row.text("type"),
            row.text("type")
        )
    });

    Ok(())
}

/// Headings that name two parameters alike, and functions with parameters they could change.
fn parameters(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const duplicates: Relation {
            parameter: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = f.parameters
            where count{f.parameters{routine, parameter}} > 1
            project {parameter, declaration}
            join f.declarations
            where file = f.checked;
    */
    // The self-join leaves out the parameters' types and modes, so that two parameters with the
    // same name match however they differ.
    let parameters = f
        .parameters
        .project(&["routine", "parameter", "declaration"])?;
    let duplicates = parameters
        .and(&parameters.rename("declaration", "other")?)?
        .and_relconst(&Relconst::not_equal("declaration", "other"))?
        .project(&["parameter", "declaration"])?;
    let duplicates = in_checked(&duplicates, f)?;
    report(found, &duplicates, |row| {
        format!(
            "this heading already has a parameter named `{}`",
            row.text("parameter")
        )
    });

    // A function sees its parameters only as values; changing them is for procedures.
    /*
        const changeable: Relation {
            routine: Integer, parameter: Text, type: Text, mode: Text, declaration: Integer,
            file: Text, start: Integer, end: Integer,
        } = f.parameters where mode <> "const"
            matching (f.operators where kind = "function")
            join f.declarations
            where file = f.checked;
    */
    let functions = f
        .operators
        .and(&constant("kind", "function"))?
        .project(&["routine"])?;
    let changeable = f
        .parameters
        .and_not(&constant("mode", "const"))?
        .and(&functions)?;
    let changeable = in_checked(&changeable, f)?;
    report(found, &changeable, |row| {
        format!(
            "a function's parameters can't be `{}`; only procedures change their arguments",
            row.text("mode")
        )
    });

    Ok(())
}

/// The `program` declaration. A program must have exactly one, with a body, and its heading may
/// ask only for what the prelude's `program` says the runtime supplies, declared exactly as
/// there; the heading can leave out whatever the program doesn't use. The prelude has at most
/// one, without a body, since its heading only says what the runtime supplies.
fn program(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const declared: Relation {declaration: Integer, file: Text, start: Integer, end: Integer} =
            f.programs rename {routine as declaration}
            join f.declarations
            where file = f.checked;

        const ours: Relation {declaration: Integer} = declared project {declaration};

        const several: Relation {declaration: Integer, file: Text, start: Integer, end: Integer} =
            declared where count{declared} > 1;
    */
    let declared = in_checked(&f.programs.rename("routine", "declaration")?, f)?;
    let ours = declared.project(&["declaration"])?;
    let several = more_than_one(&ours, "declaration", &["declaration"])?.and(&f.declarations)?;
    report(found, &several, |_| {
        "there is more than one `program`".to_owned()
    });

    /*
        const bodies: Relation {declaration: Integer} = f.bodies rename {routine as declaration};

        const bodied: Relation {declaration: Integer, file: Text, start: Integer, end: Integer} =
            declared matching bodies;
    */
    let bodies = f.bodies.rename("routine", "declaration")?;
    if f.checked == PRELUDE {
        let bodied = declared.and(&bodies)?;
        report(found, &bodied, |_| {
            "the prelude's `program` has no body; its heading says what the runtime supplies"
                .to_owned()
        });

        // The prelude's `program` says how the runtime supplies each parameter.
        /*
            const untyped: Relation {
                declaration: Integer, parameter: Text, file: Text, start: Integer, end: Integer,
            } = f.untyped join f.declarations where file = f.checked;
        */
        report(found, &in_checked(&f.untyped, f)?, |row| {
            format!(
                "`{}` needs a type here, since this says what the runtime supplies",
                row.text("parameter")
            )
        });
        return Ok(());
    }

    if declared.cardinality() == 0 {
        found.push(Diagnostic {
            span: 0..0,
            message: "a program needs a `program` declaration, which is where it starts".to_owned(),
        });
    }

    /*
        const bodiless: Relation {declaration: Integer, file: Text, start: Integer, end: Integer} =
            declared not matching bodies;
    */
    let bodiless = declared.and_not(&bodies)?;
    report(found, &bodiless, |_| {
        "this `program` has no body; only the prelude declares `program` without one".to_owned()
    });

    // What the program asks for, against what the prelude's `program` supplies.
    /*
        const theirs: Relation {routine: Integer} = ours rename {declaration as routine};

        const supplied: Relation {parameter: Text, supplied_type: Text, supplied_mode: Text} =
            f.parameters
            matching (f.programs minus theirs)
            project {parameter, type as supplied_type, mode as supplied_mode};

        const asked: Relation {parameter: Text, type: Text, mode: Text, declaration: Integer} =
            f.parameters
            matching theirs
            project {parameter, type, mode, declaration};
    */
    let theirs = ours.rename("declaration", "routine")?;
    let supplied = f
        .parameters
        .and(&f.programs.and_not(&theirs)?)?
        .project(&["parameter", "type", "mode"])?
        .rename_all(&[("type", "supplied_type"), ("mode", "supplied_mode")])?;
    let asked =
        f.parameters
            .and(&theirs)?
            .project(&["parameter", "type", "mode", "declaration"])?;

    // A parameter written without a type that the prelude's `program` gives none isn't one the
    // runtime supplies either.
    /*
        const unknown: Relation {parameter: Text, start: Integer, end: Integer} = union{
            asked
                not matching supplied
                join f.declarations
                where file = f.checked
                project {parameter, start, end},
            f.untyped join f.declarations where file = f.checked project {parameter, start, end},
        };
    */
    let unknown = in_checked(&asked.and_not(&supplied.project(&["parameter"])?)?, f)?
        .project(&["parameter", "start", "end"])?
        .or(&in_checked(&f.untyped, f)?.project(&["parameter", "start", "end"])?)?;
    report(found, &unknown, |row| {
        format!("the runtime doesn't supply `{}`", row.text("parameter"))
    });

    /*
        const matched: Relation {
            parameter: Text, type: Text, mode: Text, declaration: Integer, supplied_type: Text,
            supplied_mode: Text,
        } = asked join supplied;

        const substituted: Relation {
            parameter: Text, type: Text, mode: Text, declaration: Integer, supplied_type: Text,
            supplied_mode: Text,
        } = matched
            where mode = "const"
            matching (proper_supertypes{f} rename {type as supplied_type, supertype as type});

        const wrong_type: Relation {
            parameter: Text, type: Text, mode: Text, declaration: Integer, supplied_type: Text,
            supplied_mode: Text, file: Text, start: Integer, end: Integer,
        } = (matched where type <> supplied_type) minus substituted
            join f.declarations
            where file = f.checked;

        const wrong_mode: Relation {
            parameter: Text, type: Text, mode: Text, declaration: Integer, supplied_type: Text,
            supplied_mode: Text, file: Text, start: Integer, end: Integer,
        } = matched
            where mode <> supplied_mode
            join f.declarations
            where file = f.checked;
    */
    // A `const` parameter can be of a supertype of the type it is supplied as, since a value of
    // a type is a value of its supertypes too. A variable can't, since the runtime would then
    // be given back a value of another type.
    let matched = asked.and(&supplied)?;
    let substituted = matched.and(&constant("mode", "const"))?.and(
        &proper_supertypes(f)?.rename_all(&[("type", "supplied_type"), ("supertype", "type")])?,
    )?;
    let wrong_type = in_checked(
        &matched
            .and_relconst(&Relconst::not_equal("type", "supplied_type"))?
            .and_not(&substituted)?,
        f,
    )?;
    report(found, &wrong_type, |row| {
        format!(
            "the runtime supplies `{}` as `{}`, not `{}`",
            row.text("parameter"),
            row.text("supplied_type"),
            row.text("type")
        )
    });
    let wrong_mode = in_checked(
        &matched.and_relconst(&Relconst::not_equal("mode", "supplied_mode"))?,
        f,
    )?;
    report(found, &wrong_mode, |row| {
        format!(
            "`{}` must be `{}`, as the runtime supplies it",
            row.text("parameter"),
            row.text("supplied_mode")
        )
    });

    Ok(())
}

/// Approximate literals that are too large to be finite, or too close to zero to be anything but
/// zero. Integers have no bound, so every Integer literal is one.
fn literals(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const too_close: Relation {
            expression: Integer, digits: Text, start: Integer, end: Integer,
        } = f.approximate_literals
            matching f.approximate_underflows
            join f.expression_spans;
    */
    let too_close = f
        .approximate_underflows
        .and(&f.approximate_literals)?
        .and(&f.expression_spans)?;
    report(found, &too_close, |row| {
        format!(
            "`{}` is too close to zero for an Approximate, whose smallest positive value is {:e}",
            row.text("digits"),
            f64::from_bits(1)
        )
    });
    /*
        const too_large: Relation {
            expression: Integer, digits: Text, start: Integer, end: Integer,
        } = f.approximate_literals
            not matching f.approximate_values
            not matching f.approximate_underflows
            join f.expression_spans;
    */
    let too_large = f
        .approximate_literals
        .and_not(&f.approximate_values.project(&["expression"])?)?
        .and_not(&f.approximate_underflows)?
        .and(&f.expression_spans)?;
    report(found, &too_large, |row| {
        format!(
            "`{}` is too large for an Approximate, whose largest value is {:e}",
            row.text("digits"),
            f64::MAX
        )
    });

    Ok(())
}

/// Operators that call functions nothing declares, overloads of those functions on types the
/// program doesn't own, and operands of types their operator doesn't take.
///
/// For an operator with one signature, each operand of another type than its role's is wrong,
/// whatever the other operands are. An operator with several signatures, such as `=`, takes its
/// operands if they all fit one signature together; if they fit none, the operation is wrong
/// as a whole.
fn operations(
    f: &Facts,
    v: &Variables,
    catalog: &Catalog,
    found: &mut Vec<Diagnostic>,
) -> Result<(), Error> {
    // Operations whose operator calls a function that has no overload with the operator's
    // operands as its parameters, which only a prelude that lacks one can bring about.
    /*
        const undeclared: Relation {
            expression: Integer, operator: Text, arity: Integer, function: Text, start: Integer,
            end: Integer,
        } = f.operations
            join f.symbols
            not matching catalog.roles
            join f.expression_spans;
    */
    let undeclared = f
        .operations
        .and(&f.symbols)?
        .and_not(&catalog.roles.project(&["operator", "arity"])?)?
        .and(&f.expression_spans)?;
    report(found, &undeclared, |row| {
        let operands = match row.integer("arity") {
            1 => "operand",
            _ => "left, right",
        };
        format!(
            "`{}` calls `{}{{{operands}}}`, which isn't declared",
            row.text("operator"),
            row.text("function")
        )
    });

    /*
        const operand_types: Relation {
            expression: Integer, operand: Integer, role: Text, type: Text,
        } = f.operands join (v.expression_types rename {expression as operand});

        const wrong_type: Relation {
            expression: Integer, operator: Text, operand_type: Text, type: Text, start: Integer,
            end: Integer,
        } = operand_types
            join f.operations
            join (catalog.roles not matching catalog.overloaded rename {type as operand_type})
            where type <> operand_type
            not matching (proper_supertypes{f} rename {supertype as operand_type})
            project {operand as expression, operator, operand_type, type}
            join f.expression_spans;
    */
    let roles = &catalog.roles;
    let overloaded = &catalog.overloaded;
    let operand_types = f
        .operands
        .and(&v.expression_types.rename("expression", "operand")?)?;

    let wrong_type = unfitting(
        f,
        &operand_types
            .and(&f.operations)?
            .and(&roles.and_not(overloaded)?.rename("type", "operand_type")?)?,
        "type",
        "operand_type",
    )?
    .project(&["operand", "operator", "operand_type", "type"])?
    .rename("operand", "expression")?
    .and(&f.expression_spans)?;
    report(found, &wrong_type, |row| {
        format!(
            "`{}` takes `{}`, but this operand is `{}`",
            row.text("operator"),
            row.text("operand_type"),
            row.text("type")
        )
    });

    // Overloads that would give an operator a meaning for types the program doesn't own.
    /*
        const orphans: Relation {
            operator: Text, arity: Integer, function: Text, declaration: Integer, file: Text,
            start: Integer, end: Integer,
        } = catalog.orphans rename {signature as declaration}
            join f.declarations
            where file = f.checked;
    */
    let orphans = in_checked(&catalog.orphans.rename("signature", "declaration")?, f)?;
    report(found, &orphans, |row| {
        format!(
            "`{}` calls `{}`, so an overload of it must take a type the program declares",
            row.text("operator"),
            row.text("function")
        )
    });

    // The operations of overloaded operators whose operands fit none of the signatures.
    // Comparisons of relations, which compare them as sets of tuples, and of the values that are
    // compared only for equality, aren't among them.
    /*
        const compared: Relation {expression: Integer, left_type: Text, right_type: Text} =
            relation_comparisons{f, v.chain, v.expression_types};

        const equalities: Relation {
            expression: Integer, left_type: Text, right_type: Text, values: Text,
        } = equality_comparisons{f, v.expression_types};

        const unfit: Relation {expression: Integer, operator: Text, arity: Integer} =
            f.operations
            matching catalog.overloaded
            not matching fitting{f, catalog, types: v.expression_types}
            not matching compared
            not matching equalities;

        -- Each reported with its own message: relations, and the values compared only for
        -- equality.
        const unlike: Relation {
            expression: Integer, operator: Text, left_type: Text, right_type: Text,
            start: Integer, end: Integer,
        } = compared
            where left_type <> right_type
            join f.operations
            project {expression, operator, left_type, right_type}
            join f.expression_spans;

        const unequal: Relation {
            expression: Integer, operator: Text, left_type: Text, right_type: Text,
            values: Text, start: Integer, end: Integer,
        } = equalities
            where left_type <> right_type
            join f.operations
            project {expression, operator, left_type, right_type, values}
            join f.expression_spans;
    */
    let compared = relation_comparisons(f, &v.chain, &v.expression_types)?;
    let equalities = equality_comparisons(f, &v.expression_types)?;
    let fits = fitting(f, catalog, &v.expression_types)?.project(&["expression"])?;
    let unfit = f
        .operations
        .and(overloaded)?
        .and_not(&fits)?
        .and_not(&compared.project(&["expression"])?)?
        .and_not(&equalities.project(&["expression"])?)?;
    let unlike = compared
        .and_relconst(&Relconst::not_equal("left_type", "right_type"))?
        .and(&f.operations)?
        .project(&["expression", "operator", "left_type", "right_type"])?
        .and(&f.expression_spans)?;
    report(found, &unlike, |row| {
        format!(
            "`{}` compares relations with the same attributes, but these are `{}` and `{}`",
            row.text("operator"),
            row.text("left_type"),
            row.text("right_type")
        )
    });
    let unequal = equalities
        .and_relconst(&Relconst::not_equal("left_type", "right_type"))?
        .and(&f.operations)?
        .project(&[
            "expression",
            "operator",
            "left_type",
            "right_type",
            "values",
        ])?
        .and(&f.expression_spans)?;
    report(found, &unequal, |row| {
        format!(
            "`{}` compares {} of the same type, but these are `{}` and `{}`",
            row.text("operator"),
            row.text("values"),
            row.text("left_type"),
            row.text("right_type")
        )
    });

    // Each is described by the types of its operands.
    /*
        const binary: Relation {
            expression: Integer, operator: Text, arity: Integer, left_type: Text,
            right_type: Text, start: Integer, end: Integer,
        } = join{
            unfit,
            operand_types where role = "left" project {expression, type as left_type},
            operand_types where role = "right" project {expression, type as right_type},
            f.expression_spans,
        };

        const unary: Relation {
            expression: Integer, operator: Text, arity: Integer, operand_type: Text,
            start: Integer, end: Integer,
        } = unfit
            join (operand_types where role = "operand" project {expression, type as operand_type})
            join f.expression_spans;
    */
    let side = |role: &str, name: &str| -> Result<Relation, Error> {
        operand_types
            .and(&constant("role", role))?
            .project(&["expression", "type"])?
            .rename("type", name)
    };
    let binary = unfit
        .and(&side("left", "left_type")?)?
        .and(&side("right", "right_type")?)?
        .and(&f.expression_spans)?;
    report(found, &binary, |row| {
        format!(
            "`{}` doesn't take `{}` and `{}`",
            row.text("operator"),
            row.text("left_type"),
            row.text("right_type")
        )
    });
    let unary = unfit
        .and(&side("operand", "operand_type")?)?
        .and(&f.expression_spans)?;
    report(found, &unary, |row| {
        format!(
            "`{}` doesn't take `{}`",
            row.text("operator"),
            row.text("operand_type")
        )
    });

    Ok(())
}

/// Conditions, of `if` expressions, `if` statements, loops, and `where`, must be Booleans, and
/// an `if` expression's branches must have the same type, which is the type of the expression.
fn conditionals(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const not_boolean: Relation {
            expression: Integer, type: Text, start: Integer, end: Integer,
        } = union{
                f.conditionals project {condition as expression},
                f.conditions project {expression},
                f.where_conditions project {condition as expression},
            }
            join v.expression_types
            where type <> "Boolean"
            join f.expression_spans;
    */
    let not_boolean = f
        .conditionals
        .project(&["condition"])?
        .or(&f
            .conditions
            .project(&["expression"])?
            .rename("expression", "condition")?)?
        .or(&f.where_conditions.project(&["condition"])?)?
        .and(&v.expression_types.rename("expression", "condition")?)?
        .and_not(&constant("type", "Boolean"))?
        .rename("condition", "expression")?
        .and(&f.expression_spans)?;
    report(found, &not_boolean, |row| {
        format!(
            "a condition must be a `Boolean`, but this is `{}`",
            row.text("type")
        )
    });

    /*
        const disagreeing: Relation {
            expression: Integer, then_type: Text, otherwise_type: Text, start: Integer,
            end: Integer,
        } = f.conditionals
            join (v.expression_types rename {expression as then, type as then_type})
            join (v.expression_types rename {expression as otherwise, type as otherwise_type})
            where then_type <> otherwise_type
            project {otherwise as expression, then_type, otherwise_type}
            join f.expression_spans;
    */
    let typed = |branch: &str| -> Result<Relation, Error> {
        v.expression_types
            .rename_all(&[("expression", branch), ("type", branch_type(branch))])
    };
    let disagreeing = f
        .conditionals
        .and(&typed("then")?)?
        .and(&typed("otherwise")?)?
        .and_relconst(&Relconst::not_equal("then_type", "otherwise_type"))?
        .project(&["otherwise", "then_type", "otherwise_type"])?
        .rename("otherwise", "expression")?
        .and(&f.expression_spans)?;
    report(found, &disagreeing, |row| {
        format!(
            "this branch is `{}`, but the other is `{}`; both branches of `if` must have the same type",
            row.text("otherwise_type"),
            row.text("then_type")
        )
    });

    Ok(())
}

/// Variables that aren't in scope where a statement uses them, as a value or as the target of
/// an assignment.
fn scope(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let message = |row: &Row| format!("there is no `{}` here", row.text("variable"));

    // In a value that `extend` or `replace` computes, a name can also be an attribute of the
    // tuple in scope there. It can't be both that and a variable, nor an attribute of two
    // tuples in scope. Where an operand's attributes aren't known, because its type isn't,
    // nothing is said about its names, since its own problem is reported.
    /*
        const rows: Relation {
            expression: Integer, operation: Integer, variable: Text, type: Text,
        } = row_references{f, v.chain};

        const unbound: Relation {
            expression: Integer, variable: Text, start: Integer, end: Integer,
        } = f.references
            not matching v.bound
            not matching rows
            not matching unknown_rows{f, v.chain}
            not matching v.functions
            join f.expression_spans;

        const both: Relation {
            expression: Integer, variable: Text, start: Integer, end: Integer,
        } = rows
            matching v.bound
            project {expression, variable}
            join f.expression_spans;

        const twice: Relation {
            expression: Integer, variable: Text, start: Integer, end: Integer,
        } = rows
            join (rows project {expression, operation as other})
            where operation < other
            project {expression, variable}
            join f.expression_spans;

        const unassignable: Relation {
            assignment: Integer, variable: Text, start: Integer, end: Integer,
        } = f.assignments
            project {assignment, target as variable}
            not matching v.assigned
            join f.assignment_spans;
    */
    let rows = row_references(f, &v.chain)?;
    let unbound = f
        .references
        .and_not(&v.bound.project(&["expression"])?)?
        .and_not(&rows.project(&["expression"])?)?
        .and_not(&unknown_rows(f, &v.chain)?)?
        .and_not(&v.functions.project(&["expression"])?)?
        .and(&f.expression_spans)?;
    report(found, &unbound, message);
    let both = rows
        .and(&v.bound.project(&["expression"])?)?
        .project(&["expression", "variable"])?
        .and(&f.expression_spans)?;
    report(found, &both, |row| {
        format!(
            "`{}` is both an attribute and a variable here",
            row.text("variable")
        )
    });
    let twice = rows
        .and(
            &rows
                .project(&["expression", "operation"])?
                .rename("operation", "other")?,
        )?
        .and_relconst(&Relconst::less("operation", "other"))?
        .project(&["expression", "variable"])?
        .and(&f.expression_spans)?;
    report(found, &twice, |row| {
        format!(
            "`{}` is an attribute of more than one relation here",
            row.text("variable")
        )
    });

    let unassignable = f
        .assignments
        .project(&["assignment", "target"])?
        .rename("target", "variable")?
        .and_not(&v.assigned.project(&["assignment"])?)?
        .and(&f.assignment_spans)?;
    report(found, &unassignable, message);

    Ok(())
}

/// Local variables and constants: none is named like a variable or constant already in scope
/// where it is declared, and a value a local variable is declared with has its declared type.
fn locals(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    // A local isn't in scope in its own declaration, so any declaration of its name in scope
    // there is another one.
    /*
        const named_alike: Relation {
            declaration: Integer, variable: Text, file: Text, start: Integer, end: Integer,
        } = f.locals
            matching (v.visible rename {declaration as other})
            project {declaration, variable}
            join f.declarations
            where file = f.checked;

        const wrong_type: Relation {
            expression: Integer, variable: Text, variable_type: Text, type: Text,
            start: Integer, end: Integer,
        } = join{
                f.locals,
                f.local_types rename {type as variable_type},
                f.initializers,
                v.expression_types,
            }
            where type <> variable_type
            not matching (proper_supertypes{f} rename {supertype as variable_type})
            project {expression, variable, variable_type, type}
            join f.expression_spans;
    */
    let named_alike = f
        .locals
        .project(&["declaration", "variable", "statement"])?
        .and(&v.visible.rename("declaration", "other")?)?
        .project(&["declaration", "variable"])?;
    let named_alike = in_checked(&named_alike, f)?;
    report(found, &named_alike, |row| {
        format!("`{}` is already declared here", row.text("variable"))
    });

    let wrong_type = unfitting(
        f,
        &f.locals
            .project(&["declaration", "variable"])?
            .and(&f.local_types.rename("type", "variable_type")?)?
            .and(&f.initializers)?
            .and(&v.expression_types)?,
        "type",
        "variable_type",
    )?
    .project(&["expression", "variable", "variable_type", "type"])?
    .and(&f.expression_spans)?;
    report(found, &wrong_type, |row| {
        format!(
            "`{}` takes `{}`, but this value is `{}`",
            row.text("variable"),
            row.text("variable_type"),
            row.text("type")
        )
    });

    Ok(())
}

/// Assignments: only a variable that may be changed can be assigned, and only a value of its
/// type.
fn assignments(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const targets: Relation {
            assignment: Integer, variable: Text, expression: Integer, declaration: Integer,
            variable_type: Text, variable_mode: Text,
        } = f.assignments
            project {assignment, target as variable, expression}
            join v.assigned
            join (v.types rename {type as variable_type});

        const unchangeable: Relation {
            assignment: Integer, variable: Text, expression: Integer, declaration: Integer,
            variable_type: Text, variable_mode: Text, start: Integer, end: Integer,
        } = targets
            where variable_mode = "const"
            join f.assignment_spans;

        const wrong_type: Relation {
            expression: Integer, variable: Text, variable_type: Text, type: Text,
            start: Integer, end: Integer,
        } = targets
            join v.expression_types
            where type <> variable_type
            not matching (proper_supertypes{f} rename {supertype as variable_type})
            project {expression, variable, variable_type, type}
            join f.expression_spans;
    */
    let targets = f
        .assignments
        .project(&["assignment", "target", "expression"])?
        .rename("target", "variable")?
        .and(&v.assigned)?
        .and(&v.types.rename("type", "variable_type")?)?;

    let unchangeable = targets
        .and(&constant("variable_mode", "const"))?
        .and(&f.assignment_spans)?;
    report(found, &unchangeable, |row| {
        format!(
            "`{}` can't be changed here, so it can't be assigned",
            row.text("variable")
        )
    });

    let wrong_type = unfitting(
        f,
        &targets.and(&v.expression_types)?,
        "type",
        "variable_type",
    )?
    .project(&["expression", "variable", "variable_type", "type"])?
    .and(&f.expression_spans)?;
    report(found, &wrong_type, |row| {
        format!(
            "`{}` takes `{}`, but this value is `{}`",
            row.text("variable"),
            row.text("variable_type"),
            row.text("type")
        )
    });

    Ok(())
}

/// Variables must have a value before they are read, and an `out` parameter must have one
/// before its procedure returns.
///
/// A `const` or `var` parameter gets its value from the caller, so only the variables a routine
/// owns can lack one: an `out` parameter, from the start of its routine, and a local variable
/// declared without a value, from its declaration. A statement gives a variable a value by
/// passing it as an `out` argument, by assigning it, or by declaring it with one, and does so
/// after reading what it reads. A variable lacks a value at a statement if some path from where
/// it starts without one reaches the statement without passing one that gives it a value. A
/// procedure without a body is built in and keeps the rule by itself.
fn definite_assignment(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const given: Relation {declaration: Integer, node: Integer} = given{v, f};

        const out_parameters: Relation {routine: Integer, variable: Text, declaration: Integer} =
            f.parameters
            where mode = "out"
            project {routine, parameter as variable, declaration};

        const starts: Relation {declaration: Integer, node: Integer} = union{
            out_parameters join f.entries project {declaration, node},
            f.locals not matching f.initializers project {declaration, statement as node},
        };

        const lacking: Relation {declaration: Integer, node: Integer} =
            lacking{f, starts, given};
    */
    let given = v.given(f)?;
    let out_parameters = f
        .parameters
        .and(&constant("mode", "out"))?
        .project(&["routine", "parameter", "declaration"])?
        .rename("parameter", "variable")?;
    let starts = out_parameters
        .project(&["routine", "declaration"])?
        .and(&f.entries)?
        .project(&["declaration", "node"])?
        .or(&f
            .locals
            .project(&["declaration", "statement"])?
            .and_not(&f.initializers.project(&["declaration"])?)?
            .rename("statement", "node")?)?;
    let lacking = lacking(f, &starts, &given)?;

    // An `out` parameter that some path reaches the end of its routine without.
    /*
        const never: Relation {
            routine: Integer, variable: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = out_parameters
            join f.exits
            join lacking
            remove {node}
            join f.declarations;

        const in_procedures: Relation {
            routine: Integer, variable: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer, procedure: Text,
        } = never join (f.operators project {routine, name as procedure});

        const in_program: Relation {
            routine: Integer, variable: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = never matching f.programs;
    */
    let never = out_parameters
        .and(&f.exits)?
        .and(&lacking)?
        .project(&["routine", "variable", "declaration"])?
        .and(&f.declarations)?;
    let procedures = f
        .operators
        .project(&["routine", "name"])?
        .rename("name", "procedure")?;
    let in_procedures = never.and(&procedures)?;
    report(found, &in_procedures, |row| {
        format!(
            "`{}` must be given a value before `{}` returns",
            row.text("variable"),
            row.text("procedure")
        )
    });
    let in_program = never.and(&f.programs)?;
    report(found, &in_program, |row| {
        format!(
            "`{}` must be given a value before the program ends",
            row.text("variable")
        )
    });

    // A read where the variable may have no value.
    /*
        const too_early: Relation {
            expression: Integer, declaration: Integer, node: Integer, variable: Text,
            start: Integer, end: Integer,
        } = join{reads{v, f}, lacking, f.references, f.expression_spans};
    */
    let too_early = v
        .reads(f)?
        .and(&lacking)?
        .and(&f.references)?
        .and(&f.expression_spans)?;
    report(found, &too_early, |row| {
        format!("`{}` has no value yet here", row.text("variable"))
    });

    Ok(())
}

/// `{declaration, node}`: the variables that may have no value when control reaches each node.
/// A variable starts without one after a node in `starts`, and goes on without one along the
/// edges of the flow, through every node that doesn't give it one, as `given` says. Worked out
/// in rounds, until a round reaches no more nodes.
/*
    function lacking{
        f: Facts,
        starts: Relation {declaration: Integer, node: Integer},
        given: Relation {declaration: Integer, node: Integer},
    } -> Relation {declaration: Integer, node: Integer} [
        var after := starts;
        var before: Relation {declaration: Integer, node: Integer};
        var reached: Relation {declaration: Integer, node: Integer};
        loop [
            before := after;
            reached := after
                join (f.flow rename {from as node})
                project {declaration, to as node};
            after := union{starts, reached minus given};
        ] while after <> before;
        reached
    ];
*/
fn lacking(f: &Facts, starts: &Relation, given: &Relation) -> Result<Relation, Error> {
    let edges = f.flow.rename("from", "node")?;
    let mut after = starts.clone();
    loop {
        let reached = after
            .and(&edges)?
            .project(&["declaration", "to"])?
            .rename("to", "node")?;
        let more = starts.or(&reached.and_not(given)?)?;
        if more == after {
            return Ok(reached);
        }
        after = more;
    }
}

/// `{expression}`: the variables read for their values, by an assignment, as a value a local
/// variable is declared with, or as a branch of an `if` expression read that way, whose values
/// can be moved rather than copied, because nothing reads the variable again before something
/// gives it a new value.
///
/// Only a variable the routine owns can be moved from, since the others belong to the caller.
/// An `out` parameter's value is read when the routine returns. What happens after a read is
/// what can happen on any path from its statement.
fn moves(f: &Facts, v: &Variables) -> Result<Relation, Error> {
    // The values of assignments, initial values, and functions' results are read by value, and
    // so are the branches of an `if` expression that is, however deeply the `if` expressions
    // nest. Only one branch runs, so reads in the two don't need each other's values.
    /*
        const values: Relation {expression: Integer} = union{
            f.assignments project {expression},
            f.initializers project {expression},
            f.returned project {expression},
        };

        const branches: Relation {expression: Integer, branch: Integer} = union{
            f.conditionals project {expression, then as branch},
            f.conditionals project {expression, otherwise as branch},
        };

        const within: Relation {expression: Integer, branch: Integer} = branches tclose;

        const by_value: Relation {expression: Integer} = union{
            values,
            values join within project {branch as expression},
        };

        const candidates: Relation {expression: Integer, declaration: Integer, node: Integer} =
            join{
                v.bound,
                by_value,
                v.owned,
                f.expressions project {expression, statement as node},
            };
    */
    let values = f
        .assignments
        .project(&["expression"])?
        .or(&f.initializers.project(&["expression"])?)?
        .or(&f.returned.project(&["expression"])?)?;
    let branches = f
        .conditionals
        .project(&["expression", "then"])?
        .rename("then", "branch")?
        .or(&f
            .conditionals
            .project(&["expression", "otherwise"])?
            .rename("otherwise", "branch")?)?;
    let within = branches.tclose()?;
    let by_value = values.or(&values
        .and(&within)?
        .project(&["branch"])?
        .rename("branch", "expression")?)?;
    let candidates = v.bound.and(&by_value)?.and(&v.owned)?.and(
        &f.expressions
            .project(&["expression", "statement"])?
            .rename("statement", "node")?,
    )?;

    // A variable's value is needed where some path reads it before anything gives it another.
    // An `out` parameter's value is read when its routine returns.
    /*
        const given: Relation {declaration: Integer, node: Integer} = given{v, f};

        const returned: Relation {declaration: Integer, node: Integer} =
            f.parameters
            where mode = "out"
            join f.exits
            project {declaration, node};

        const uses: Relation {declaration: Integer, node: Integer} =
            union{reads{v, f} project {declaration, node}, returned};

        const needed: Relation {declaration: Integer, node: Integer} =
            needed{f, uses, given};
    */
    let given = v.given(f)?;
    let returned = f
        .parameters
        .and(&constant("mode", "out"))?
        .project(&["routine", "declaration"])?
        .and(&f.exits)?
        .project(&["declaration", "node"])?;
    let uses = v
        .reads(f)?
        .project(&["declaration", "node"])?
        .or(&returned)?;
    let needed = needed(f, &uses, &given)?;

    // A read can move the value unless a statement after it needs the value, and it always can
    // when its own statement gives the variable a new value.
    /*
        const needed_after: Relation {expression: Integer} =
            candidates
            join (f.flow rename {from as node})
            join (needed rename {node as to})
            project {expression};

        const replaced: Relation {expression: Integer} =
            candidates matching given project {expression};

        const movable: Relation {expression: Integer} =
            candidates project {expression} minus (needed_after minus replaced);
    */
    let needed_after = candidates
        .and(&f.flow.rename("from", "node")?)?
        .and(&needed.rename("node", "to")?)?
        .project(&["expression"])?;
    let replaced = candidates.and(&given)?.project(&["expression"])?;

    let movable = candidates
        .project(&["expression"])?
        .and_not(&needed_after.and_not(&replaced)?)?;
    Ok(movable)
}

/// `{declaration, node}`: the variables whose values are needed when control reaches each node:
/// used there, as `uses` says, or needed at a node that follows it, unless it gives the variable
/// a new value, as `given` says. Worked out backwards along the flow in rounds, until a round
/// finds no more.
/*
    function needed{
        f: Facts,
        uses: Relation {declaration: Integer, node: Integer},
        given: Relation {declaration: Integer, node: Integer},
    } -> Relation {declaration: Integer, node: Integer} [
        var needed := uses;
        var known: Relation {declaration: Integer, node: Integer};
        loop [
            known := needed;
            const before: Relation {declaration: Integer, node: Integer} =
                needed rename {node as to}
                join (f.flow rename {from as node})
                project {declaration, node};
            needed := union{uses, before minus given};
        ] while needed <> known;
        needed
    ];
*/
fn needed(f: &Facts, uses: &Relation, given: &Relation) -> Result<Relation, Error> {
    let edges = f.flow.rename("from", "node")?;
    let mut needed = uses.clone();
    loop {
        let before = needed
            .rename("node", "to")?
            .and(&edges)?
            .project(&["declaration", "node"])?;
        let more = uses.or(&before.and_not(given)?)?;
        if more == needed {
            return Ok(needed);
        }
        needed = more;
    }
}

/// Relation literals: every tuple written as a tuple literal has the literal's attributes, which
/// are those of its heading if it is written with one, and otherwise those of all its tuples
/// together, and each attribute's values have the heading's type, or else agree on one, which
/// can be a relation type. Every other tuple is a tuple, of the heading's tuple type, or else of
/// the type of all the literal's tuples.
fn relation_literals(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const literal_tuples: Relation {tuple: Integer, expression: Integer} =
            f.tuples matching (f.tuple_literals rename {expression as tuple});

        const literal_attributes: Relation {expression: Integer, attribute: Text} = union{
            f.literal_headings project {expression, attribute},
            f.tuples
                not matching f.headed
                join f.tuple_attributes
                project {expression, attribute},
        };

        const lacking: Relation {
            tuple: Integer, expression: Integer, attribute: Text, start: Integer, end: Integer,
        } = literal_tuples
            join literal_attributes
            not matching f.tuple_attributes
            join (f.expression_spans rename {expression as tuple});

        const unheaded: Relation {
            tuple: Integer, attribute: Text, value: Integer, expression: Integer, start: Integer,
            end: Integer,
        } = f.tuple_attributes
            join (f.tuples matching f.headed)
            not matching f.literal_headings
            join f.attribute_spans;
    */
    let tuple_spans = f.expression_spans.rename("expression", "tuple")?;
    let literal_tuples = f
        .tuples
        .and(&f.tuple_literals.rename("expression", "tuple")?)?;
    let literal_attributes = f
        .literal_headings
        .project(&["expression", "attribute"])?
        .or(&f
            .tuples
            .and_not(&f.headed)?
            .and(&f.tuple_attributes)?
            .project(&["expression", "attribute"])?)?;
    let lacking = literal_tuples
        .and(&literal_attributes)?
        .and_not(&f.tuple_attributes.project(&["tuple", "attribute"])?)?
        .and(&tuple_spans)?;
    report(found, &lacking, |row| {
        format!("this tuple has no `{}`", row.text("attribute"))
    });
    let unheaded = f
        .tuple_attributes
        .and(&f.tuples.and(&f.headed)?)?
        .and_not(&f.literal_headings.project(&["expression", "attribute"])?)?
        .and(&f.attribute_spans)?;
    report(found, &unheaded, |row| {
        format!("the heading has no `{}`", row.text("attribute"))
    });

    // The values' types, against the heading's, or against each other's.
    /*
        const values: Relation {
            tuple: Integer, attribute: Text, value: Integer, expression: Integer, type: Text,
        } = f.tuple_attributes
            join f.tuples
            join (v.expression_types rename {expression as value});

        const mistyped: Relation {
            tuple: Integer, attribute: Text, value: Integer, expression: Integer, type: Text,
            attribute_type: Text, start: Integer, end: Integer,
        } = values
            join (f.literal_headings rename {type as attribute_type})
            where type <> attribute_type
            not matching (proper_supertypes{f} rename {supertype as attribute_type})
            join (f.expression_spans rename {expression as value});

        const typed: Relation {expression: Integer, attribute: Text, type: Text} =
            values not matching f.headed project {expression, attribute, type};

        const disagreeing: Relation {
            expression: Integer, attribute: Text, type: Text, other: Text, start: Integer,
            end: Integer,
        } = typed
            join (typed rename {type as other})
            where type < other
            join f.expression_spans;
    */
    let values = f
        .tuple_attributes
        .and(&f.tuples)?
        .and(&v.expression_types.rename("expression", "value")?)?;
    let value_spans = f.expression_spans.rename("expression", "value")?;
    let mistyped = unfitting(
        f,
        &values.and(&f.literal_headings.rename("type", "attribute_type")?)?,
        "type",
        "attribute_type",
    )?
    .and(&value_spans)?;
    report(found, &mistyped, |row| {
        format!(
            "`{}` takes `{}`, but this value is `{}`",
            row.text("attribute"),
            row.text("attribute_type"),
            row.text("type")
        )
    });
    let typed = values
        .and_not(&f.headed)?
        .project(&["expression", "attribute", "type"])?;
    let disagreeing = typed
        .and(&typed.rename("type", "other")?)?
        .and_relconst(&Relconst::less("type", "other"))?
        .and(&f.expression_spans)?;
    report(found, &disagreeing, |row| {
        format!(
            "`{}` is `{}` in some tuples and `{}` in others",
            row.text("attribute"),
            row.text("type"),
            row.text("other")
        )
    });

    // The other tuples' types, which must be tuple types, against the heading's tuple type, or
    // against the other tuples' types.
    /*
        const typed_tuples: Relation {tuple: Integer, expression: Integer, type: Text} =
            f.tuples join (v.expression_types rename {expression as tuple});

        const others: Relation {
            tuple: Integer, expression: Integer, type: Text, start: Integer, end: Integer,
        } = typed_tuples not matching literal_tuples join tuple_spans;

        const untupled: Relation {
            tuple: Integer, expression: Integer, type: Text, start: Integer, end: Integer,
        } = others not matching tuple_types{others project {type}};

        const tupled: Relation {
            tuple: Integer, expression: Integer, type: Text, start: Integer, end: Integer,
        } = others matching tuple_types{others project {type}};

        const unfit: Relation {
            tuple: Integer, expression: Integer, type: Text, heading_type: Text, start: Integer,
            end: Integer,
        } = tupled
            join (tuple_types_of_headings{attributes: f.literal_headings, expressions: f.headed}
                rename {type as heading_type})
            where type <> heading_type;

        const unlike: Relation {
            tuple: Integer, expression: Integer, type: Text, other: Text, start: Integer,
            end: Integer,
        } = tupled
            not matching f.headed
            join (typed_tuples
                matching tuple_types{typed_tuples project {type}}
                project {expression, type as other})
            where type <> other;
    */
    let typed_tuples = f
        .tuples
        .and(&v.expression_types.rename("expression", "tuple")?)?;
    let others = typed_tuples.and_not(&literal_tuples)?.and(&tuple_spans)?;
    let tuples = tuple_types(&others.project(&["type"])?)?;
    let untupled = others.and_not(&tuples)?;
    report(found, &untupled, |row| {
        format!(
            "a relation literal lists tuples, but this is `{}`",
            row.text("type")
        )
    });
    let tupled = others.and(&tuples)?;
    let heading_types =
        tuple_types_of_headings(&f.literal_headings, &f.headed)?.rename("type", "heading_type")?;
    let unfit = tupled
        .and(&heading_types)?
        .and_relconst(&Relconst::not_equal("type", "heading_type"))?;
    report(found, &unfit, |row| {
        format!(
            "this relation's tuples are `{}`, but this one is `{}`",
            row.text("heading_type"),
            row.text("type")
        )
    });
    let unlike = tupled
        .and_not(&f.headed)?
        .and(
            &typed_tuples
                .and(&tuple_types(&typed_tuples.project(&["type"])?)?)?
                .project(&["expression", "type"])?
                .rename("type", "other")?,
        )?
        .and_relconst(&Relconst::not_equal("type", "other"))?;
    report(found, &unlike, |row| {
        format!(
            "this tuple is `{}`, but another of this relation's is `{}`",
            row.text("type"),
            row.text("other")
        )
    });
    Ok(())
}

/// An extraction takes a tuple, and names one of its attributes, or a value of a type with a
/// definition, and names one of its components.
fn extractions(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const typed: Relation {
            expression: Integer, operand: Integer, attribute: Text, type: Text,
        } = f.extractions join (v.expression_types rename {expression as operand});

        const extractable: Relation {type: Text} =
            tuple_types{typed project {type}} union (f.selectors project {type});

        const untupled: Relation {
            expression: Integer, operand: Integer, attribute: Text, type: Text, start: Integer,
            end: Integer,
        } = typed
            not matching extractable
            join (f.expression_spans rename {expression as operand});

        const missing: Relation {
            expression: Integer, operand: Integer, attribute: Text, type: Text, start: Integer,
            end: Integer,
        } = typed
            matching extractable
            not matching (parts{f, types: typed project {type}} project {type, attribute})
            join f.extraction_spans;
    */
    let typed = f
        .extractions
        .and(&v.expression_types.rename("expression", "operand")?)?;
    let extractable =
        tuple_types(&typed.project(&["type"])?)?.or(&f.selectors.project(&["type"])?)?;
    let untupled = typed
        .and_not(&extractable)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    report(found, &untupled, |row| {
        format!(
            "`.{}` takes a tuple, or a value of a type with components, but this is `{}`",
            row.text("attribute"),
            row.text("type")
        )
    });
    let missing = typed
        .and(&extractable)?
        .and_not(&parts(f, &typed.project(&["type"])?)?.project(&["type", "attribute"])?)?
        .and(&f.extraction_spans)?;
    report(found, &missing, |row| {
        format!(
            "there is no `{}` in `{}`",
            row.text("attribute"),
            row.text("type")
        )
    });
    Ok(())
}

/// Keys. Only a relation has keys, and each attribute a key names is one of its. No key of a
/// variable, constant, or component contains another of its keys, since a key is irreducible:
/// one with more attributes than another holds wherever the other does, and one with the same
/// attributes is the same key.
fn keys(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const typed: Relation {
            key: Integer, declaration: Integer, variable: Text, text: Text, start: Integer,
            end: Integer, type: Text,
        } = f.keys join (v.types project {declaration, type});

        const relations: Relation {type: Text} = relation_types{typed project {type}};

        const unkeyed: Relation {
            key: Integer, declaration: Integer, variable: Text, text: Text, start: Integer,
            end: Integer, type: Text,
        } = typed not matching relations;

        const missing: Relation {
            key: Integer, attribute: Text, start: Integer, end: Integer, variable: Text,
            type: Text,
        } = f.key_attributes
            join (typed matching relations project {key, variable, type})
            not matching (headings_of_types{relations} project {type, attribute});

        const pairs: Relation {
            key: Integer, start: Integer, end: Integer, other: Integer, other_start: Integer,
            other_text: Text,
        } = f.keys
            project {key, declaration, start, end}
            join (f.keys project {key as other, declaration, start as other_start, text as other_text})
            where key <> other
            remove {declaration};

        const uncovered: Relation {key: Integer, other: Integer} =
            pairs
            project {key, other}
            join (f.key_attributes project {key as other, attribute})
            not matching (f.key_attributes project {key, attribute})
            project {key, other};

        const containing: Relation {
            key: Integer, start: Integer, end: Integer, other: Integer, other_start: Integer,
            other_text: Text,
        } = pairs not matching uncovered;

        const contained: Relation {key: Integer, other: Integer} =
            containing project {key as other, other as key};

        const repeated: Relation {
            key: Integer, start: Integer, end: Integer, other: Integer, other_start: Integer,
            other_text: Text,
        } = containing matching contained where other_start < start;

        const reducible: Relation {
            key: Integer, start: Integer, end: Integer, other: Integer, other_start: Integer,
            other_text: Text,
        } = containing not matching contained;
    */
    let typed = f.keys.and(&v.types.project(&["declaration", "type"])?)?;
    let relations = relation_types(&typed.project(&["type"])?)?;
    let unkeyed = typed.and_not(&relations)?;
    report(found, &unkeyed, |row| {
        format!(
            "only a relation has keys, but `{}` is `{}`",
            row.text("variable"),
            row.text("type")
        )
    });
    let missing = f
        .key_attributes
        .and(
            &typed
                .and(&relations)?
                .project(&["key", "variable", "type"])?,
        )?
        .and_not(&headings_of_types(&relations)?.project(&["type", "attribute"])?)?;
    report(found, &missing, |row| {
        format!(
            "`{}` has no attribute `{}`",
            row.text("variable"),
            row.text("attribute")
        )
    });

    let pairs = f
        .keys
        .project(&["key", "declaration", "start", "end"])?
        .and(
            &f.keys
                .project(&["key", "declaration", "start", "text"])?
                .rename("key", "other")?
                .rename("start", "other_start")?
                .rename("text", "other_text")?,
        )?
        .and_relconst(&Relconst::not_equal("key", "other"))?
        .project(&["key", "start", "end", "other", "other_start", "other_text"])?;
    let uncovered = pairs
        .project(&["key", "other"])?
        .and(
            &f.key_attributes
                .project(&["key", "attribute"])?
                .rename("key", "other")?,
        )?
        .and_not(&f.key_attributes.project(&["key", "attribute"])?)?
        .project(&["key", "other"])?;
    let containing = pairs.and_not(&uncovered)?;
    let contained = containing
        .project(&["key", "other"])?
        .rename("key", "__key")?
        .rename("other", "key")?
        .rename("__key", "other")?;
    let repeated = containing
        .and(&contained)?
        .and_relconst(&Relconst::less("other_start", "start"))?;
    report(found, &repeated, |row| {
        format!("this key is the same as `{}`", row.text("other_text"))
    });
    let reducible = containing.and_not(&contained)?;
    report(found, &reducible, |row| {
        format!(
            "this key contains `{}`, which is a key already",
            row.text("other_text")
        )
    });
    Ok(())
}

/// Types with definitions. A constraint is a condition, so a Boolean. A type can't have a
/// component of its own type, directly or through the components of other types, since types
/// aren't recursive. A type with a definition is a subtype of dummy types, or of one type with
/// possible representations, whose values it constrains with a constraint of its own, by the
/// components of one of those representations. `=` and `<>` are the language's own for every
/// type a program declares, so a program can't declare the functions the prelude's types have
/// them call.
fn definitions(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const unconditional: Relation {
            routine: Integer, defined: Text, expression: Integer, type: Text, start: Integer,
            end: Integer,
        } = (f.constraints project {routine, type} union f.specializations)
            rename {type as defined}
            join f.returned
            join v.expression_types
            where type <> "Boolean"
            join f.expression_spans;
    */
    let unconditional = f
        .constraints
        .project(&["routine", "type"])?
        .or(&f.specializations)?
        .rename("type", "defined")?
        .and(&f.returned)?
        .and(&v.expression_types)?
        .and_not(&constant("type", "Boolean"))?
        .and(&f.expression_spans)?;
    report(found, &unconditional, |row| {
        format!(
            "a constraint is a condition, so it must be a Boolean, but this is `{}`",
            row.text("type")
        )
    });

    /*
        const recursive: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = f.component_uses
            tclose
            where type = uses
            project {type}
            join f.types
            join f.declarations
            where file = f.checked;
    */
    let recursive = f
        .component_uses
        .tclose()?
        .and_relconst(&Relconst::equal("type", "uses"))?
        .project(&["type"])?
        .and(&f.types)?;
    report(found, &in_checked(&recursive, f)?, |row| {
        format!(
            "`{}` can't have a component of its own type, directly or through other types' \
             components, since types aren't recursive",
            row.text("type")
        )
    });

    /*
        const redefined: Relation {
            declaration: Integer, name: Text, file: Text, start: Integer, end: Integer,
        } = f.operators
            where name = "equal" or name = "not_equal"
            project {routine as declaration, name}
            join f.declarations
            where file = f.checked and file <> "prelude";
    */
    // A type with a definition can be a subtype of dummy types, whose values are only their
    // subtypes', and has possible representations of its own then, or of one type with possible
    // representations, which are its too, whose values it constrains with a constraint of its
    // own, by their components. A subtype of a built-in type, which has no possible
    // representation to constrain, isn't supported yet.
    /*
        const represented: Relation {supertype: Text} =
            f.selectors project {type as supertype};

        const dummies: Relation {supertype: Text} =
            f.types
            not matching f.defined
            not matching f.supertypes
            join f.declarations
            where file = "program"
            project {type as supertype};

        const several: Relation {type: Text} =
            f.supertypes where count{f.supertypes{type}} > 1 project {type};

        const subtypes: Relation {
            type: Text, supertype: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = f.supertypes
            matching f.defined
            join f.types
            join f.declarations
            where file = f.checked;

        const unrepresented: Relation {
            type: Text, supertype: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = subtypes not matching represented not matching dummies;

        const unconstrained: Relation {
            type: Text, supertype: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = subtypes
            matching represented
            not matching several
            not matching f.specializations;

        const unrelated: Relation {
            routine: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = f.specializations
            not matching (f.selectors matching f.inherited)
            not matching unrepresented
            join (f.declarations rename {declaration as routine})
            where file = f.checked;
    */
    let represented = f
        .selectors
        .project(&["type"])?
        .rename("type", "supertype")?;
    let dummies = f
        .types
        .and_not(&f.defined)?
        .and_not(&f.supertypes.project(&["type"])?)?
        .and(&f.declarations.and(&constant("file", PROGRAM))?)?
        .project(&["type"])?
        .rename("type", "supertype")?;
    let several = more_than_one(&f.supertypes, "supertype", &["type"])?;
    let subtypes = in_checked(&f.supertypes.and(&f.defined)?.and(&f.types)?, f)?;
    let unrepresented = subtypes.and_not(&represented)?.and_not(&dummies)?;
    report(found, &unrepresented, |row| {
        format!(
            "`{}` is a subtype of `{}`, which has no possible representation, and subtypes of \
             such types aren't supported yet",
            row.text("type"),
            row.text("supertype")
        )
    });
    let unconstrained = subtypes
        .and(&represented)?
        .and_not(&several)?
        .and_not(&f.specializations.project(&["type"])?)?;
    report(found, &unconstrained, |row| {
        format!(
            "`{}` is a subtype of `{}`, so its definition needs a constraint of its own, which \
             says which of `{}`'s values are its",
            row.text("type"),
            row.text("supertype"),
            row.text("supertype")
        )
    });
    let unrelated = f
        .specializations
        .and_not(&f.selectors.and(&f.inherited)?.project(&["type"])?)?
        .and_not(&unrepresented.project(&["type"])?)?
        .rename("routine", "declaration")?;
    report(found, &in_checked(&unrelated, f)?, |row| {
        format!(
            "`{}` has no supertype with possible representations, so each of its constraints \
             belongs to one of its own",
            row.text("type")
        )
    });

    // A program's type with several supertypes has the values they have in common, all of them,
    // so it has no constraint of its own, which would leave some of those values without a most
    // specific type. Possible representations of its own aren't supported yet. Its supertypes
    // must each have possible representations, of one root type, the one with possible
    // representations they are all subtypes of, or they would have no values in common; none
    // can be another's supertype, or the type would have every value of the other; and they
    // must hold their values by the same canonical components. A type that is its own
    // supertype has a problem of its own.
    /*
        const intersections: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = f.types
            matching several
            not matching (proper_supertypes{f} where type = supertype)
            join f.declarations
            where file = f.checked and file = "program";

        const narrowed: Relation {
            routine: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = f.specializations
            matching intersections
            join (f.declarations rename {declaration as routine})
            where file = f.checked;

        const representing: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = intersections matching (f.selectors not matching f.inherited);

        const unshared: Relation {
            type: Text, supertype: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = intersections
            join f.supertypes
            matching (f.types project {type as supertype})
            not matching represented;

        const redundant: Relation {
            type: Text, supertype: Text, other: Text, declaration: Integer, file: Text,
            start: Integer, end: Integer,
        } = join{
            intersections,
            f.supertypes,
            f.supertypes rename {supertype as other},
            proper_supertypes{f} rename {type as supertype, supertype as other},
        };

        const roots: Relation {type: Text} =
            f.selectors
            project {type}
            not matching (f.supertypes matching represented);

        const rooted: Relation {type: Text, root: Text} = union{
            roots extend {root := type},
            proper_supertypes{f} matching (roots rename {type as supertype})
                rename {supertype as root},
        };

        const disjoint: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = intersections
            matching (
                join{f.supertypes, rooted rename {type as supertype}}
                project {type, root}
                where count{...{type}} > 1
            );

        const stored: Relation {type: Text, component: Text} = canonical{f};

        const mismatched: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = intersections
            not matching unshared
            not matching disjoint
            matching union{
                join{stored, f.supertypes matching represented}
                    not matching (stored rename {type as supertype}),
                join{stored rename {type as supertype}, f.supertypes}
                    not matching stored,
            };
    */
    let cyclic = proper_supertypes(f)?
        .and_relconst(&Relconst::equal("type", "supertype"))?
        .project(&["type"])?;
    let intersections = in_checked(&f.types.and(&several)?.and_not(&cyclic)?, f)?
        .and(&constant("file", PROGRAM))?;
    let narrowed = f
        .specializations
        .and(&intersections.project(&["type"])?)?
        .rename("routine", "declaration")?;
    report(found, &in_checked(&narrowed, f)?, |row| {
        format!(
            "`{}` has every value its supertypes have in common, so it has no constraint of its \
             own",
            row.text("type")
        )
    });
    let representing =
        intersections.and(&f.selectors.and_not(&f.inherited)?.project(&["type"])?)?;
    report(found, &representing, |row| {
        format!(
            "`{}` has several supertypes, and a type with several can't have possible \
             representations of its own yet",
            row.text("type")
        )
    });
    let unshared = intersections
        .and(&f.supertypes)?
        .and(&f.types.project(&["type"])?.rename("type", "supertype")?)?
        .and_not(&represented)?;
    report(found, &unshared, |row| {
        format!(
            "`{}` has the values its supertypes have in common, but `{}` has no possible \
             representation, which a type with several supertypes needs of each of them",
            row.text("type"),
            row.text("supertype")
        )
    });
    let redundant = intersections
        .and(&f.supertypes)?
        .and(&f.supertypes.rename("supertype", "other")?)?
        .and(
            &proper_supertypes(f)?.rename_all(&[("type", "supertype"), ("supertype", "other")])?,
        )?;
    report(found, &redundant, |row| {
        format!(
            "`{}` would have every value of `{}`, which is a subtype of `{}`, so it can't be a \
             subtype of both",
            row.text("type"),
            row.text("supertype"),
            row.text("other")
        )
    });
    let roots = f
        .selectors
        .project(&["type"])?
        .and_not(&f.supertypes.and(&represented)?.project(&["type"])?)?;
    let rooted = roots
        .extend(&[Attribute::new("root", Type::Text)], |tuple| {
            vec![tuple[0].clone()]
        })?
        .or(&proper_supertypes(f)?
            .and(&roots.rename("type", "supertype")?)?
            .rename("supertype", "root")?)?;
    let roots_of = f
        .supertypes
        .and(&rooted.rename("type", "supertype")?)?
        .project(&["type", "root"])?;
    let disjoint = intersections.and(&more_than_one(&roots_of, "root", &["type"])?)?;
    report(found, &disjoint, |row| {
        format!(
            "`{}`'s supertypes have no values in common, so it would have none",
            row.text("type")
        )
    });
    let stored = canonical(f)?;
    let holding = f.supertypes.and(&represented)?;
    let mismatched = intersections
        .and_not(&unshared.project(&["type"])?)?
        .and_not(&disjoint.project(&["type"])?)?
        .and(
            &stored
                .and(&holding)?
                .and_not(&stored.rename("type", "supertype")?)?
                .project(&["type"])?
                .or(&stored
                    .rename("type", "supertype")?
                    .and(&holding)?
                    .and_not(&stored)?
                    .project(&["type"])?)?,
        )?;
    report(found, &mismatched, |row| {
        format!(
            "`{}`'s supertypes hold their values by different canonical components, which a \
             type with several supertypes can't have yet",
            row.text("type")
        )
    });

    // A constraint of its own is limited to the components of one of the possible
    // representations its type has from its supertypes, as a representation's constraint is
    // limited to that representation's.
    /*
        const uses: Relation {routine: Integer, component: Text} =
            v.bound
            join f.expressions
            join (f.parameters project {routine, parameter as component, declaration})
            matching f.specializations
            project {routine, component};

        const pairs: Relation {routine: Integer, selector: Integer} =
            f.specializations
            join (f.selectors matching f.inherited rename {routine as selector})
            project {routine, selector};

        const uncovered: Relation {routine: Integer, selector: Integer} =
            join{pairs, uses}
            not matching (f.components project {component, selector})
            project {routine, selector};

        const mixed: Relation {routine: Integer, type: Text, file: Text, start: Integer, end: Integer} =
            f.specializations
            matching uses
            not matching (pairs not matching uncovered)
            join (f.declarations rename {declaration as routine})
            where file = f.checked;
    */
    let uses = v
        .bound
        .and(&f.expressions.project(&["expression", "routine"])?)?
        .and(
            &f.parameters
                .project(&["routine", "parameter", "declaration"])?,
        )?
        .and(&f.specializations.project(&["routine"])?)?
        .project(&["routine", "parameter"])?
        .rename("parameter", "component")?;
    let pairs = f
        .specializations
        .and(
            &f.selectors
                .and(&f.inherited)?
                .rename("routine", "selector")?,
        )?
        .project(&["routine", "selector"])?;
    let uncovered = pairs
        .and(&uses)?
        .and_not(&f.components.project(&["component", "selector"])?)?
        .project(&["routine", "selector"])?;
    let mixed = f
        .specializations
        .and(&uses.project(&["routine"])?)?
        .and_not(&pairs.and_not(&uncovered)?.project(&["routine"])?)?
        .rename("routine", "declaration")?;
    report(found, &in_checked(&mixed, f)?, |_| {
        "a type's constraint of its own is limited to the components of one of its supertypes' \
         possible representations"
            .to_owned()
    });

    if f.checked != PRELUDE {
        let redefined = f
            .operators
            .and(&constant("name", "equal").or(&constant("name", "not_equal"))?)?
            .project(&["routine", "name"])?
            .rename("routine", "declaration")?;
        report(found, &in_checked(&redefined, f)?, |row| {
            format!(
                "`=` and `<>` compare the values of every type, so a program can't declare `{}`",
                row.text("name")
            )
        });
    }

    Ok(())
}

/// Type implementations. An implementation implements a type with a definition, declared in the
/// same file, and a type has at most one; a type with several possible representations, at least
/// one of them its own, must have one, to say how they correspond. A type's representations are
/// its own and its supertypes'. Each definition defines a component of the type, once, with a
/// value of its type, and the canonical components are those of one possible representation: the
/// ones the implementation names, or, where it names none, its supertype's, which only a subtype
/// can leave them to (see [`canonical`]). A value can be selected by any representation, so each
/// one's components must work out the canonical ones, by applying definitions whose components
/// are known until nothing more is, the type's own and its supertypes'; and `.` can read any
/// component, so the canonical ones must work out every other. Components of one name, in two of
/// a type's representations, are one component, which `.` reads by its name, so they have one
/// type. A definition also works out backwards, giving one of the components it uses from the
/// one it defines and the others it uses, where Algebra A's keys allow it (see [`solvable`]).
/// Returns `{type, component, uses}`, the components each definition of the checked file uses,
/// `{type, component, solved}`, those it can be worked out backwards for, and `{type,
/// component}`, the canonical components of each type with a definition.
fn implementations(
    f: &Facts,
    v: &Variables,
    catalog: &Catalog,
    found: &mut Vec<Diagnostic>,
) -> Result<(Relation, Relation, Relation), Error> {
    // The types with definitions, each with the file that declares it.
    /*
        const defined: Relation {type: Text, file: Text} =
            f.selectors
            join (f.declarations rename {declaration as routine})
            project {type, file};

        const declared: Relation {
            implementation: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = f.implementations rename {implementation as declaration}
            join f.declarations
            rename {declaration as implementation};
    */
    let defined = f
        .selectors
        .and(&f.declarations.rename("declaration", "routine")?)?
        .project(&["type", "file"])?;
    let declared = f
        .implementations
        .rename("implementation", "declaration")?
        .and(&f.declarations)?
        .rename("declaration", "implementation")?;

    // Implementations of what they can't implement.
    /*
        const elsewhere: Relation {
            implementation: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = declared
            where file = f.checked
            not matching defined
            matching (defined project {type});

        const undefined: Relation {
            implementation: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = declared
            where file = f.checked
            not matching (defined project {type})
            matching ((f.types union f.aliases) project {type});
    */
    let here = declared.and(&constant("file", f.checked))?;
    let elsewhere = here.and_not(&defined)?.and(&defined.project(&["type"])?)?;
    report(found, &elsewhere, |row| {
        format!(
            "`{}` is declared in another file, which alone can implement it",
            row.text("type")
        )
    });
    let undefined = here
        .and_not(&defined.project(&["type"])?)?
        .and(&f.types.or(&f.aliases)?.project(&["type"])?)?;
    report(found, &undefined, |row| {
        format!(
            "`{}` has no definition, so it has no implementation",
            row.text("type")
        )
    });

    // What follows is about the implementations of types with definitions, in the same file.
    /*
        const valid: Relation {implementation: Integer, type: Text} =
            here matching defined project {implementation, type};
    */
    let valid = here.and(&defined)?.project(&["implementation", "type"])?;

    // At most one implementation of a type, and one for each type with several representations.
    /*
        const doubled: Relation {
            implementation: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = here where count{f.implementations{type}} > 1;

        const unimplemented: Relation {
            type: Text, declaration: Integer, file: Text, start: Integer, end: Integer,
        } = f.types
            matching (f.selectors where count{f.selectors{type}} > 1 project {type})
            matching (f.selectors not matching f.inherited)
            not matching f.implementations
            join f.declarations
            where file = f.checked;
    */
    let doubled = here.and(&more_than_one(
        &f.implementations,
        "implementation",
        &["implementation", "type"],
    )?)?;
    report(found, &doubled, |row| {
        format!(
            "there is more than one implementation of `{}`",
            row.text("type")
        )
    });
    let several =
        more_than_one(&f.selectors, "routine", &["routine", "type"])?.project(&["type"])?;
    let unimplemented = f
        .types
        .and(&several)?
        .and(&f.selectors.and_not(&f.inherited)?.project(&["type"])?)?
        .and_not(&f.implementations.project(&["type"])?)?;
    report(found, &in_checked(&unimplemented, f)?, |row| {
        format!(
            "`{}` has several possible representations, so it needs an implementation, which \
             says how they correspond",
            row.text("type")
        )
    });

    // Components of one name are one component, of one type.
    /*
        const typed: Relation {type: Text, component: Text, component_type: Text} =
            f.components project {type, component, component_type};

        const mistyped_components: Relation {
            type: Text, component: Text, declaration: Integer, file: Text, start: Integer,
            end: Integer,
        } = typed
            where count{typed{type, component}} > 1
            project {type, component}
            join f.types
            join f.declarations
            where file = f.checked;
    */
    let mistyped_components = more_than_one(
        &f.components
            .project(&["type", "component", "component_type"])?,
        "component_type",
        &["type", "component"],
    )?
    .and(&f.types)?;
    report(found, &in_checked(&mistyped_components, f)?, |row| {
        format!(
            "`{}` has components named `{}` of more than one type",
            row.text("type"),
            row.text("component")
        )
    });

    // Each definition defines one of the type's components, once, with a value of its type.
    /*
        const definitions: Relation {
            routine: Integer, implementation: Integer, component: Text, start: Integer,
            end: Integer, type: Text,
        } = f.definitions join valid;

        const strangers: Relation {
            routine: Integer, implementation: Integer, component: Text, start: Integer,
            end: Integer, type: Text,
        } = definitions not matching f.components;

        const redefined: Relation {
            routine: Integer, implementation: Integer, component: Text, start: Integer,
            end: Integer, type: Text,
        } = definitions where count{definitions{implementation, component}} > 1;

        const mistyped: Relation {
            routine: Integer, component: Text, defined: Text, component_type: Text,
            expression: Integer, type: Text, start: Integer, end: Integer,
        } = join{
                definitions project {routine, component, type as defined},
                f.components project {type as defined, component, component_type},
                f.returned,
                v.expression_types,
            }
            where type <> component_type
            not matching (proper_supertypes{f} rename {supertype as component_type})
            join f.expression_spans;
    */
    let definitions = f.definitions.and(&valid)?;
    let strangers = definitions.and_not(&f.components.project(&["type", "component"])?)?;
    report(found, &strangers, |row| {
        format!(
            "`{}` has no component `{}`",
            row.text("type"),
            row.text("component")
        )
    });
    let redefined = definitions.and(&more_than_one(
        &definitions.project(&["routine", "implementation", "component"])?,
        "routine",
        &["routine"],
    )?)?;
    report(found, &redefined, |row| {
        format!("`{}` is defined more than once", row.text("component"))
    });
    let mistyped = unfitting(
        f,
        &definitions
            .project(&["routine", "component", "type"])?
            .rename("type", "defined")?
            .and(
                &f.components
                    .project(&["type", "component", "component_type"])?
                    .rename("type", "defined")?,
            )?
            .and(&f.returned)?
            .and(&v.expression_types)?,
        "type",
        "component_type",
    )?
    .and(&f.expression_spans)?;
    report(found, &mistyped, |row| {
        format!(
            "`{}` takes `{}`, but this value is `{}`",
            row.text("component"),
            row.text("component_type"),
            row.text("type")
        )
    });

    // The canonical components are one representation's. A type without a supertype with
    // possible representations has no canonical components to take, so its implementation names
    // them.
    /*
        const named: Relation {
            implementation: Integer, component: Text, start: Integer, end: Integer, type: Text,
        } = f.canonical join valid;

        const unknown: Relation {
            implementation: Integer, component: Text, start: Integer, end: Integer, type: Text,
        } = named not matching f.components;

        const unnamed_roots: Relation {
            implementation: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = here
            matching valid
            not matching named
            not matching (f.selectors matching f.inherited);

        const stored: Relation {type: Text, component: Text} = canonical{f};

        const pairs: Relation {implementation: Integer, type: Text, selector: Integer} =
            valid join (f.selectors rename {routine as selector});

        const unnamed: Relation {implementation: Integer, selector: Integer} =
            join{pairs, f.components project {type, component, selector}}
            not matching stored
            project {implementation, selector};

        const unrepresented: Relation {implementation: Integer, selector: Integer} =
            join{pairs, stored}
            not matching (f.components project {component, selector})
            project {implementation, selector};

        const chosen: Relation {implementation: Integer, type: Text, selector: Integer} =
            pairs not matching unnamed not matching unrepresented;

        const uncanonical: Relation {
            implementation: Integer, type: Text, file: Text, start: Integer, end: Integer,
        } = here matching valid not matching chosen not matching unnamed_roots;
    */
    let named = f.canonical.and(&valid)?;
    let unknown = named.and_not(&f.components.project(&["type", "component"])?)?;
    report(found, &unknown, |row| {
        format!(
            "`{}` has no component `{}`",
            row.text("type"),
            row.text("component")
        )
    });
    let unnamed_roots = here
        .and(&valid)?
        .and_not(&named.project(&["implementation"])?)?
        .and_not(&f.selectors.and(&f.inherited)?.project(&["type"])?)?;
    report(found, &unnamed_roots, |row| {
        format!(
            "`{}` has no supertype to take canonical components from, so its implementation \
             names them",
            row.text("type")
        )
    });
    let stored = canonical(f)?;
    let pairs = valid.and(&f.selectors.rename("routine", "selector")?)?;
    let unnamed = pairs
        .and(&f.components.project(&["type", "component", "selector"])?)?
        .and_not(&stored)?
        .project(&["implementation", "selector"])?;
    let unrepresented = pairs
        .and(&stored)?
        .and_not(&f.components.project(&["component", "selector"])?)?
        .project(&["implementation", "selector"])?;
    let chosen = pairs.and_not(&unnamed)?.and_not(&unrepresented)?;
    let uncanonical = here
        .and(&valid)?
        .and_not(&chosen.project(&["implementation"])?)?
        .and_not(&unnamed_roots)?;
    report(found, &uncanonical, |row| {
        format!(
            "the canonical components must be those of one of `{}`'s possible representations",
            row.text("type")
        )
    });

    // What each definition uses: the components its value names, each where it names it.
    /*
        const naming: Relation {routine: Integer, expression: Integer, component: Text} =
            v.bound
            join f.expressions
            join (f.parameters project {routine, parameter as component, declaration})
            matching definitions
            project {routine, expression, component};

        const uses: Relation {routine: Integer, uses: Text} =
            naming project {routine, component as uses};
    */
    let naming = v
        .bound
        .and(&f.expressions.project(&["expression", "routine"])?)?
        .and(
            &f.parameters
                .project(&["routine", "parameter", "declaration"])?,
        )?
        .and(&definitions.project(&["routine"])?)?
        .project(&["routine", "expression", "parameter"])?
        .rename("parameter", "component")?;
    let uses = naming
        .project(&["routine", "component"])?
        .rename("component", "uses")?;
    let solved_by = solvable(f, v, catalog, &naming)?;

    // What each representation's components work out, applying every definition whose components
    // are known, the type's own and its supertypes', until a round finds nothing more. Only the
    // implementations whose canonical components are one representation's are worked out.
    /*
        const sources: Relation {selector: Integer, type: Text} =
            chosen project {type} join (f.selectors rename {routine as selector});

        const defining: Relation {type: Text, component: Text, routine: Integer} =
            definitions project {type, component, routine}
            union (
                definitions
                project {type as supertype, component, routine}
                join proper_supertypes{f}
                project {type, component, routine}
            );

        var known: Relation {selector: Integer, component: Text} :=
            f.components matching sources project {selector, component};
        loop [
            const waiting: Relation {selector: Integer, type: Text, component: Text, routine: Integer} =
                join{sources, defining} not matching known;

            const unmet: Relation {selector: Integer, routine: Integer} =
                join{waiting project {selector, routine}, uses rename {uses as component}}
                not matching known
                project {selector, routine};

            -- Backwards: a definition whose component is known, and all of whose uses are but
            -- the one it can be worked out for.
            const backwards: Relation {selector: Integer, routine: Integer, solved: Text} =
                join{sources, defining, known, solved_by}
                project {selector, routine, solved}
                not matching (known rename {component as solved});

            const blocked: Relation {selector: Integer, routine: Integer, solved: Text} =
                join{backwards, uses rename {uses as component}}
                where component <> solved
                not matching known
                project {selector, routine, solved};

            const more: Relation {selector: Integer, component: Text} = union{
                known,
                waiting not matching unmet project {selector, component},
                backwards not matching blocked project {selector, solved as component},
            };
            if more = known then [ break; ];
            known := more;
        ] while true;
    */
    let sources = chosen
        .project(&["type"])?
        .and(&f.selectors.rename("routine", "selector")?)?;
    let own = definitions.project(&["type", "component", "routine"])?;
    let defining = own.or(&own
        .rename("type", "supertype")?
        .and(&proper_supertypes(f)?)?
        .project(&["type", "component", "routine"])?)?;
    let mut known = f
        .components
        .and(&sources)?
        .project(&["selector", "component"])?;
    loop {
        let waiting = sources.and(&defining)?.and_not(&known)?;
        let unmet = waiting
            .project(&["selector", "routine"])?
            .and(&uses.rename("uses", "component")?)?
            .and_not(&known)?
            .project(&["selector", "routine"])?;
        let backwards = sources
            .and(&defining)?
            .and(&known)?
            .and(&solved_by)?
            .project(&["selector", "routine", "solved"])?
            .and_not(&known.rename("component", "solved")?)?;
        let blocked = backwards
            .and(&uses.rename("uses", "component")?)?
            .and_relconst(&Relconst::not_equal("component", "solved"))?
            .and_not(&known)?
            .project(&["selector", "routine", "solved"])?;
        let more = known
            .or(&waiting
                .and_not(&unmet)?
                .project(&["selector", "component"])?)?
            .or(&backwards
                .and_not(&blocked)?
                .project(&["selector", "solved"])?
                .rename("solved", "component")?)?;
        if more == known {
            break;
        }
        known = more;
    }

    // Each representation must work out the canonical components, and the canonical one every
    // component.
    /*
        const required: Relation {selector: Integer, implementation: Integer, component: Text} =
            union{
                join{sources, chosen project {implementation, type}, stored}
                    project {selector, implementation, component},
                join{chosen, f.components project {type, component}}
                    project {selector, implementation, component},
            };

        const missing: Relation {
            selector: Integer, implementation: Integer, component: Text, type: Text, file: Text,
            start: Integer, end: Integer, components: Text,
        } = required not matching known join here join f.representations;
    */
    let required = sources
        .and(&chosen.project(&["implementation", "type"])?)?
        .and(&stored)?
        .project(&["selector", "implementation", "component"])?
        .or(&chosen
            .and(&f.components.project(&["type", "component"])?)?
            .project(&["selector", "implementation", "component"])?)?;
    let missing = required
        .and_not(&known)?
        .and(&here)?
        .and(&f.representations)?;
    report(found, &missing, |row| {
        format!(
            "`{}` can't be worked out from {}",
            row.text("component"),
            row.text("components")
        )
    });

    // What the code generator needs to work out components in the order they can be.
    /*
        const definition_uses: Relation {type: Text, component: Text, uses: Text} =
            definitions join here project {type, component, routine}
            join uses
            project {type, component, uses};

        const solvable: Relation {type: Text, component: Text, solved: Text} =
            definitions join here project {type, component, routine}
            join solved_by
            project {type, component, solved};
    */
    let checked = definitions
        .and(&here.project(&["implementation"])?)?
        .project(&["type", "component", "routine"])?;
    Ok((
        checked
            .and(&uses)?
            .project(&["type", "component", "uses"])?,
        checked
            .and(&solved_by)?
            .project(&["type", "component", "solved"])?,
        stored,
    ))
}

/// `{type, component}`: the canonical components of each type with a definition, which the
/// values whose most specific type it is hold: those its implementation names; or those of its
/// only possible representation, if that is its own; or else those of its supertype with
/// possible representations, which a type with a definition has one of at most.
fn canonical(f: &Facts) -> Result<Relation, Error> {
    /*
        const single: Relation {type: Text} =
            f.selectors where count{f.selectors{type}} = 1 project {type};

        const named: Relation {type: Text, component: Text} =
            f.canonical join f.implementations project {type, component};

        var canonical: Relation {type: Text, component: Text} := union{
            named,
            f.components
                matching single
                not matching (f.inherited rename {routine as selector})
                not matching (named project {type})
                project {type, component},
        };
        loop [
            const more: Relation {type: Text, component: Text} = union{
                canonical,
                f.supertypes
                    matching f.selectors
                    not matching canonical
                    join (canonical rename {type as supertype})
                    project {type, component},
            };
            if more = canonical then [ break; ];
            canonical := more;
        ] while true;
    */
    let single = f.selectors.project(&["type"])?.and_not(&more_than_one(
        &f.selectors,
        "routine",
        &["type"],
    )?)?;
    let named = f
        .canonical
        .and(&f.implementations)?
        .project(&["type", "component"])?;
    let mut canonical = named.or(&f
        .components
        .and(&single)?
        .and_not(&f.inherited.rename("routine", "selector")?)?
        .and_not(&named.project(&["type"])?)?
        .project(&["type", "component"])?)?;
    loop {
        let more = canonical.or(&f
            .supertypes
            .and(&f.selectors.project(&["type"])?)?
            .and_not(&canonical.project(&["type"])?)?
            .and(&canonical.rename("type", "supertype")?)?
            .project(&["type", "component"])?)?;
        if more == canonical {
            break;
        }
        canonical = more;
    }
    Ok(canonical)
}

/// `{routine, solved}`: the components each definition of a type's implementation can be worked
/// out backwards for, given the component it defines and the others it uses. `naming` is
/// `{routine, expression, component}`, each component a definition's value names, where it names
/// it. Its value must name it once, with nothing between it and the value but operations in
/// which its role is determined by the others and the result, as one of the keys of the
/// operator's relconst says, since Algebra A runs a relconst from any of its keys: `high` in
/// `stop = high + 1`, since `+` on Integers has the key {right, add}, but not in `stop := high *
/// 2`, nor in Approximate arithmetic, which rounds. A value that is the component itself is a
/// copy of it, which works out backwards too.
fn solvable(
    f: &Facts,
    v: &Variables,
    catalog: &Catalog,
    naming: &Relation,
) -> Result<Relation, Error> {
    /*
        const roots: Relation {routine: Integer, expression: Integer} =
            f.returned matching naming;

        const once: Relation {routine: Integer, expression: Integer, component: Text} =
            naming not matching (naming where count{naming{routine, component}} > 1);

        const steps: Relation {operand: Integer, expression: Integer} =
            f.operands
            matching determined_roles{f, catalog, types: v.expression_types}
            project {operand, expression};

        const solvable: Relation {routine: Integer, solved: Text} = union{
            join{once, roots} project {routine, component as solved},
            join{once rename {expression as operand}, steps tclose, roots}
                project {routine, component as solved},
        };
    */
    let roots = f.returned.and(&naming.project(&["routine"])?)?;
    let repeated = more_than_one(naming, "expression", &["routine", "component"])?;
    let once = naming.and_not(&repeated)?;
    let steps = f
        .operands
        .and(&determined_roles(f, catalog, &v.expression_types)?)?
        .project(&["operand", "expression"])?;
    let direct = once.and(&roots)?.project(&["routine", "component"])?;
    let through = once
        .rename("expression", "operand")?
        .and(&steps.tclose()?)?
        .and(&roots)?
        .project(&["routine", "component"])?;
    direct.or(&through)?.rename("component", "solved")
}

/// `{expression, role}`: the roles of the operands of operations of the prelude's built-in
/// operators that the operator's other roles and its result determine, as one of the keys of its
/// relconst says, for the signature each operation is of: `left` and `right` of `+` on Integers,
/// and `operand` of `-`, but neither operand of `*`, nor of `+` on Approximates.
fn determined_roles(f: &Facts, catalog: &Catalog, types: &Relation) -> Result<Relation, Error> {
    let signatures = fitting(f, catalog, types)?
        .and(
            &f.operators
                .project(&["routine", "name"])?
                .rename("routine", "signature")?,
        )?
        .and_not(&f.bodies.rename("routine", "signature")?)?;
    let parameters = f
        .parameters
        .project(&["routine", "parameter", "type"])?
        .rename("routine", "signature")?;
    let results = f.results.rename("routine", "signature")?;
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in signatures.tuples() {
        let row = Row {
            relation: &signatures,
            tuple,
        };
        let name = row.text("name");
        let Some(operator) = detour_algebra::Operator::ALL
            .iter()
            .copied()
            .find(|operator| operator.name() == name)
        else {
            continue;
        };
        let signature = row.integer("signature");
        let type_of = |relation: &Relation, role: Option<&str>| -> Option<Type> {
            relation.tuples().iter().find_map(|tuple| {
                let row = Row { relation, tuple };
                (row.integer("signature") == signature
                    && role.is_none_or(|role| row.text("parameter") == role))
                .then(|| scalar(row.text("type")))
                .flatten()
            })
        };
        let roles = operator.roles();
        let mut engine_types: Vec<Type> = Vec::new();
        for role in &roles[..operator.arity()] {
            match type_of(&parameters, Some(role)) {
                Some(ty) => engine_types.push(ty),
                None => break,
            }
        }
        match type_of(&results, None) {
            Some(ty) if engine_types.len() == operator.arity() => engine_types.push(ty),
            _ => continue,
        }
        let keys = operator.keys(&engine_types);
        for (position, role) in roles[..operator.arity()].iter().enumerate() {
            if keys.iter().any(|key| !key.contains(&position)) {
                rows.push(vec![row.value("expression").clone(), (*role).into()]);
            }
        }
    }
    Relation::new(
        vec![
            Attribute::new("expression", Type::Integer),
            Attribute::new("role", Type::Text),
        ],
        rows,
    )
}

/// The engine's type for one of the prelude's scalar types, by name, if it is one an operator's
/// relconst takes.
fn scalar(name: &str) -> Option<Type> {
    match name {
        "Boolean" => Some(Type::Boolean),
        "Integer" => Some(Type::Integer),
        "Text" => Some(Type::Text),
        "Approximate" => Some(Type::Approximate),
        "Binary" => Some(Type::Binary),
        _ => None,
    }
}

/// `in` takes a relation on its right, and on its left, a tuple with the relation's attributes,
/// or a value of the type of its only attribute.
fn memberships(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const elements: Relation {expression: Integer, element: Integer, element_type: Text} =
            f.memberships
            project {expression, element}
            join (v.expression_types rename {expression as element, type as element_type});

        const relations: Relation {expression: Integer, relation: Integer, relation_type: Text} =
            f.memberships
            project {expression, relation}
            join (v.expression_types rename {expression as relation, type as relation_type});

        const related: Relation {relation_type: Text} =
            v.chain.relation_types rename {type as relation_type};

        const unrelated: Relation {
            expression: Integer, relation: Integer, relation_type: Text, start: Integer,
            end: Integer,
        } = relations
            not matching related
            join (f.expression_spans rename {expression as relation});

        const unlike: Relation {
            expression: Integer, element_type: Text, relation_type: Text, start: Integer,
            end: Integer,
        } = join{
            elements project {expression, element_type},
            relations matching related project {expression, relation_type},
        }
            not matching membership_types{f, types: v.expression_types}
            join f.expression_spans;
    */
    let elements = f.memberships.project(&["expression", "element"])?.and(
        &v.expression_types
            .rename_all(&[("expression", "element"), ("type", "element_type")])?,
    )?;
    let relations = f.memberships.project(&["expression", "relation"])?.and(
        &v.expression_types
            .rename_all(&[("expression", "relation"), ("type", "relation_type")])?,
    )?;
    let related = v.chain.relation_types.rename("type", "relation_type")?;

    let unrelated = relations
        .and_not(&related)?
        .and(&f.expression_spans.rename("expression", "relation")?)?;
    report(found, &unrelated, |row| {
        format!(
            "`in` takes a relation on its right, but this is `{}`",
            row.text("relation_type")
        )
    });
    let unlike = elements
        .project(&["expression", "element_type"])?
        .and(
            &relations
                .and(&related)?
                .project(&["expression", "relation_type"])?,
        )?
        .and_not(&membership_types(f, &v.expression_types)?.project(&["expression"])?)?
        .and(&f.expression_spans)?;
    report(found, &unlike, |row| {
        format!(
            "`in` takes a tuple with the relation's attributes, or a value of the type of its \
             only attribute, but these are `{}` and `{}`",
            row.text("element_type"),
            row.text("relation_type")
        )
    });
    Ok(())
}

/// `{expression, type}`: the type of each `in` whose tuple is of the tuple type of its
/// relation's heading, or whose value fits the relation's only attribute, Boolean. The two can't
/// both hold, since an attribute's type would have to be a tuple type with that attribute.
fn membership_types(f: &Facts, types: &Relation) -> Result<Relation, Error> {
    /*
        const elements: Relation {expression: Integer, type: Text} =
            f.memberships join (types rename {expression as element}) project {expression, type};

        const relations: Relation {expression: Integer, type: Text} =
            f.memberships join (types rename {expression as relation}) project {expression, type};

        const tuples: Relation {expression: Integer} =
            relation_types_of_tuple_types{elements} join relations project {expression};

        const headings: Relation {type: Text, attribute: Text, attribute_type: Text} =
            headings_of_types{relations project {type}};

        const only: Relation {type: Text, attribute_type: Text} =
            headings
            not matching (headings
                join (headings rename {attribute as other, attribute_type as other_type})
                where attribute <> other)
            project {type, attribute_type};

        const values: Relation {expression: Integer} =
            relations
            join only
            project {expression, attribute_type}
            join (elements rename {type as value})
            where value = attribute_type
                or {type: value, supertype: attribute_type} in proper_supertypes{f}
            project {expression};

        const membership_types: Relation {expression: Integer, type: Text} =
            (tuples union values) times Relation{ {type: "Boolean"} };
    */
    let elements = f
        .memberships
        .and(&types.rename("expression", "element")?)?
        .project(&["expression", "type"])?;
    let relations = f
        .memberships
        .and(&types.rename("expression", "relation")?)?
        .project(&["expression", "type"])?;
    let tuples = relation_types_of_tuple_types(&elements)?
        .and(&relations)?
        .project(&["expression"])?;

    let headings = headings_of_types(&relations.project(&["type"])?)?;
    let others = headings
        .and(&headings.rename_all(&[("attribute", "other"), ("attribute_type", "other_type")])?)?
        .and_relconst(&Relconst::not_equal("attribute", "other"))?
        .project(&["type", "attribute"])?;
    let only = headings
        .and_not(&others)?
        .project(&["type", "attribute_type"])?;
    let offered = relations
        .and(&only)?
        .project(&["expression", "attribute_type"])?
        .and(&elements.rename("type", "value")?)?;
    let values = offered
        .and_not(&unfitting(f, &offered, "value", "attribute_type")?)?
        .project(&["expression"])?;

    tuples.or(&values)?.and(&constant("type", "Boolean"))
}

/// `{expression, type}`: the type of each shorthand's operand that is a relation, its own, or a
/// tuple, the relation type of its heading, since the shorthand takes it as the relation of it.
fn as_relation_types(f: &Facts, chain: &Chain, types: &Relation) -> Result<Relation, Error> {
    /*
        const operands: Relation {expression: Integer, type: Text} =
            f.as_relations
            join (types rename {expression as operand})
            project {expression, type};

        const tuples: Relation {expression: Integer, type: Text} =
            operands matching tuple_types{operands project {type}};

        const as_relation_types: Relation {expression: Integer, type: Text} = union{
            operands matching chain.relation_types,
            types_of_headings{
                attributes: tuples
                    join headings_of_tuple_types{tuples project {type}}
                    project {expression, attribute, attribute_type as type},
                expressions: tuples project {expression},
            },
        };
    */
    let operands = f
        .as_relations
        .and(&types.rename("expression", "operand")?)?
        .project(&["expression", "type"])?;
    let tuples = operands.and(&tuple_types(&operands.project(&["type"])?)?)?;
    let attributes = tuples
        .and(&headings_of_tuple_types(&tuples.project(&["type"])?)?)?
        .project(&["expression", "attribute", "attribute_type"])?
        .rename("attribute_type", "type")?;
    operands.and(&chain.relation_types)?.or(&types_of_headings(
        &attributes,
        &tuples.project(&["expression"])?,
    )?)
}

/// `not_relations`, operands of operations that aren't relations, `{expression, …}`, split
/// into those of operations the program wrote, and the targets of the shorthands the parser
/// wrote those operations for, which are where `keywords` (`{expression, start, end}`) says
/// their keywords are: the shorthand's, with `shorthand` added, but where a `where`,
/// `matching`, or `not matching` picks the tuples the shorthand changes, which the program
/// wrote, and which says what is wrong already.
fn shorthands_apart(
    f: &Facts,
    keywords: &Relation,
    not_relations: &Relation,
) -> Result<(Relation, Relation), Error> {
    /*
        const written: Relation {expression: Integer, shorthand: Text, picked: Boolean} =
            keywords join f.shorthands project {expression, shorthand, picked};

        const own: Relation {…} = not_relations not matching written;

        const targets: Relation {…} =
            not_relations join (written where not picked project {expression, shorthand});
    */
    let written = keywords
        .and(&f.shorthands)?
        .project(&["expression", "shorthand", "picked"])?;
    let own = not_relations.and_not(&written.project(&["expression"])?)?;
    let targets = not_relations.and(
        &written
            .and(&constant("picked", false))?
            .project(&["expression", "shorthand"])?,
    )?;
    Ok((own, targets))
}

/// Reports each shorthand's target, in `targets` (`{shorthand, type, start, end, …}`), that isn't
/// the relation it changes.
fn report_targets(found: &mut Vec<Diagnostic>, targets: &Relation) {
    report(found, targets, |row| {
        format!(
            "`{}` changes a relation, but this is `{}`",
            row.text("shorthand"),
            row.text("type")
        )
    });
}

/// The operands of the shorthands that take a relation or a tuple must be one.
fn shorthand_operands(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const unfit: Relation {
            expression: Integer, operand: Integer, shorthand: Text, type: Text, start: Integer,
            end: Integer,
        } = f.as_relations
            join (v.expression_types rename {expression as operand})
            not matching v.chain.relation_types
            not matching tuple_types{v.expression_types project {type}}
            join (f.expression_spans rename {expression as operand});
    */
    let unfit = f
        .as_relations
        .and(&v.expression_types.rename("expression", "operand")?)?
        .and_not(&v.chain.relation_types)?
        .and_not(&tuple_types(&v.expression_types.project(&["type"])?)?)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    report(found, &unfit, |row| {
        format!(
            "`{}` takes a relation or a tuple, but this is `{}`",
            row.text("shorthand"),
            row.text("type")
        )
    });
    Ok(())
}

/// `{expression, type}`: the type of each extraction whose operand is a tuple with the
/// attribute it names, or a value of a type with the component it names, which is that
/// attribute's or that component's type.
fn extraction_types(f: &Facts, types: &Relation) -> Result<Relation, Error> {
    /*
        const extraction_types: Relation {expression: Integer, type: Text} =
            f.extractions
            join (types rename {expression as operand})
            join parts{f, types: types project {type}}
            project {expression, attribute_type as type};
    */
    f.extractions
        .and(&types.rename("expression", "operand")?)?
        .and(&parts(f, &types.project(&["type"])?)?)?
        .project(&["expression", "attribute_type"])?
        .rename("attribute_type", "type")
}

/// `{type, attribute, attribute_type}`: the attributes of each tuple type among the `type`s of
/// `types`, as [`headings_of_tuple_types`] has them, and the components of each type with a
/// definition, which `.` reads as it reads a tuple's attributes.
fn parts(f: &Facts, types: &Relation) -> Result<Relation, Error> {
    /*
        const parts: Relation {type: Text, attribute: Text, attribute_type: Text} = union{
            headings_of_tuple_types{types},
            f.components
                project {type, component, component_type}
                matching types
                rename {component as attribute, component_type as attribute_type},
        };
    */
    headings_of_tuple_types(types)?.or(&f
        .components
        .project(&["type", "component", "component_type"])?
        .and(types)?
        .rename_all(&[
            ("component", "attribute"),
            ("component_type", "attribute_type"),
        ])?)
}

/// The operations of the relational chain take relations, and the attributes they name must be
/// their operand's. `group` gathers attributes into one that it doesn't keep, and `ungroup`
/// spreads out an attribute whose values are relations with attributes, none of which it keeps.
/// The result of `project` or `rename` can't have two attributes of one name, and `extend` adds
/// only attributes its operand doesn't have.
fn relational_chain(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let chain = &v.chain;
    /*
        const chain: Chain = v.chain;

        const not_relations: Relation {
            expression: Integer, operand: Integer, operator: Text, type: Text, start: Integer,
            end: Integer,
        } = f.chained
            join (v.expression_types rename {expression as operand})
            not matching chain.relations
            join (f.expression_spans rename {expression as operand});

        const missing: Relation {
            expression: Integer, attribute: Text, operator: Text, start: Integer, end: Integer,
        } = f.listed_spans
            matching chain.relations
            not matching chain.attributes
            join f.chained
            project {expression, attribute, operator, start, end};
    */
    let not_relations = f
        .chained
        .and(&v.expression_types.rename("expression", "operand")?)?
        .and_not(&chain.relations)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    report(found, &not_relations, |row| {
        format!(
            "`{}` takes a relation, but this is `{}`",
            row.text("operator"),
            row.text("type")
        )
    });
    let named = chain.attributes.project(&["expression", "attribute"])?;
    let missing = f
        .listed_spans
        .and(&chain.relations.project(&["expression"])?)?
        .and_not(&named)?
        .and(&f.chained.project(&["expression", "operator"])?)?;
    report(found, &missing, |row| {
        format!(
            "there is no `{}` to {}",
            row.text("attribute"),
            row.text("operator")
        )
    });

    // `group`'s new attribute can't be one it keeps.
    /*
        const clashing: Relation {
            expression: Integer, name: Text, start: Integer, end: Integer,
        } = f.groupings
            matching (
                chain.attributes
                not matching f.listed
                join f.groupings
                where attribute = name
            )
            join f.grouping_spans;
    */
    let clashing = f
        .groupings
        .and(
            &named
                .and_not(&f.listed.project(&["expression", "attribute"])?)?
                .and(&f.groupings)?
                .and_relconst(&Relconst::equal("attribute", "name"))?
                .project(&["expression"])?,
        )?
        .and(&f.grouping_spans)?;
    report(found, &clashing, |row| {
        format!("the result already has an attribute `{}`", row.text("name"))
    });

    // `tclose` takes a relation with two attributes of the same type.
    /*
        const unclosable: Relation {
            expression: Integer, operand: Integer, type: Text, start: Integer, end: Integer,
        } = chain.relations
            where operator = "tclose"
            not matching closable{chain}
            join f.chained
            project {expression, operand, type}
            join (f.expression_spans rename {expression as operand});
    */
    let unclosable = chain
        .relations
        .and(&constant("operator", "tclose"))?
        .and_not(&closable(chain)?)?
        .and(&f.chained)?
        .project(&["expression", "operand", "type"])?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    report(found, &unclosable, |row| {
        format!(
            "`tclose` takes a relation with two attributes of the same type, but this is `{}`",
            row.text("type")
        )
    });

    // `ungroup`'s attribute must hold relations with attributes, and `unwrap`'s tuples with
    // attributes, and none that it keeps.
    /*
        const spreading: Relation {
            operator: Text, type: Text, attribute: Text, attribute_type: Text,
        } = chain.spreading{};

        const spread: Relation {
            expression: Integer, operator: Text, attribute: Text, attribute_type: Text,
            start: Integer, end: Integer,
        } = f.listed_spans
            join (f.chained where operator = "ungroup" or operator = "unwrap"
                project {expression, operator})
            join (chain.attributes rename {type as attribute_type});

        const flat: Relation {
            expression: Integer, operator: Text, attribute: Text, attribute_type: Text,
            start: Integer, end: Integer,
        } = spread not matching (spreading project {operator, type as attribute_type});

        const doubled: Relation {
            expression: Integer, operator: Text, attribute: Text, inner: Text, start: Integer,
            end: Integer,
        } = spread
            join (spreading project {operator, type as attribute_type, attribute as inner})
            where inner <> attribute
            matching (chain.attributes project {expression, attribute as inner})
            project {expression, operator, attribute, inner, start, end};
    */
    let spreading = chain.spreading()?;
    let spread = f
        .listed_spans
        .and(
            &f.chained
                .and(&constant("operator", "ungroup").or(&constant("operator", "unwrap"))?)?
                .project(&["expression", "operator"])?,
        )?
        .and(&chain.attributes.rename("type", "attribute_type")?)?;
    let flat = spread.and_not(
        &spreading
            .project(&["operator", "type"])?
            .rename("type", "attribute_type")?,
    )?;
    let values = |row: &Row| match row.text("operator") {
        "ungroup" => "relation",
        _ => "tuple",
    };
    report(found, &flat, |row| {
        format!(
            "`{}` is `{}`, not a {} with attributes",
            row.text("attribute"),
            row.text("attribute_type"),
            values(row)
        )
    });
    let doubled = spread
        .and(
            &spreading
                .project(&["operator", "type", "attribute"])?
                .rename_all(&[("type", "attribute_type"), ("attribute", "inner")])?,
        )?
        .and_relconst(&Relconst::not_equal("inner", "attribute"))?
        .and(&named.rename("attribute", "inner")?)?
        .project(&[
            "expression",
            "operator",
            "attribute",
            "inner",
            "start",
            "end",
        ])?;
    report(found, &doubled, |row| {
        let doing = match row.text("operator") {
            "ungroup" => "ungrouping",
            _ => "unwrapping",
        };
        format!(
            "{doing} `{}` would give two attributes named `{}`",
            row.text("attribute"),
            row.text("inner")
        )
    });

    // Nor can a projection's result or a renaming's.
    /*
        const twice: Relation {expression: Integer, becomes: Text, start: Integer, end: Integer} =
            f.renaming_spans matching projections{f, chain}.clashes;
    */
    let twice = f.renaming_spans.and(&Projections::new(f, chain)?.clashes)?;
    report(found, &twice, |row| {
        format!(
            "the result would have two attributes named `{}`",
            row.text("becomes")
        )
    });

    /*
        const existing: Relation {
            expression: Integer, attribute: Text, start: Integer, end: Integer,
        } = f.computed_spans
            matching (f.chained where operator = "extend")
            matching chain.attributes;
    */
    let existing = f
        .computed_spans
        .and(
            &f.chained
                .and(&constant("operator", "extend"))?
                .project(&["expression"])?,
        )?
        .and(&named)?;
    report(found, &existing, |row| {
        format!(
            "the relation already has an attribute `{}`",
            row.text("attribute")
        )
    });

    Ok(())
}

/// The combinations of relations take relations, which must give each attribute they share the
/// same type. `join` needs its operands connected by shared attributes, `compose` its two to
/// share one, `times` its operands to share none, and `intersect` them to have the same
/// attributes.
fn combinations(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const c: Combinations = combinations{f, v.chain, v.expression_types};

        const not_relations: Relation {
            expression: Integer, operator: Text, operand: Integer, type: Text, start: Integer,
            end: Integer,
        } = c.operands
            not matching v.chain.relation_types
            join (f.expression_spans rename {expression as operand});

        const conflicting: Relation {
            expression: Integer, attribute: Text, type: Text, other: Text, start: Integer,
            end: Integer,
        } = c.conflicts join f.combination_spans;

        -- The rules about sharing apply where the operands agree on the types of what they share.
        const agreeing: Relation {
            expression: Integer, operator: Text, start: Integer, end: Integer,
        } = join{f.combinations, c.typed, f.combination_spans} not matching c.conflicts;

        const disconnected: Relation {
            expression: Integer, operator: Text, start: Integer, end: Integer,
        } = agreeing
            matching Relation{ {operator: "join"}, {operator: "compose"} }
            matching c.disconnected;

        const multiplied: Relation {
            expression: Integer, operator: Text, attribute: Text, start: Integer, end: Integer,
        } = agreeing where operator = "times" join c.shared;

        const uneven: Relation {
            expression: Integer, operator: Text, attribute: Text, start: Integer, end: Integer,
        } = agreeing matching alike_operators{} join c.uneven;
    */
    let c = Combinations::new(f, &v.chain, &v.expression_types)?;
    let not_relations = c
        .operands
        .and_not(&v.chain.relation_types)?
        .and_not(&c.tuples)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    let (not_relations, targets) = shorthands_apart(f, &f.combination_spans, &not_relations)?;
    report(found, &not_relations, |row| {
        format!(
            "`{}` takes relations, but this is `{}`",
            row.text("operator"),
            row.text("type")
        )
    });
    report_targets(found, &targets);
    let conflicting = c.conflicts.and(&f.combination_spans)?;
    report(found, &conflicting, |row| {
        format!(
            "`{}` is `{}` in one operand and `{}` in another",
            row.text("attribute"),
            row.text("type"),
            row.text("other")
        )
    });

    let agreeing = f
        .combinations
        .and(&c.typed)?
        .and(&f.combination_spans)?
        .and_not(&c.conflicts.project(&["expression"])?)?;
    let disconnected = agreeing
        .and(&constant("operator", "join").or(&constant("operator", "compose"))?)?
        .and(&c.disconnected)?;
    report(found, &disconnected, |row| match row.text("operator") {
        "join" => "`join` needs its operands connected by shared attributes; `times` is for \
                   relations that share none"
            .to_owned(),
        _ => "`compose` needs its operands to share an attribute".to_owned(),
    });
    let multiplied = agreeing
        .and(&constant("operator", "times"))?
        .and(&c.shared)?;
    report(found, &multiplied, |row| {
        format!(
            "`times` takes relations that share no attributes, but these share `{}`",
            row.text("attribute")
        )
    });
    let uneven = agreeing.and(&alike_operators()?)?.and(&c.uneven)?;
    report(found, &uneven, |row| {
        format!(
            "`{}` takes relations with the same attributes, but `{}` isn't in every one",
            row.text("operator"),
            row.text("attribute")
        )
    });

    Ok(())
}

/// `{operator}`: the combinations of relations whose tuples are those of any of their operands,
/// rather than of all, which finiteness takes alike (see [`Finiteness`]): `or`, `xor`, and the
/// unions, `union`, `d_union`, and `xunion`.
fn disjunctive_operators() -> Result<Relation, Error> {
    /*
        const disjunctive_operators: Relation {operator: Text} = Relation{
            {operator: "or"}, {operator: "xor"}, {operator: "union"}, {operator: "d_union"},
            {operator: "xunion"},
        };
    */
    constant("operator", "or")
        .or(&constant("operator", "xor"))?
        .or(&constant("operator", "union"))?
        .or(&constant("operator", "d_union"))?
        .or(&constant("operator", "xunion"))
}

/// `{operator}`: the combinations of relations that take operands with the same attributes:
/// `intersect`, and the unions, `union`, `d_union`, and `xunion`.
fn alike_operators() -> Result<Relation, Error> {
    /*
        const alike_operators: Relation {operator: Text} = Relation{
            {operator: "intersect"}, {operator: "union"}, {operator: "d_union"},
            {operator: "xunion"},
        };
    */
    constant("operator", "intersect")
        .or(&constant("operator", "union"))?
        .or(&constant("operator", "d_union"))?
        .or(&constant("operator", "xunion"))
}

/// The restrictions of one relation by another take relations, which must give each attribute
/// they share the same type. `matching` and `not matching` need their operands to share an
/// attribute, and `minus` and `i_minus` need them to have the same attributes.
fn restrictions(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const r: Restrictions = restrictions{f, v.chain, v.expression_types};

        const not_relations: Relation {
            expression: Integer, operator: Text, side: Text, operand: Integer, type: Text,
            start: Integer, end: Integer,
        } = r.operands
            not matching v.chain.relation_types
            join (f.expression_spans rename {expression as operand});

        const conflicting: Relation {
            expression: Integer, attribute: Text, type: Text, other: Text, start: Integer,
            end: Integer,
        } = r.conflicts join f.restriction_spans;

        -- The rules about sharing apply where the operands agree on the types of what they share.
        const agreeing: Relation {
            expression: Integer, operator: Text, start: Integer, end: Integer,
        } = join{
                f.restrictions project {expression, operator},
                r.typed,
                f.restriction_spans,
            }
            not matching r.conflicts;

        const unshared: Relation {
            expression: Integer, operator: Text, start: Integer, end: Integer,
        } = agreeing
            matching Relation{ {operator: "matching"}, {operator: "not matching"} }
            not matching r.shared;

        const uneven: Relation {
            expression: Integer, operator: Text, attribute: Text, start: Integer, end: Integer,
        } = agreeing
            matching Relation{ {operator: "minus"}, {operator: "i_minus"} }
            join r.uneven;
    */
    let r = Restrictions::new(f, &v.chain, &v.expression_types)?;
    let not_relations = r
        .operands
        .and_not(&v.chain.relation_types)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    let (not_relations, targets) = shorthands_apart(f, &f.restriction_spans, &not_relations)?;
    report(found, &not_relations, |row| {
        format!(
            "`{}` takes relations, but this is `{}`",
            row.text("operator"),
            row.text("type")
        )
    });
    report_targets(found, &targets);
    let conflicting = r.conflicts.and(&f.restriction_spans)?;
    report(found, &conflicting, |row| {
        format!(
            "`{}` is `{}` in the left operand and `{}` in the right",
            row.text("attribute"),
            row.text("type"),
            row.text("other")
        )
    });

    let agreeing = f
        .restrictions
        .project(&["expression", "operator"])?
        .and(&r.typed)?
        .and(&f.restriction_spans)?
        .and_not(&r.conflicts.project(&["expression"])?)?;
    let either = |a: &str, b: &str| constant("operator", a).or(&constant("operator", b));
    let unshared = agreeing
        .and(&either("matching", "not matching")?)?
        .and_not(&r.shared.project(&["expression"])?)?;
    report(found, &unshared, |row| {
        format!(
            "`{}` needs its operands to share an attribute",
            row.text("operator")
        )
    });
    let uneven = agreeing.and(&either("minus", "i_minus")?)?.and(&r.uneven)?;
    report(found, &uneven, |row| {
        format!(
            "`{}` takes relations with the same attributes, but `{}` isn't in both",
            row.text("operator"),
            row.text("attribute")
        )
    });

    Ok(())
}

/// Functions used as values, by their names. A function is the relation of its parameters and
/// its result, an attribute named after the function, with a tuple for each combination of
/// parameters it gives a result for, so its parameters are its key. A name that more than one
/// function has stands for none of them, and a function stands for no relation if it has a
/// parameter named like itself, which its result would clash with, or if a parameter or its
/// result can be of any relation type, or has type variables or `_` in it.
struct FunctionValues {
    /// `{expression, routine, name}`: each name that only one function has, with the function,
    /// where it stands for a relation.
    resolved: Relation,
    /// `{expression, name}`: each name that more than one function has.
    overloaded: Relation,
    /// `{expression, name}`: each name of a function with a parameter named like it.
    clashing: Relation,
    /// `{expression, name}`: each name of a function with a parameter or a result of any
    /// relation type, or with type variables or `_` in it.
    generic: Relation,
    /// `{expression, type}`: the relation type of each of the others.
    types: Relation,
}

impl FunctionValues {
    /// The functions that `functions` (`{expression, routine, name}`) names.
    fn new(f: &Facts, functions: &Relation) -> Result<FunctionValues, Error> {
        /*
            const overloaded: Relation {expression: Integer, name: Text} =
                functions
                join (functions project {expression, routine as other})
                where routine <> other
                project {expression, name};

            const single: Relation {expression: Integer, routine: Integer, name: Text} =
                functions not matching overloaded;

            const clashing: Relation {expression: Integer, name: Text} =
                single
                join (f.parameters project {routine, parameter as name})
                project {expression, name};

            const signatures: Relation {routine: Integer, type: Text} =
                union{f.parameters project {routine, type}, f.results};

            const generic: Relation {expression: Integer, name: Text} =
                single
                join signatures
                matching union{
                    open_types{f.parameters project {type}}.types,
                    holed_types{signatures project {type}},
                }
                project {expression, name};

            const resolved: Relation {expression: Integer, routine: Integer, name: Text} =
                single not matching clashing not matching generic;

            const attributes: Relation {expression: Integer, attribute: Text, type: Text} = union{
                resolved join f.parameters project {expression, parameter as attribute, type},
                resolved join f.results project {expression, name as attribute, type},
            };

            const types: Relation {expression: Integer, type: Text} =
                types_of_headings{attributes, expressions: resolved project {expression}};
        */
        let overloaded = more_than_one(functions, "routine", &["expression", "name"])?;
        let single = functions.and_not(&overloaded)?;
        let clashing = single
            .and(
                &f.parameters
                    .project(&["routine", "parameter"])?
                    .rename("parameter", "name")?,
            )?
            .project(&["expression", "name"])?;
        let signatures = f.parameters.project(&["routine", "type"])?.or(&f.results)?;
        let (_, open) = open_types(&f.parameters.project(&["type"])?)?;
        let generic = single
            .and(&signatures)?
            .and(&open.or(&holed_types(&signatures.project(&["type"])?)?)?)?
            .project(&["expression", "name"])?;
        let resolved = single.and_not(&clashing)?.and_not(&generic)?;
        let attributes = resolved
            .and(&f.parameters)?
            .project(&["expression", "parameter", "type"])?
            .rename("parameter", "attribute")?
            .or(&resolved
                .and(&f.results)?
                .project(&["expression", "name", "type"])?
                .rename("name", "attribute")?)?;
        let types = types_of_headings(&attributes, &resolved.project(&["expression"])?)?;
        Ok(FunctionValues {
            resolved,
            overloaded,
            clashing,
            generic,
            types,
        })
    }
}

/// A function's name used as a value names exactly one function, which stands for a relation.
fn function_values(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let functions = &v.function_values;
    report(
        found,
        &functions.overloaded.and(&f.expression_spans)?,
        |row| {
            format!(
                "there is more than one function named `{}`, so it can't stand for one",
                row.text("name")
            )
        },
    );
    report(
        found,
        &functions.clashing.and(&f.expression_spans)?,
        |row| {
            format!(
                "`{0}` can't be a relation, since its result and a parameter would both be `{0}`",
                row.text("name")
            )
        },
    );
    report(found, &functions.generic.and(&f.expression_spans)?, |row| {
        format!(
            "`{}` can't be a relation, since it works on relations of any type",
            row.text("name")
        )
    });
    Ok(())
}

/// Which relations have finitely many tuples, as far as the checker can tell.
///
/// A function used as a value has at most one tuple for each combination of its parameters'
/// values, since they are its key, and `not r` at most one for each combination of the values of
/// `r`'s attributes. So each has finitely many where the types of those have finitely many
/// values, and otherwise only where something gives it those that don't: the join around it,
/// whose other operands have them as attributes and finitely many tuples. `r or s` has a tuple
/// for each of `r`'s with every value of each attribute only `s` has, and the other way around,
/// so it has finitely many where each operand does, and something gives it those attributes
/// that not every operand has, where their types have infinitely many values. `r xor s` keeps
/// some of those tuples, and the unions some of the tuples of operands with the same
/// attributes, so they are taken as `or` is. `r implies s` is `not r or s`, which has a tuple
/// for each combination of the values of all its attributes, at most, so it needs them all, as
/// `not` does.
///
/// What the join around an expression gives it is its context. `and`, `join`, `times`, and
/// `intersect` are all the join of their operands, however they are grouped, so the operands of
/// those nested in one another are taken together, as one group, and each operand that has
/// finitely many tuples gives the group its attributes, as the group's context does. `compose`
/// drops the attributes its operands share, so its operands are a group of their own, which
/// nothing around it gives anything. The operands of an `or`, an `xor`, or a union have its
/// context, as far as they have its attributes, and the operands of a `not` or an `implies` are
/// given all their attributes, since each keeps the tuples given it by how its operands match
/// them. Anything else has finitely many tuples, and its own operands are given nothing.
struct Finiteness {
    /// `{expression, attribute}`: what each function used as a value, `not`, `implies`, `or`,
    /// `xor`, and union needs given, of the attributes whose types have infinitely many values:
    /// a function its parameters, a `not` its operand's attributes, an `implies` its own, and
    /// the others those that not every operand has.
    needs: Relation,
    /// `{expression, attribute}`: those that nothing gives. Statements with a part whose type
    /// isn't known are left out, since what is given there isn't known either.
    ungiven: Relation,
}

impl Finiteness {
    fn work_out(f: &Facts, v: &Variables) -> Result<Finiteness, Error> {
        // The attributes whose types have infinitely many values. A relation type or a tuple type
        // has finitely many values when its attributes' types all do.
        /*
            const heads: Relation {expression: Integer, attribute: Text, type: Text} =
                v.expression_types
                join v.chain.headings
                project {expression, attribute, attribute_type as type};

            const headings: Relation {type: Text, attribute: Text, attribute_type: Text} =
                v.chain.headings
                union headings_of_types_and_tuples{v.chain.headings project {attribute_type as type}};

            var finite_types: Relation {type: Text} := f.finite_types;
            loop [
                const more: Relation {type: Text} = union{
                    finite_types,
                    headings
                        project {type}
                        not matching (headings
                            not matching (finite_types rename {type as attribute_type})
                            project {type}),
                };
                if more = finite_types then [ break; ];
                finite_types := more;
            ] while true;

            const infinite: Relation {expression: Integer, attribute: Text} =
                heads not matching finite_types project {expression, attribute};
        */
        let heads = v
            .expression_types
            .and(&v.chain.headings)?
            .project(&["expression", "attribute", "attribute_type"])?
            .rename("attribute_type", "type")?;
        let headings = v.chain.headings.or(&headings_of_types_and_tuples(
            &v.chain
                .headings
                .project(&["attribute_type"])?
                .rename("attribute_type", "type")?,
        )?)?;
        let mut finite_types = f.finite_types.clone();
        loop {
            let unfinished = headings
                .and_not(&finite_types.rename("type", "attribute_type")?)?
                .project(&["type"])?;
            let more = finite_types.or(&headings.project(&["type"])?.and_not(&unfinished)?)?;
            if more == finite_types {
                break;
            }
            finite_types = more;
        }
        let infinite = heads
            .and_not(&finite_types)?
            .project(&["expression", "attribute"])?;

        // What each function, `not`, `implies`, and `or` needs given, and each `xor` and
        // union, which are taken as `or` is.
        /*
            const resolved: Relation {expression: Integer, routine: Integer, name: Text} =
                v.function_values.resolved;

            const disjunctions: Relation {expression: Integer} =
                f.combinations matching disjunctive_operators{} project {expression};

            const branches: Relation {expression: Integer, operand: Integer} =
                f.combination_operands matching disjunctions;

            const implications: Relation {expression: Integer} =
                f.combinations where operator = "implies" project {expression};

            const implied: Relation {expression: Integer, operand: Integer} =
                f.combination_operands matching implications;

            const needs: Relation {expression: Integer, attribute: Text} = union{
                resolved
                    join (f.parameters project {routine, parameter as attribute})
                    matching infinite
                    project {expression, attribute},
                f.negations
                    join (infinite rename {expression as operand})
                    project {expression, attribute},
                infinite matching implications,
                branches
                    join infinite
                    not matching (heads project {expression as operand, attribute})
                    project {expression, attribute},
            };
        */
        let resolved = &v.function_values.resolved;
        let disjunctions = f
            .combinations
            .and(&disjunctive_operators()?)?
            .project(&["expression"])?;
        let branches = f.combination_operands.and(&disjunctions)?;
        let implications = f
            .combinations
            .and(&constant("operator", "implies"))?
            .project(&["expression"])?;
        let implied = f.combination_operands.and(&implications)?;
        let headings = heads.project(&["expression", "attribute"])?;
        let needs = resolved
            .and(
                &f.parameters
                    .project(&["routine", "parameter"])?
                    .rename("parameter", "attribute")?,
            )?
            .and(&infinite)?
            .project(&["expression", "attribute"])?
            .or(&f
                .negations
                .and(&infinite.rename("expression", "operand")?)?
                .project(&["expression", "attribute"])?)?
            .or(&infinite.and(&implications)?)?
            .or(&branches
                .and(&infinite)?
                .and_not(&headings.rename("expression", "operand")?)?
                .project(&["expression", "attribute"])?)?;

        // The groups of operands taken together: the operands of each join or `compose` that
        // isn't itself an operand of a join, with the operands of the joins among them in place
        // of those joins, and theirs in turn.
        /*
            const grouping: Relation {expression: Integer} =
                f.combinations
                not matching disjunctive_operators{}
                project {expression}
                not matching implications;

            const transparent: Relation {operand: Integer} =
                grouping
                not matching (f.combinations where operator = "compose")
                rename {expression as operand};

            const nested: Relation {expression: Integer, operand: Integer} =
                f.combination_operands matching grouping matching transparent;

            const roots: Relation {root: Integer} =
                grouping
                rename {expression as root}
                not matching (nested project {operand as root});

            const within: Relation {root: Integer, inner: Integer} = union{
                roots extend {inner := root},
                roots join (nested tclose rename {expression as root, operand as inner}),
            };

            const leaves: Relation {root: Integer, leaf: Integer} =
                within
                join (f.combination_operands rename {expression as inner, operand as leaf})
                not matching (transparent rename {operand as leaf})
                project {root, leaf};
        */
        let grouping = f
            .combinations
            .and_not(&disjunctive_operators()?)?
            .project(&["expression"])?
            .and_not(&implications)?;
        let transparent = grouping
            .and_not(
                &f.combinations
                    .and(&constant("operator", "compose"))?
                    .project(&["expression"])?,
            )?
            .rename("expression", "operand")?;
        let nested = f.combination_operands.and(&grouping)?.and(&transparent)?;
        let roots = grouping
            .rename("expression", "root")?
            .and_not(&nested.project(&["operand"])?.rename("operand", "root")?)?;
        let within = roots
            .extend(&[Attribute::new("inner", Type::Integer)], |tuple| {
                vec![tuple[0].clone()]
            })?
            .or(&roots.and(
                &nested
                    .tclose()?
                    .rename_all(&[("expression", "root"), ("operand", "inner")])?,
            )?)?;
        let leaves = within
            .and(
                &f.combination_operands
                    .rename_all(&[("expression", "inner"), ("operand", "leaf")])?,
            )?
            .and_not(&transparent.rename("operand", "leaf")?)?
            .project(&["root", "leaf"])?;

        // What each expression is given, and which have finitely many tuples, grow together:
        // an operand that turns out to have finitely many gives its group its attributes,
        // which can give a function, a `not`, or an `or` what it needs.
        /*
            const references: Relation {expression: Integer} = resolved project {expression};

            const open: Relation {root: Integer} = roots matching (transparent rename {operand as root});

            const plain: Relation {expression: Integer} =
                f.expressions
                project {expression}
                not matching references
                not matching f.negations
                not matching f.combinations;

            var finite: Relation {expression: Integer} := plain;
            var context: Relation {expression: Integer, attribute: Text} := Relation {
                expression: Integer, attribute: Text,
            } {};
            loop [
                const given: Relation {root: Integer, attribute: Text} = union{
                    context rename {expression as root} matching open,
                    leaves
                        matching (finite rename {expression as leaf})
                        join (headings rename {expression as leaf})
                        project {root, attribute},
                };

                const more_context: Relation {expression: Integer, attribute: Text} = union{
                    leaves
                        join given
                        matching (headings rename {expression as leaf})
                        project {leaf as expression, attribute},
                    branches
                        join context
                        matching (headings rename {expression as operand})
                        project {operand as expression, attribute},
                    union{f.negations, implied}
                        join (headings rename {expression as operand})
                        project {operand as expression, attribute},
                };

                const unmet: Relation {expression: Integer} =
                    needs not matching context project {expression};

                const more_finite: Relation {expression: Integer} = union{
                    plain,
                    references not matching unmet,
                    f.negations
                        matching (finite rename {expression as operand})
                        project {expression}
                        not matching unmet,
                    implications
                        not matching (implied not matching (finite rename {expression as operand}))
                        not matching unmet,
                    disjunctions
                        not matching (branches
                            not matching (finite rename {expression as operand}))
                        not matching unmet,
                    roots
                        not matching (leaves not matching (finite rename {expression as leaf}))
                        rename {root as expression},
                };
                if more_finite = finite and more_context = context then [ break; ];
                finite := more_finite;
                context := more_context;
            ] while true;
        */
        let references = resolved.project(&["expression"])?;
        let open = roots.and(&transparent.rename("operand", "root")?)?;
        let plain = f
            .expressions
            .project(&["expression"])?
            .and_not(&references)?
            .and_not(&f.negations.project(&["expression"])?)?
            .and_not(&f.combinations.project(&["expression"])?)?;
        let leaf_headings = headings.rename("expression", "leaf")?;
        let operand_headings = headings.rename("expression", "operand")?;
        let mut finite = plain.clone();
        let mut context = Relation::new(
            vec![
                Attribute::new("expression", Type::Integer),
                Attribute::new("attribute", Type::Text),
            ],
            Vec::<Vec<Value>>::new(),
        )?;
        let context = loop {
            let given = context
                .rename("expression", "root")?
                .and(&open)?
                .or(&leaves
                    .and(&finite.rename("expression", "leaf")?)?
                    .and(&leaf_headings)?
                    .project(&["root", "attribute"])?)?;
            let more_context = leaves
                .and(&given)?
                .and(&leaf_headings)?
                .project(&["leaf", "attribute"])?
                .rename("leaf", "expression")?
                .or(&branches
                    .and(&context)?
                    .and(&operand_headings)?
                    .project(&["operand", "attribute"])?
                    .rename("operand", "expression")?)?
                .or(&f
                    .negations
                    .or(&implied)?
                    .and(&operand_headings)?
                    .project(&["operand", "attribute"])?
                    .rename("operand", "expression")?)?;
            let unmet = needs.and_not(&context)?.project(&["expression"])?;
            let finite_operands = finite.rename("expression", "operand")?;
            let more_finite = plain
                .or(&references.and_not(&unmet)?)?
                .or(&f
                    .negations
                    .and(&finite_operands)?
                    .project(&["expression"])?
                    .and_not(&unmet)?)?
                .or(&implications
                    .and_not(
                        &implied
                            .and_not(&finite_operands)?
                            .project(&["expression"])?,
                    )?
                    .and_not(&unmet)?)?
                .or(&disjunctions
                    .and_not(
                        &branches
                            .and_not(&finite_operands)?
                            .project(&["expression"])?,
                    )?
                    .and_not(&unmet)?)?
                .or(&roots
                    .and_not(
                        &leaves
                            .and_not(&finite.rename("expression", "leaf")?)?
                            .project(&["root"])?,
                    )?
                    .rename("root", "expression")?)?;
            if more_finite == finite && more_context == context {
                break context;
            }
            finite = more_finite;
            context = more_context;
        };

        // What nothing gives, where the types of every part are known.
        /*
            const parts: Relation {expression: Integer} = union{
                leaves project {leaf as expression},
                branches project {operand as expression},
                f.negations project {operand as expression},
                implied project {operand as expression},
            };

            const untyped: Relation {statement: Integer} =
                parts
                not matching v.expression_types
                join f.expressions
                project {statement};

            const ungiven: Relation {expression: Integer, attribute: Text} =
                needs
                not matching context
                join f.expressions
                not matching untyped
                project {expression, attribute};
        */
        let parts = leaves
            .project(&["leaf"])?
            .rename("leaf", "expression")?
            .or(&branches
                .project(&["operand"])?
                .rename("operand", "expression")?)?
            .or(&f
                .negations
                .or(&implied)?
                .project(&["operand"])?
                .rename("operand", "expression")?)?;
        let untyped = parts
            .and_not(&v.expression_types.project(&["expression"])?)?
            .and(&f.expressions)?
            .project(&["statement"])?;
        let ungiven = needs
            .and_not(&context)?
            .and(&f.expressions)?
            .and_not(&untyped)?
            .project(&["expression", "attribute"])?;

        Ok(Finiteness { needs, ungiven })
    }
}

/// Every function used as a value, `not`, `implies`, `or`, `xor`, and union has finitely many
/// tuples, as far as the checker can tell, as `finiteness` has it: something gives it all it needs. For now, nothing
/// else takes a relation that may have infinitely many.
fn infinite_relations(
    f: &Facts,
    v: &Variables,
    finiteness: &Finiteness,
    found: &mut Vec<Diagnostic>,
) -> Result<(), Error> {
    /*
        const functions: Relation {
            expression: Integer, attribute: Text, label: Text, start: Integer, end: Integer,
        } = finiteness.ungiven
            join (v.functions project {expression, name as label})
            join f.expression_spans;

        const negations: Relation {
            expression: Integer, attribute: Text, label: Text, start: Integer, end: Integer,
        } = finiteness.ungiven
            matching f.negations
            times Relation{ {label: "not"} }
            join f.expression_spans;

        const disjunctions: Relation {
            expression: Integer, attribute: Text, label: Text, start: Integer, end: Integer,
        } = finiteness.ungiven
            join (f.combinations matching disjunctive_operators{} rename {operator as label})
            join f.combination_spans;

        const implications: Relation {
            expression: Integer, attribute: Text, label: Text, start: Integer, end: Integer,
        } = finiteness.ungiven
            join (f.combinations where operator = "implies" rename {operator as label})
            join f.combination_spans;
    */
    let functions = finiteness
        .ungiven
        .and(
            &v.functions
                .project(&["expression", "name"])?
                .rename("name", "label")?,
        )?
        .and(&f.expression_spans)?;
    let negations = finiteness
        .ungiven
        .and(&f.negations.project(&["expression"])?)?
        .and(&constant("label", "not"))?
        .and(&f.expression_spans)?;
    let disjunctions = finiteness
        .ungiven
        .and(
            &f.combinations
                .and(&disjunctive_operators()?)?
                .rename("operator", "label")?,
        )?
        .and(&f.combination_spans)?;

    let implications = finiteness
        .ungiven
        .and(
            &f.combinations
                .and(&constant("operator", "implies"))?
                .rename("operator", "label")?,
        )?
        .and(&f.combination_spans)?;

    // One problem for each, naming all it lacks, and for an operator of several operands, that
    // not every operand has it.
    let mut lacking: BTreeMap<(i64, i64, String, bool), Vec<String>> = BTreeMap::new();
    for (violations, several) in [
        (&functions, false),
        (&negations, false),
        (&implications, false),
        (&disjunctions, true),
    ] {
        for tuple in violations.tuples() {
            let row = Row {
                relation: violations,
                tuple,
            };
            lacking
                .entry((
                    row.integer("start"),
                    row.integer("end"),
                    row.text("label").to_owned(),
                    several,
                ))
                .or_default()
                .push(format!("`{}`", row.text("attribute")));
        }
    }
    for ((start, end, label, several), mut attributes) in lacking {
        attributes.sort();
        let which = if several {
            ", which not every operand has,"
        } else {
            ","
        };
        found.push(Diagnostic {
            span: start as usize..end as usize,
            message: format!(
                "nothing gives `{label}` its {}{which} so it may have infinitely many tuples",
                listed(&attributes)
            ),
        });
    }
    Ok(())
}

/// `items`, at least one, written as a list in a sentence: `a`, `a and b`, or `a, b, and c`.
fn listed(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [first, second] => format!("{first} and {second}"),
        [rest @ .., last] => format!("{}, and {last}", rest.join(", ")),
    }
}

/// `{expression, type}`: the type of each tuple literal, and of each relation literal written
/// without a heading, with `types` as the types known so far. A tuple literal's is the tuple type
/// of its attributes, each with its value's type, once each has exactly one. A relation literal's
/// is the relation type of its tuples' tuple type, once they all have the one.
fn literal_types(f: &Facts, types: &Relation) -> Result<Relation, Error> {
    /*
        const members: Relation {expression: Integer, attribute: Text, value: Integer} =
            f.tuple_attributes rename {tuple as expression} matching f.tuple_literals;

        const typed: Relation {expression: Integer, attribute: Text, type: Text} =
            members join (types rename {expression as value}) project {expression, attribute, type};

        const untyped_tuples: Relation {expression: Integer} = union{
            members not matching typed project {expression},
            typed join (typed rename {type as other}) where type <> other project {expression},
        };

        const unheaded: Relation {expression: Integer} = f.relation_literals not matching f.headed;

        const elements: Relation {expression: Integer, type: Text} =
            f.tuples
            matching unheaded
            join (types rename {expression as tuple})
            project {expression, type};

        const untyped_relations: Relation {expression: Integer} = union{
            f.tuples
                matching unheaded
                not matching (types rename {expression as tuple})
                project {expression},
            elements join (elements rename {type as other}) where type <> other project {expression},
        };

        const literal_types: Relation {expression: Integer, type: Text} = union{
            tuple_types_of_headings{
                attributes: typed,
                expressions: f.tuple_literals not matching untyped_tuples,
            },
            relation_types_of_tuple_types{elements not matching untyped_relations},
        };
    */
    let members = f
        .tuple_attributes
        .rename("tuple", "expression")?
        .and(&f.tuple_literals)?;
    let typed = members
        .and(&types.rename("expression", "value")?)?
        .project(&["expression", "attribute", "type"])?;
    let disagreeing = |typed: &Relation| -> Result<Relation, Error> {
        typed
            .and(&typed.rename("type", "other")?)?
            .and_relconst(&Relconst::not_equal("type", "other"))?
            .project(&["expression"])
    };
    let untyped_tuples = members
        .and_not(&typed.project(&["expression", "attribute"])?)?
        .project(&["expression"])?
        .or(&disagreeing(&typed)?)?;

    let unheaded = f.relation_literals.and_not(&f.headed)?;
    let element_types = types.rename("expression", "tuple")?;
    let elements = f
        .tuples
        .and(&unheaded)?
        .and(&element_types)?
        .project(&["expression", "type"])?;
    let untyped_relations = f
        .tuples
        .and(&unheaded)?
        .and_not(&element_types.project(&["tuple"])?)?
        .project(&["expression"])?
        .or(&disagreeing(&elements)?)?;

    tuple_types_of_headings(&typed, &f.tuple_literals.and_not(&untyped_tuples)?)?.or(
        &relation_types_of_tuple_types(&elements.and_not(&untyped_relations)?)?,
    )
}

/// `{expression, type}`: each of `types` (`{expression, type}`) whose type is a tuple type, with
/// the relation type of the same heading instead.
fn relation_types_of_tuple_types(types: &Relation) -> Result<Relation, Error> {
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        if let Some(TypeExpression::Tuple { heading, .. }) = parse_type(row.text("type")) {
            let attributes = heading
                .iter()
                .map(|attribute| (attribute.name.text.clone(), attribute.ty.text()));
            rows.push(vec![
                row.integer("expression").into(),
                relation_type(attributes).into(),
            ]);
        }
    }
    Relation::new(
        vec![
            Attribute::new("expression", Type::Integer),
            Attribute::new("type", Type::Text),
        ],
        rows,
    )
}

/// The operands of the relational chain's operations, taken apart, as the types known so far have
/// them.
struct Chain {
    /// `{type, attribute, attribute_type}`: the [`headings_of_types`] of the types.
    headings: Relation,
    /// `{type, attribute, attribute_type}`: the [`headings_of_tuple_types`] of the types of the
    /// operands' attributes.
    tuple_headings: Relation,
    /// `{type}`: the types that are relation types.
    relation_types: Relation,
    /// `{expression, operator, type}`: the operations whose operands are relations, with the
    /// operands' types, and those of `project`, `remove`, `rename`, `extend`, `replace`, `wrap`,
    /// and `unwrap` whose operands are tuples, which take a tuple as the relation of it, and give
    /// a tuple.
    relations: Relation,
    /// `{expression}`: those operations whose operands are tuples.
    tuples: Relation,
    /// `{expression, attribute, type}`: the attributes of those operands.
    attributes: Relation,
}

impl Chain {
    /// The operands, with `types` (`{expression, type}`) the types known so far. A relation type
    /// is one written `Relation {...}`, or Boolean, the type of the relations with no attributes.
    fn new(f: &Facts, types: &Relation) -> Result<Chain, Error> {
        /*
            const headings: Relation {type: Text, attribute: Text, attribute_type: Text} =
                headings_of_types{types};

            const relation_types: Relation {type: Text} = union{
                relation_types{types project {type}},
                Relation{ {type: "Boolean"} },
            };

            const tuples: Relation {expression: Integer, operator: Text, type: Text} =
                f.chained
                join (types rename {expression as operand})
                matching tuple_types{types project {type}}
                matching Relation{
                    {operator: "project"}, {operator: "remove"}, {operator: "rename"},
                    {operator: "extend"}, {operator: "replace"}, {operator: "wrap"},
                    {operator: "unwrap"},
                }
                project {expression, operator, type};

            const relations: Relation {expression: Integer, operator: Text, type: Text} = union{
                f.chained
                    join (types rename {expression as operand})
                    matching relation_types
                    project {expression, operator, type},
                tuples,
            };

            const attributes: Relation {expression: Integer, attribute: Text, type: Text} =
                relations
                join union{headings, headings_of_tuple_types{tuples project {type}}}
                project {expression, attribute, attribute_type as type};

            const tuple_headings: Relation {type: Text, attribute: Text, attribute_type: Text} =
                headings_of_tuple_types{attributes project {type}};
        */
        let headings = headings_of_types(types)?;
        let relation_types =
            relation_types(&types.project(&["type"])?)?.or(&constant("type", "Boolean"))?;
        let tupled = Relation::new(
            vec![Attribute::new("operator", Type::Text)],
            [
                "project", "remove", "rename", "extend", "replace", "wrap", "unwrap",
            ]
            .map(|operator| vec![Value::from(operator)]),
        )?;
        let tuples = f
            .chained
            .and(&types.rename("expression", "operand")?)?
            .and(&tuple_types(&types.project(&["type"])?)?)?
            .and(&tupled)?
            .project(&["expression", "operator", "type"])?;
        let relations = f
            .chained
            .and(&types.rename("expression", "operand")?)?
            .and(&relation_types)?
            .project(&["expression", "operator", "type"])?
            .or(&tuples)?;
        let attributes = relations
            .and(&headings.or(&headings_of_tuple_types(&tuples.project(&["type"])?)?)?)?
            .project(&["expression", "attribute", "attribute_type"])?
            .rename("attribute_type", "type")?;
        let tuple_headings = headings_of_tuple_types(&attributes.project(&["type"])?)?;
        Ok(Chain {
            headings,
            tuple_headings,
            relation_types,
            relations,
            tuples: tuples.project(&["expression"])?,
            attributes,
        })
    }

    /// `{expression, type}`: the type of each of the operations of `expressions`
    /// (`{expression}`) with the attributes `attributes` (`{expression, attribute, type}`): a
    /// relation type, or, for an operation on a tuple, a tuple type.
    fn results(&self, attributes: &Relation, expressions: &Relation) -> Result<Relation, Error> {
        /*
            const results: Relation {expression: Integer, type: Text} = union{
                types_of_headings{attributes, expressions: expressions not matching self.tuples},
                tuple_types_of_headings{attributes, expressions: expressions matching self.tuples},
            };
        */
        types_of_headings(attributes, &expressions.and_not(&self.tuples)?)?.or(
            &tuple_types_of_headings(attributes, &expressions.and(&self.tuples)?)?,
        )
    }

    /// `{operator, type, attribute, attribute_type}`: the attributes that `ungroup` spreads out of
    /// an attribute of each relation type, and `unwrap` of one of each tuple type.
    fn spreading(&self) -> Result<Relation, Error> {
        /*
            const spreading: Relation {
                operator: Text, type: Text, attribute: Text, attribute_type: Text,
            } = union{
                self.headings times Relation{ {operator: "ungroup"} },
                self.tuple_headings times Relation{ {operator: "unwrap"} },
            };
        */
        self.headings
            .and(&constant("operator", "ungroup"))?
            .or(&self.tuple_headings.and(&constant("operator", "unwrap"))?)
    }
}

/// `{expression, type}`: the type of each `group` and `wrap` whose operand is a relation that has
/// every attribute it gathers, and doesn't keep one named like the attribute it gathers them
/// into. The result keeps the operand's other attributes, and has that one, whose type is the
/// relation type of the attributes gathered for `group`, and their tuple type for `wrap`.
fn grouping_types(f: &Facts, chain: &Chain) -> Result<Relation, Error> {
    /*
        const attributes: Relation {expression: Integer, attribute: Text, type: Text} =
            chain.attributes matching f.groupings;

        const gathered: Relation {expression: Integer, attribute: Text, type: Text} =
            attributes matching f.listed;

        const kept: Relation {expression: Integer, attribute: Text, type: Text} =
            attributes not matching f.listed;

        const fit: Relation {expression: Integer} =
            f.groupings
            matching chain.relations
            not matching (f.listed not matching attributes)
            not matching (kept join f.groupings where attribute = name)
            project {expression};

        const gathered_types: Relation {expression: Integer, type: Text} = union{
            types_of_headings{
                attributes: gathered,
                expressions: fit matching (f.chained where operator = "group"),
            },
            tuple_types_of_headings{
                attributes: gathered,
                expressions: fit matching (f.chained where operator = "wrap"),
            },
        };

        const grouping_types: Relation {expression: Integer, type: Text} = types_of_headings{
            attributes: union{
                kept,
                f.groupings join gathered_types project {expression, name as attribute, type},
            },
            expressions: fit,
        };
    */
    let listed = f.listed.project(&["expression", "attribute"])?;
    let attributes = chain
        .attributes
        .and(&f.groupings.project(&["expression"])?)?;
    let gathered = attributes.and(&listed)?;
    let kept = attributes.and_not(&listed)?;
    let fit = f
        .groupings
        .and(&chain.relations.project(&["expression"])?)?
        .and_not(
            &listed
                .and_not(&attributes.project(&["expression", "attribute"])?)?
                .project(&["expression"])?,
        )?
        .and_not(
            &kept
                .and(&f.groupings)?
                .and_relconst(&Relconst::equal("attribute", "name"))?
                .project(&["expression"])?,
        )?
        .project(&["expression"])?;
    let operator = |operator: &str| -> Result<Relation, Error> {
        fit.and(
            &f.chained
                .and(&constant("operator", operator))?
                .project(&["expression"])?,
        )
    };
    let gathered_types = types_of_headings(&gathered, &operator("group")?)?
        .or(&tuple_types_of_headings(&gathered, &operator("wrap")?)?)?;
    let gathered_types = f
        .groupings
        .and(&gathered_types)?
        .project(&["expression", "name", "type"])?
        .rename("name", "attribute")?;
    chain.results(&kept.or(&gathered_types)?, &fit)
}

/// `{expression, type}`: the type of each `ungroup` and `unwrap` whose operand is a relation,
/// whose attribute it spreads out is a relation or a tuple, as it says, with attributes, none of
/// which the operand's other attributes are named like. The result has those other attributes,
/// and the attributes of the relations or tuples spread out.
fn ungrouping_types(f: &Facts, chain: &Chain) -> Result<Relation, Error> {
    /*
        const spreadings: Relation {expression: Integer, operator: Text} =
            f.chained
            where operator = "ungroup" or operator = "unwrap"
            project {expression, operator};

        const attributes: Relation {expression: Integer, attribute: Text, type: Text} =
            chain.attributes matching spreadings;

        const spread: Relation {expression: Integer, attribute: Text, type: Text} =
            attributes
            matching f.listed
            project {expression, type}
            join spreadings
            join chain.spreading{}
            project {expression, attribute, attribute_type as type};

        const kept: Relation {expression: Integer, attribute: Text, type: Text} =
            attributes not matching f.listed;

        const fit: Relation {expression: Integer} =
            spread project {expression}
            not matching (spread project {expression, attribute} matching kept);

        const ungrouping_types: Relation {expression: Integer, type: Text} =
            types_of_headings{attributes: union{kept, spread}, expressions: fit};
    */
    let listed = f.listed.project(&["expression", "attribute"])?;
    let spreadings = f
        .chained
        .and(&constant("operator", "ungroup").or(&constant("operator", "unwrap"))?)?
        .project(&["expression", "operator"])?;
    let attributes = chain
        .attributes
        .and(&spreadings.project(&["expression"])?)?;
    let spread = attributes
        .and(&listed)?
        .project(&["expression", "type"])?
        .and(&spreadings)?
        .and(&chain.spreading()?)?
        .project(&["expression", "attribute", "attribute_type"])?
        .rename("attribute_type", "type")?;
    let kept = attributes.and_not(&listed)?;
    let fit = spread.project(&["expression"])?.and_not(
        &spread
            .project(&["expression", "attribute"])?
            .and(&kept.project(&["expression", "attribute"])?)?
            .project(&["expression"])?,
    )?;
    chain.results(&kept.or(&spread)?, &fit)
}

/// The attributes that `project`, `remove`, and `rename` keep, with the names they have in the
/// result: `project` and `rename` keep the attributes they name, with the names they give them,
/// and `remove` and `rename` keep the others.
struct Projections {
    /// `{expression, operator}`: the projections and renamings.
    projections: Relation,
    /// `{expression, attribute, type}`: the attributes each keeps that it names, by the names
    /// they have in the result.
    named: Relation,
    /// `{expression, attribute, type}`: the attributes each keeps that it doesn't name.
    others: Relation,
    /// `{expression, becomes}`: the names that two attributes would have in a result, because
    /// two attributes are given the same one, or one is given the name of another that is kept.
    clashes: Relation,
}

impl Projections {
    fn new(f: &Facts, chain: &Chain) -> Result<Projections, Error> {
        /*
            const projections: Relation {expression: Integer, operator: Text} =
                f.chained
                matching Relation{
                    {operator: "project"}, {operator: "remove"}, {operator: "rename"},
                }
                project {expression, operator};

            const attributes: Relation {
                expression: Integer, attribute: Text, type: Text, operator: Text,
            } = chain.attributes join projections;

            const named: Relation {expression: Integer, attribute: Text, type: Text} =
                attributes
                where operator <> "remove"
                join f.listed
                project {expression, becomes as attribute, type};

            const others: Relation {expression: Integer, attribute: Text, type: Text} =
                attributes
                where operator <> "project"
                not matching f.listed
                project {expression, attribute, type};

            const clashes: Relation {expression: Integer, becomes: Text} = union{
                f.listed
                    matching projections
                    join (f.listed rename {attribute as other})
                    where attribute <> other
                    project {expression, becomes},
                f.listed
                    matching projections
                    matching (others project {expression, attribute as becomes})
                    project {expression, becomes},
            };
        */
        let projections = f
            .chained
            .and(
                &constant("operator", "project")
                    .or(&constant("operator", "remove"))?
                    .or(&constant("operator", "rename"))?,
            )?
            .project(&["expression", "operator"])?;
        let attributes = chain.attributes.and(&projections)?;
        let named = attributes
            .and_not(&constant("operator", "remove"))?
            .and(&f.listed)?
            .project(&["expression", "becomes", "type"])?
            .rename("becomes", "attribute")?;
        let others = attributes
            .and_not(&constant("operator", "project"))?
            .and_not(&f.listed.project(&["expression", "attribute"])?)?
            .project(&["expression", "attribute", "type"])?;
        let listed = f.listed.and(&projections.project(&["expression"])?)?;
        let clashes = listed
            .and(&listed.rename("attribute", "other")?)?
            .and_relconst(&Relconst::not_equal("attribute", "other"))?
            .project(&["expression", "becomes"])?
            .or(&listed
                .and(
                    &others
                        .project(&["expression", "attribute"])?
                        .rename("attribute", "becomes")?,
                )?
                .project(&["expression", "becomes"])?)?;
        Ok(Projections {
            projections,
            named,
            others,
            clashes,
        })
    }
}

/// `{expression, type}`: the type of each `where` whose operand is a relation, which is its
/// operand's type.
fn where_types(chain: &Chain) -> Result<Relation, Error> {
    /*
        const where_types: Relation {expression: Integer, type: Text} =
            chain.relations where operator = "where" project {expression, type};
    */
    chain
        .relations
        .and(&constant("operator", "where"))?
        .project(&["expression", "type"])
}

/// `{expression}`: each `tclose` whose operand is a relation with two attributes, of the same
/// type, as ◄TCLOSE► needs.
fn closable(chain: &Chain) -> Result<Relation, Error> {
    /*
        const closures: Relation {expression: Integer} =
            chain.relations where operator = "tclose" project {expression};

        const attributes: Relation {expression: Integer, attribute: Text, type: Text} =
            chain.attributes matching closures;

        const alike: Relation {expression: Integer} =
            attributes
            join (attributes rename {attribute as other})
            where attribute < other
            project {expression};

        const more: Relation {expression: Integer} =
            attributes
            join (attributes project {expression, attribute as second})
            join (attributes project {expression, attribute as third})
            where attribute < second and second < third
            project {expression};

        const closable: Relation {expression: Integer} = alike not matching more;
    */
    let closures = chain
        .relations
        .and(&constant("operator", "tclose"))?
        .project(&["expression"])?;
    let attributes = chain.attributes.and(&closures)?;
    let alike = attributes
        .and(&attributes.rename("attribute", "other")?)?
        .and_relconst(&Relconst::less("attribute", "other"))?
        .project(&["expression"])?;
    let names = attributes.project(&["expression", "attribute"])?;
    let more = names
        .and(&names.rename("attribute", "second")?)?
        .and(&names.rename("attribute", "third")?)?
        .and_relconst(&Relconst::less("attribute", "second"))?
        .and_relconst(&Relconst::less("second", "third"))?
        .project(&["expression"])?;
    alike.and_not(&more)
}

/// `{expression, type}`: the type of each `tclose` whose operand is a relation with two
/// attributes of the same type, which is its operand's type.
fn closure_types(chain: &Chain) -> Result<Relation, Error> {
    /*
        const closure_types: Relation {expression: Integer, type: Text} =
            chain.relations matching closable{chain} project {expression, type};
    */
    chain
        .relations
        .and(&closable(chain)?)?
        .project(&["expression", "type"])
}

/// `{expression, type}`: the type of each `project`, `remove`, or `rename` whose operand is a
/// relation that has every attribute it names, and whose result has no two attributes of one
/// name. The result has the attributes it keeps (see [`Projections`]).
fn projection_types(f: &Facts, chain: &Chain) -> Result<Relation, Error> {
    /*
        const p: Projections = projections{f, chain};

        const fit: Relation {expression: Integer} =
            p.projections
            matching chain.relations
            not matching (f.listed not matching chain.attributes)
            not matching p.clashes
            project {expression};

        const projection_types: Relation {expression: Integer, type: Text} =
            types_of_headings{attributes: union{p.named, p.others}, expressions: fit};
    */
    let p = Projections::new(f, chain)?;
    let fit = p
        .projections
        .and(&chain.relations.project(&["expression", "operator"])?)?
        .and_not(
            &f.listed
                .project(&["expression", "attribute"])?
                .and_not(&chain.attributes.project(&["expression", "attribute"])?)?
                .project(&["expression"])?,
        )?
        .and_not(&p.clashes.project(&["expression"])?)?
        .project(&["expression"])?;
    chain.results(&p.named.or(&p.others)?, &fit)
}

/// `{expression, type}`: the type of each `extend` or `replace` whose operand is a relation,
/// whose values all have types, as `types` (`{expression, type}`) has them, and whose attributes
/// are new ones for `extend`, and the operand's for `replace`. The result has the operand's
/// attributes but those `replace` gives values, and the attributes given values, with their
/// values' types.
fn extension_types(f: &Facts, chain: &Chain, types: &Relation) -> Result<Relation, Error> {
    /*
        const computations: Relation {expression: Integer, operator: Text} =
            f.chained
            matching Relation{ {operator: "extend"}, {operator: "replace"} }
            project {expression, operator};

        const values: Relation {expression: Integer, attribute: Text, type: Text} =
            f.computed
            join (types rename {expression as value})
            project {expression, attribute, type};

        const fit: Relation {expression: Integer} =
            computations
            matching chain.relations
            not matching (f.computed not matching (types rename {expression as value}))
            not matching (
                computations
                where operator = "extend"
                matching (f.computed matching chain.attributes)
            )
            not matching (f.listed not matching chain.attributes)
            project {expression};

        const extension_types: Relation {expression: Integer, type: Text} = types_of_headings{
            attributes: union{
                chain.attributes matching computations not matching f.computed,
                values,
            },
            expressions: fit,
        };
    */
    let computations = f
        .chained
        .and(&constant("operator", "extend").or(&constant("operator", "replace"))?)?
        .project(&["expression", "operator"])?;
    let value_types = types.rename("expression", "value")?;
    let values = f
        .computed
        .and(&value_types)?
        .project(&["expression", "attribute", "type"])?;
    let named = chain.attributes.project(&["expression", "attribute"])?;
    let computed = f.computed.project(&["expression", "attribute"])?;
    let fit = computations
        .and(&chain.relations.project(&["expression", "operator"])?)?
        .and_not(
            &f.computed
                .and_not(&value_types.project(&["value"])?)?
                .project(&["expression"])?,
        )?
        .and_not(
            &computations
                .and(&constant("operator", "extend"))?
                .and(&computed.and(&named)?.project(&["expression"])?)?,
        )?
        .and_not(
            &f.listed
                .project(&["expression", "attribute"])?
                .and_not(&named)?
                .project(&["expression"])?,
        )?
        .project(&["expression"])?;
    let kept = chain
        .attributes
        .and(&computations.project(&["expression"])?)?
        .and_not(&computed)?;
    chain.results(&kept.or(&values)?, &fit)
}

/// The operands of the combinations of relations, `join`, `times`, `intersect`, and `compose`,
/// taken apart, as the types known so far have them.
struct Combinations {
    /// `{expression, operator, operand, type}`: each combination's operands whose types are
    /// known, with their types.
    operands: Relation,
    /// `{expression}`: the combinations whose operands are all relations whose types are known,
    /// and the `join`s, `times`es, and `compose`s whose operands are all tuples whose types are.
    typed: Relation,
    /// `{expression}`: those whose operands are tuples, which give a tuple.
    tuples: Relation,
    /// `{expression, attribute, type}`: the attributes of those combinations' operands, with
    /// their types.
    attributes: Relation,
    /// `{expression, attribute, type, other}`: the attributes that two operands of a combination
    /// give different types, which are `type` and `other`.
    conflicts: Relation,
    /// `{expression, attribute}`: the attributes that more than one operand of a combination
    /// has.
    shared: Relation,
    /// `{expression}`: the combinations with operands that aren't connected by shared
    /// attributes, either directly or through other operands.
    disconnected: Relation,
    /// `{expression, attribute}`: the attributes that some of a combination's operands have
    /// and others don't.
    uneven: Relation,
}

impl Combinations {
    /// The combinations' operands, with `types` (`{expression, type}`) the types known so far,
    /// and `chain` those types taken apart.
    fn new(f: &Facts, chain: &Chain, types: &Relation) -> Result<Combinations, Error> {
        /*
            const operands: Relation {
                expression: Integer, operator: Text, operand: Integer, type: Text,
            } = join{f.combinations, f.combination_operands, types rename {expression as operand}};

            const tuples: Relation {expression: Integer} =
                f.combinations
                matching Relation{ {operator: "join"}, {operator: "times"}, {operator: "compose"} }
                not matching (
                    f.combination_operands
                    not matching (operands matching tuple_types{operands project {type}})
                )
                project {expression};

            const typed: Relation {expression: Integer} = union{
                f.combinations
                    not matching (
                        f.combination_operands
                        not matching (operands matching chain.relation_types)
                    )
                    project {expression},
                tuples,
            };

            const operand_attributes: Relation {
                expression: Integer, operand: Integer, attribute: Text, type: Text,
            } = operands
                matching typed
                join union{
                    chain.headings,
                    headings_of_tuple_types{operands matching tuples project {type}},
                }
                project {expression, operand, attribute, attribute_type as type};

            const attributes: Relation {expression: Integer, attribute: Text, type: Text} =
                operand_attributes project {expression, attribute, type};

            const conflicts: Relation {
                expression: Integer, attribute: Text, type: Text, other: Text,
            } = attributes
                join (attributes rename {type as other})
                where type < other;

            const sharing: Relation {
                expression: Integer, operand: Integer, other: Integer, attribute: Text,
            } = operand_attributes
                project {expression, operand, attribute}
                join (operand_attributes project {expression, operand as other, attribute})
                where operand <> other;

            const shared: Relation {expression: Integer, attribute: Text} =
                sharing project {expression, attribute};

            -- Operands are numbered across the whole program, so the closure of every
            -- combination's operands at once connects only each one's own.
            const disconnected: Relation {expression: Integer} =
                f.combination_operands
                join (f.combination_operands rename {operand as other})
                where operand <> other
                not matching (sharing project {operand, other} tclose)
                project {expression};

            const uneven: Relation {expression: Integer, attribute: Text} =
                f.combination_operands
                join (attributes project {expression, attribute})
                not matching operand_attributes
                project {expression, attribute};
        */
        let operands = f
            .combinations
            .and(&f.combination_operands)?
            .and(&types.rename("expression", "operand")?)?;
        let combined = Relation::new(
            vec![Attribute::new("operator", Type::Text)],
            ["join", "times", "compose"].map(|operator| vec![Value::from(operator)]),
        )?;
        let tuple_operands = operands.and(&tuple_types(&operands.project(&["type"])?)?)?;
        let tuples = f
            .combinations
            .and(&combined)?
            .project(&["expression"])?
            .and_not(
                &f.combination_operands
                    .and_not(&tuple_operands.project(&["operand"])?)?
                    .project(&["expression"])?,
            )?;
        let typed = f
            .combinations
            .project(&["expression"])?
            .and_not(
                &f.combination_operands
                    .and_not(&operands.and(&chain.relation_types)?.project(&["operand"])?)?
                    .project(&["expression"])?,
            )?
            .or(&tuples)?;
        let headings = chain.headings.or(&headings_of_tuple_types(
            &tuple_operands.and(&tuples)?.project(&["type"])?,
        )?)?;
        let operand_attributes = operands
            .and(&typed)?
            .project(&["expression", "operand", "type"])?
            .and(&headings)?
            .project(&["expression", "operand", "attribute", "attribute_type"])?
            .rename("attribute_type", "type")?;
        let attributes = operand_attributes.project(&["expression", "attribute", "type"])?;
        let conflicts = attributes
            .and(&attributes.rename("type", "other")?)?
            .and_relconst(&Relconst::less("type", "other"))?;
        let owned = operand_attributes.project(&["expression", "operand", "attribute"])?;
        let sharing = owned
            .and(&owned.rename("operand", "other")?)?
            .and_relconst(&Relconst::not_equal("operand", "other"))?;
        let shared = sharing.project(&["expression", "attribute"])?;
        let operand_pairs = f
            .combination_operands
            .and(&f.combination_operands.rename("operand", "other")?)?
            .and_relconst(&Relconst::not_equal("operand", "other"))?;
        let disconnected = operand_pairs
            .and_not(&sharing.project(&["operand", "other"])?.tclose()?)?
            .project(&["expression"])?;
        let uneven = f
            .combination_operands
            .and(&attributes.project(&["expression", "attribute"])?)?
            .and_not(&owned)?
            .project(&["expression", "attribute"])?;
        Ok(Combinations {
            operands,
            typed,
            tuples,
            attributes,
            conflicts,
            shared,
            disconnected,
            uneven,
        })
    }

    /// `{expression}`: the combinations whose operands' headings break their operators' rules.
    /// `join` needs its operands connected by shared attributes, `compose` its two to share
    /// one, `times` its operands to share none, and `intersect` them to have the same
    /// attributes; and every operand must give a shared attribute the same type.
    fn broken(&self, f: &Facts) -> Result<Relation, Error> {
        /*
            const broken: Relation {expression: Integer} = union{
                self.conflicts project {expression},
                f.combinations
                    matching Relation{ {operator: "join"}, {operator: "compose"} }
                    matching self.disconnected
                    project {expression},
                f.combinations
                    where operator = "times"
                    matching self.shared
                    project {expression},
                f.combinations
                    matching alike_operators{}
                    matching self.uneven
                    project {expression},
            };
        */
        let operator = |name: &str| -> Result<Relation, Error> {
            f.combinations
                .and(&constant("operator", name))?
                .project(&["expression"])
        };
        let shared = self.shared.project(&["expression"])?;
        let uneven = self.uneven.project(&["expression"])?;
        self.conflicts
            .project(&["expression"])?
            .or(&operator("join")?
                .or(&operator("compose")?)?
                .and(&self.disconnected)?)?
            .or(&operator("times")?.and(&shared)?)?
            .or(&f
                .combinations
                .and(&alike_operators()?)?
                .project(&["expression"])?
                .and(&uneven)?)
    }
}

/// `{expression, type}`: the type of each combination of relations whose operands' types are
/// known, and whose operands' headings keep its operator's rules (see [`Combinations::broken`]).
/// The result has every operand's attributes, but for `compose`, which drops the attributes its
/// operands share.
fn combination_types(f: &Facts, chain: &Chain, types: &Relation) -> Result<Relation, Error> {
    /*
        const c: Combinations = combinations{f, chain, types};

        const fit: Relation {expression: Integer} = c.typed minus broken{c, f};

        const attributes: Relation {expression: Integer, attribute: Text, type: Text} = union{
            c.attributes not matching (f.combinations where operator = "compose"),
            c.attributes
                matching (f.combinations where operator = "compose")
                not matching c.shared,
        };

        const combination_types: Relation {expression: Integer, type: Text} = union{
            types_of_headings{attributes, expressions: fit not matching c.tuples},
            tuple_types_of_headings{attributes, expressions: fit matching c.tuples},
        };
    */
    let c = Combinations::new(f, chain, types)?;
    let fit = c.typed.and_not(&c.broken(f)?)?;
    let composed = f
        .combinations
        .and(&constant("operator", "compose"))?
        .project(&["expression"])?;
    let attributes = c
        .attributes
        .and_not(&composed)?
        .or(&c.attributes.and(&composed)?.and_not(&c.shared)?)?;
    types_of_headings(&attributes, &fit.and_not(&c.tuples)?)?
        .or(&tuple_types_of_headings(&attributes, &fit.and(&c.tuples)?)?)
}

/// The operands of the restrictions of one relation by another, `matching`, `not matching`,
/// `minus`, and `i_minus`, taken apart, as the types known so far have them.
struct Restrictions {
    /// `{expression, operator, side, operand, type}`: each restriction's operands whose types
    /// are known, with their types, on the side `"left"` or `"right"`.
    operands: Relation,
    /// `{expression}`: the restrictions whose operands are both relations whose types are known.
    typed: Relation,
    /// `{expression, attribute, type, other}`: the attributes the operands share but give
    /// different types, `type` on the left and `other` on the right.
    conflicts: Relation,
    /// `{expression, attribute}`: the attributes the operands share.
    shared: Relation,
    /// `{expression, attribute}`: the attributes one operand has and the other doesn't.
    uneven: Relation,
}

impl Restrictions {
    /// The restrictions' operands, with `types` (`{expression, type}`) the types known so far,
    /// and `chain` those types taken apart.
    fn new(f: &Facts, chain: &Chain, types: &Relation) -> Result<Restrictions, Error> {
        /*
            const sides: Relation {
                expression: Integer, operator: Text, side: Text, operand: Integer,
            } = union{
                f.restrictions
                    project {expression, operator, left as operand}
                    times Relation{ {side: "left"} },
                f.restrictions
                    project {expression, operator, right as operand}
                    times Relation{ {side: "right"} },
            };

            const operands: Relation {
                expression: Integer, operator: Text, side: Text, operand: Integer, type: Text,
            } = sides join (types rename {expression as operand});

            const typed: Relation {expression: Integer} =
                f.restrictions
                not matching (sides not matching (operands matching chain.relation_types))
                project {expression};

            const attributes: Relation {
                expression: Integer, side: Text, attribute: Text, type: Text,
            } = operands
                matching typed
                join chain.headings
                project {expression, side, attribute, attribute_type as type};

            const left: Relation {expression: Integer, attribute: Text, type: Text} =
                attributes where side = "left" project {expression, attribute, type};

            const right: Relation {expression: Integer, attribute: Text, type: Text} =
                attributes where side = "right" project {expression, attribute, type};

            const conflicts: Relation {
                expression: Integer, attribute: Text, type: Text, other: Text,
            } = left
                join (right rename {type as other})
                where type <> other;

            const shared: Relation {expression: Integer, attribute: Text} =
                left project {expression, attribute} matching right;

            const uneven: Relation {expression: Integer, attribute: Text} =
                attributes project {expression, attribute} not matching shared;
        */
        let side = |operand: &str, name: &str| -> Result<Relation, Error> {
            f.restrictions
                .project(&["expression", "operator", operand])?
                .rename(operand, "operand")?
                .and(&constant("side", name))
        };
        let sides = side("left", "left")?.or(&side("right", "right")?)?;
        let operands = sides.and(&types.rename("expression", "operand")?)?;
        let typed = f.restrictions.project(&["expression"])?.and_not(
            &sides
                .and_not(&operands.and(&chain.relation_types)?.project(&["operand"])?)?
                .project(&["expression"])?,
        )?;
        let attributes = operands
            .and(&typed)?
            .project(&["expression", "side", "type"])?
            .and(&chain.headings)?
            .project(&["expression", "side", "attribute", "attribute_type"])?
            .rename("attribute_type", "type")?;
        let on = |name: &str| -> Result<Relation, Error> {
            attributes
                .and(&constant("side", name))?
                .project(&["expression", "attribute", "type"])
        };
        let (left, right) = (on("left")?, on("right")?);
        let conflicts = left
            .and(&right.rename("type", "other")?)?
            .and_relconst(&Relconst::not_equal("type", "other"))?;
        let shared = left
            .project(&["expression", "attribute"])?
            .and(&right.project(&["expression", "attribute"])?)?;
        let uneven = attributes
            .project(&["expression", "attribute"])?
            .and_not(&shared)?;
        Ok(Restrictions {
            operands,
            typed,
            conflicts,
            shared,
            uneven,
        })
    }

    /// `{expression}`: the restrictions whose operands' headings break their operators' rules.
    /// `matching` and `not matching` need their operands to share an attribute, and `minus` and
    /// `i_minus` need them to have the same attributes; and the operands must give each
    /// attribute they share the same type.
    fn broken(&self, f: &Facts) -> Result<Relation, Error> {
        /*
            const broken: Relation {expression: Integer} = union{
                self.conflicts project {expression},
                f.restrictions
                    matching Relation{ {operator: "matching"}, {operator: "not matching"} }
                    not matching self.shared
                    project {expression},
                f.restrictions
                    matching Relation{ {operator: "minus"}, {operator: "i_minus"} }
                    matching self.uneven
                    project {expression},
            };
        */
        let either = |a: &str, b: &str| -> Result<Relation, Error> {
            f.restrictions
                .and(&constant("operator", a).or(&constant("operator", b))?)?
                .project(&["expression"])
        };
        self.conflicts
            .project(&["expression"])?
            .or(&either("matching", "not matching")?
                .and_not(&self.shared.project(&["expression"])?)?)?
            .or(&either("minus", "i_minus")?.and(&self.uneven.project(&["expression"])?)?)
    }
}

/// The `image` operations, taken apart, as the types known so far have them.
struct Images {
    /// `{expression, attribute, type}`: the attributes of each image's operand, where it is a
    /// relation whose type is known.
    attributes: Relation,
    /// `{expression}`: the images whose operand is such a relation, and in whose scope a tuple is,
    /// all of whose types are known.
    typed: Relation,
    /// `{expression, attribute}`: the attributes that each of those shares with the tuples in
    /// its scope.
    shared: Relation,
    /// `{expression, attribute, type, other}`: those that it gives a different type, `type` in
    /// its operand and `other` in a tuple in scope.
    conflicts: Relation,
    /// `{expression, attribute}`: those that more than one tuple in scope has.
    doubled: Relation,
}

impl Images {
    /// The images, with `types` (`{expression, type}`) the types known so far, and `chain` those
    /// types taken apart.
    fn new(f: &Facts, chain: &Chain, types: &Relation) -> Result<Images, Error> {
        /*
            const operand_types: Relation {expression: Integer, type: Text} =
                f.images
                join (types rename {expression as operand})
                matching chain.relation_types
                project {expression, type};

            const attributes: Relation {expression: Integer, attribute: Text, type: Text} =
                operand_types join chain.headings project {expression, attribute, attribute_type as type};

            const scoped: Relation {expression: Integer, operation: Integer} =
                f.in_row matching f.images;

            const unknown: Relation {expression: Integer} =
                scoped
                not matching (chain.relations project {expression as operation})
                project {expression};

            const typed: Relation {expression: Integer} =
                operand_types project {expression} matching scoped not matching unknown;

            const meeting: Relation {
                expression: Integer, operation: Integer, attribute: Text, type: Text, other: Text,
            } = attributes
                matching typed
                join scoped
                join (chain.attributes rename {expression as operation, type as other});

            const shared: Relation {expression: Integer, attribute: Text} =
                meeting project {expression, attribute};

            const conflicts: Relation {
                expression: Integer, attribute: Text, type: Text, other: Text,
            } = meeting where type <> other project {expression, attribute, type, other};

            const doubled: Relation {expression: Integer, attribute: Text} =
                meeting
                join (meeting project {expression, attribute, operation as second})
                where operation < second
                project {expression, attribute};
        */
        let operand_types = f
            .images
            .and(&types.rename("expression", "operand")?)?
            .and(&chain.relation_types)?
            .project(&["expression", "type"])?;
        let attributes = operand_types
            .and(&chain.headings)?
            .project(&["expression", "attribute", "attribute_type"])?
            .rename("attribute_type", "type")?;
        let scoped = f.in_row.and(&f.images.project(&["expression"])?)?;
        let unknown = scoped
            .and_not(
                &chain
                    .relations
                    .project(&["expression"])?
                    .rename("expression", "operation")?,
            )?
            .project(&["expression"])?;
        let typed = operand_types
            .project(&["expression"])?
            .and(&scoped.project(&["expression"])?)?
            .and_not(&unknown)?;
        let meeting = attributes.and(&typed)?.and(&scoped)?.and(
            &chain
                .attributes
                .rename_all(&[("expression", "operation"), ("type", "other")])?,
        )?;
        let shared = meeting.project(&["expression", "attribute"])?;
        let conflicts = meeting
            .and_relconst(&Relconst::not_equal("type", "other"))?
            .project(&["expression", "attribute", "type", "other"])?;
        let doubled = meeting
            .and(
                &meeting
                    .project(&["expression", "attribute", "operation"])?
                    .rename("operation", "second")?,
            )?
            .and_relconst(&Relconst::less("operation", "second"))?
            .project(&["expression", "attribute"])?;
        Ok(Images {
            attributes,
            typed,
            shared,
            conflicts,
            doubled,
        })
    }

    /// `{expression}`: the images whose operands' types are known, but whose operands share no
    /// attribute with the tuples in scope, give one a type that a tuple doesn't, or share one
    /// with more than one tuple.
    fn broken(&self) -> Result<Relation, Error> {
        /*
            const broken: Relation {expression: Integer} = union{
                self.typed not matching self.shared,
                self.conflicts project {expression},
                self.doubled project {expression},
            };
        */
        self.typed
            .and_not(&self.shared.project(&["expression"])?)?
            .or(&self.conflicts.project(&["expression"])?)?
            .or(&self.doubled.project(&["expression"])?)
    }
}

/// `{expression, type}`: the type of each `image` whose operand's type is known, and whose
/// operand keeps the rules about what it shares with the tuples in scope (see
/// [`Images::broken`]), which is the relation type of the attributes of its operand that it
/// doesn't share.
fn image_types(f: &Facts, chain: &Chain, types: &Relation) -> Result<Relation, Error> {
    /*
        const i: Images = Images{f, chain, types};

        const image_types: Relation {expression: Integer, type: Text} = types_of_headings{
            attributes: i.attributes matching i.typed not matching i.shared,
            expressions: i.typed not matching i.broken,
        };
    */
    let i = Images::new(f, chain, types)?;
    types_of_headings(
        &i.attributes.and(&i.typed)?.and_not(&i.shared)?,
        &i.typed.and_not(&i.broken()?)?,
    )
}

/// `image` takes a relation, where a tuple is in scope, and the relation shares at least one
/// attribute with the tuples in scope, of the same type, and none with more than one of them.
fn images(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const i: Images = Images{f, v.chain, v.expression_types};

        const unscoped: Relation {expression: Integer, start: Integer, end: Integer} =
            f.images project {expression} not matching f.in_row join f.image_spans;

        const not_relations: Relation {
            operand: Integer, type: Text, start: Integer, end: Integer,
        } = f.images
            project {operand}
            join (v.expression_types rename {expression as operand})
            not matching v.chain.relation_types
            join (f.expression_spans rename {expression as operand});

        const unshared: Relation {expression: Integer, start: Integer, end: Integer} =
            i.typed not matching i.shared join f.image_spans;
    */
    let i = Images::new(f, &v.chain, &v.expression_types)?;
    let unscoped = f
        .images
        .project(&["expression"])?
        .and_not(&f.in_row.project(&["expression"])?)?
        .and(&f.image_spans)?;
    report(found, &unscoped, |_| {
        "`image` needs a tuple in scope, as the values that `extend` and `replace` compute have"
            .to_owned()
    });
    let not_relations = f
        .images
        .project(&["operand"])?
        .and(&v.expression_types.rename("expression", "operand")?)?
        .and_not(&v.chain.relation_types)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    report(found, &not_relations, |row| {
        format!(
            "`image` takes a relation, but this is `{}`",
            row.text("type")
        )
    });
    let unshared = i
        .typed
        .and_not(&i.shared.project(&["expression"])?)?
        .and(&f.image_spans)?;
    report(found, &unshared, |_| {
        "`image` needs its operand to share an attribute with the tuple in scope".to_owned()
    });
    report(found, &i.conflicts.and(&f.image_spans)?, |row| {
        format!(
            "`{}` is `{}` in the operand of `image`, but `{}` in the tuple in scope",
            row.text("attribute"),
            row.text("type"),
            row.text("other")
        )
    });
    report(found, &i.doubled.and(&f.image_spans)?, |row| {
        format!(
            "`{}` is an attribute of more than one tuple in scope here",
            row.text("attribute")
        )
    });
    Ok(())
}

/// `{operator}`: the comparisons, which compare relations too, as sets of tuples: `=`, `<>`, and
/// `<=`, `<`, `>=`, and `>` for subset, proper subset, superset, and proper superset.
fn comparison_operators() -> Result<Relation, Error> {
    /*
        const comparison_operators: Relation {operator: Text} = Relation{
            {operator: "="}, {operator: "<>"}, {operator: "<"}, {operator: "<="}, {operator: ">"},
            {operator: ">="},
        };
    */
    let mut operators = constant("operator", "=");
    for operator in ["<>", "<", "<=", ">", ">="] {
        operators = operators.or(&constant("operator", operator))?;
    }
    Ok(operators)
}

/// `{expression, left_type, right_type}`: the comparisons whose operands are both relations,
/// Booleans among them, whose types are known, with those types. They compare the relations as
/// sets of tuples, which must have the same attributes.
fn relation_comparisons(f: &Facts, chain: &Chain, types: &Relation) -> Result<Relation, Error> {
    /*
        const typed: Relation {expression: Integer, role: Text, type: Text} =
            f.operands
            matching (f.operations matching comparison_operators{} where arity = 2)
            join (types rename {expression as operand})
            matching chain.relation_types
            project {expression, role, type};

        const relation_comparisons: Relation {
            expression: Integer, left_type: Text, right_type: Text,
        } = join{
            typed where role = "left" project {expression, type as left_type},
            typed where role = "right" project {expression, type as right_type},
        };
    */
    let comparisons = f
        .operations
        .and(&comparison_operators()?)?
        .and(&constant("arity", 2))?
        .project(&["expression"])?;
    let typed = f
        .operands
        .and(&comparisons)?
        .and(&types.rename("expression", "operand")?)?
        .and(&chain.relation_types)?
        .project(&["expression", "role", "type"])?;
    let side = |role: &str, name: &str| -> Result<Relation, Error> {
        typed
            .and(&constant("role", role))?
            .project(&["expression", "type"])?
            .rename("type", name)
    };
    side("left", "left_type")?.and(&side("right", "right_type")?)
}

/// `{expression, left_type, right_type, values}`: the comparisons `=` and `<>` whose operands are
/// both values compared only for equality, procedure values and tuples, whose types are known,
/// with those types, and how messages call the left operand's values (see
/// [`equality_types`]). Two procedure values are equal when they are the same procedure with
/// equal arguments bound, and two tuples when they have the same attributes with equal values,
/// which only values of the same type can be.
fn equality_comparisons(f: &Facts, types: &Relation) -> Result<Relation, Error> {
    /*
        const typed: Relation {expression: Integer, role: Text, type: Text, values: Text} =
            f.operands
            matching (
                f.operations
                where (operator = "=" or operator = "<>") and arity = 2
            )
            join (types rename {expression as operand})
            join equality_types{types project {type}}
            project {expression, role, type, values};

        const equality_comparisons: Relation {
            expression: Integer, left_type: Text, right_type: Text, values: Text,
        } = join{
            typed where role = "left" project {expression, type as left_type, values},
            typed where role = "right" project {expression, type as right_type},
        };
    */
    let comparisons = f
        .operations
        .and(&constant("operator", "=").or(&constant("operator", "<>"))?)?
        .and(&constant("arity", 2))?
        .project(&["expression"])?;
    let typed = f
        .operands
        .and(&comparisons)?
        .and(&types.rename("expression", "operand")?)?
        .and(&equality_types(f, &types.project(&["type"])?)?)?
        .project(&["expression", "role", "type", "values"])?;
    let left = typed
        .and(&constant("role", "left"))?
        .project(&["expression", "type", "values"])?
        .rename("type", "left_type")?;
    let right = typed
        .and(&constant("role", "right"))?
        .project(&["expression", "type"])?
        .rename("type", "right_type")?;
    left.and(&right)
}

/// `{expression, type}`: the type of each comparison of relations with the same attributes, and
/// of each `=` and `<>` of procedure values or tuples of the same type, Boolean.
fn relation_comparison_types(
    f: &Facts,
    chain: &Chain,
    types: &Relation,
) -> Result<Relation, Error> {
    /*
        const relation_comparison_types: Relation {expression: Integer, type: Text} =
            union{
                relation_comparisons{f, chain, types},
                equality_comparisons{f, types} remove {values},
            }
            where left_type = right_type
            project {expression}
            times Relation{ {type: "Boolean"} };
    */
    relation_comparisons(f, chain, types)?
        .or(&equality_comparisons(f, types)?.project(&[
            "expression",
            "left_type",
            "right_type",
        ])?)?
        .and_relconst(&Relconst::equal("left_type", "right_type"))?
        .project(&["expression"])?
        .and(&constant("type", "Boolean"))
}

/// `{expression, type}`: the type of each `not` whose operand is a relation whose type is known,
/// which is its operand's type.
fn negation_types(f: &Facts, chain: &Chain, types: &Relation) -> Result<Relation, Error> {
    /*
        const negation_types: Relation {expression: Integer, type: Text} =
            f.negations
            join (types rename {expression as operand})
            matching chain.relation_types
            project {expression, type};
    */
    f.negations
        .and(&types.rename("expression", "operand")?)?
        .and(&chain.relation_types)?
        .project(&["expression", "type"])
}

/// `not` takes a relation, of any type.
fn negations(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const not_relations: Relation {operand: Integer, type: Text, start: Integer, end: Integer} =
            f.negations
            project {operand}
            join (v.expression_types rename {expression as operand})
            not matching v.chain.relation_types
            join (f.expression_spans rename {expression as operand});
    */
    let not_relations = f
        .negations
        .project(&["operand"])?
        .and(&v.expression_types.rename("expression", "operand")?)?
        .and_not(&v.chain.relation_types)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    report(found, &not_relations, |row| {
        format!("`not` takes relations, but this is `{}`", row.text("type"))
    });
    Ok(())
}

/// `{expression, type}`: the type of each restriction whose operands' types are known, and
/// whose operands' headings keep its operator's rules (see [`Restrictions::broken`]), which is
/// its left operand's type.
fn restriction_types(f: &Facts, chain: &Chain, types: &Relation) -> Result<Relation, Error> {
    /*
        const r: Restrictions = restrictions{f, chain, types};

        const restriction_types: Relation {expression: Integer, type: Text} =
            r.operands
            where side = "left"
            matching (r.typed minus broken{r, f})
            project {expression, type};
    */
    let r = Restrictions::new(f, chain, types)?;
    r.operands
        .and(&constant("side", "left"))?
        .and(&r.typed.and_not(&r.broken(f)?)?)?
        .project(&["expression", "type"])
}

/// `{expression, operation, variable, type}`: the names in the values that `extend` and
/// `replace` compute that are attributes of the operand of an operation whose tuple is in scope
/// there, with the operation, and the attribute's type.
fn row_references(f: &Facts, chain: &Chain) -> Result<Relation, Error> {
    /*
        const row_references: Relation {
            expression: Integer, operation: Integer, variable: Text, type: Text,
        } = join{
            f.references,
            f.in_row,
            chain.attributes rename {expression as operation, attribute as variable},
        };
    */
    f.references.and(&f.in_row)?.and(
        &chain
            .attributes
            .rename_all(&[("expression", "operation"), ("attribute", "variable")])?,
    )
}

/// `{expression}`: the names in values that `extend` or `replace` computes where the tuple in
/// scope isn't known yet, since its relation's type isn't, so that whether the name is one of
/// its attributes can't be told.
fn unknown_rows(f: &Facts, chain: &Chain) -> Result<Relation, Error> {
    /*
        const unknown_rows: Relation {expression: Integer} =
            f.in_row
            not matching (chain.relations project {expression as operation})
            project {expression};
    */
    f.in_row
        .and_not(
            &chain
                .relations
                .project(&["expression"])?
                .rename("expression", "operation")?,
        )?
        .project(&["expression"])
}

/// `{expression, routine, name}`: each name that is neither a variable nor an attribute of a
/// tuple in scope, as `bound` (`{expression, declaration}`) and `chain` have them, but the name
/// of functions, with each function of that name. A function's name used as a value is the
/// relation the function defines (see [`FunctionValues`]). A name in a value that `extend` or
/// `replace` computes is taken for a function only once the tuples in scope there are known, so
/// that it can't turn out to be an attribute after all.
fn named_functions(f: &Facts, chain: &Chain, bound: &Relation) -> Result<Relation, Error> {
    /*
        const named_functions: Relation {expression: Integer, routine: Integer, name: Text} =
            f.references
            not matching bound
            not matching row_references{f, chain}
            not matching unknown_rows{f, chain}
            rename {variable as name}
            join (f.operators where kind = "function" project {routine, name});
    */
    f.references
        .and_not(&bound.project(&["expression"])?)?
        .and_not(&row_references(f, chain)?.project(&["expression"])?)?
        .and_not(&unknown_rows(f, chain)?)?
        .rename("variable", "name")?
        .and(
            &f.operators
                .and(&constant("kind", "function"))?
                .project(&["routine", "name"])?,
        )
}

/// `{expression, type}`: the type of each name in a value that `extend` or `replace` computes
/// that is an attribute of exactly one tuple in scope there, and no variable in scope there, as
/// `bound` (`{expression, declaration}`) has them. A name that is both is an error (see
/// [`scope`]).
fn attribute_types(f: &Facts, chain: &Chain, bound: &Relation) -> Result<Relation, Error> {
    /*
        const rows: Relation {
            expression: Integer, operation: Integer, variable: Text, type: Text,
        } = row_references{f, chain};

        const attribute_types: Relation {expression: Integer, type: Text} =
            rows
            not matching bound
            not matching (
                rows
                join (rows project {expression, operation as other})
                where operation <> other
            )
            project {expression, type};
    */
    let rows = row_references(f, chain)?;
    let operations = rows.project(&["expression", "operation"])?;
    let several = operations
        .and(&operations.rename("operation", "other")?)?
        .and_relconst(&Relconst::not_equal("operation", "other"))?
        .project(&["expression"])?;
    rows.and_not(&bound.project(&["expression"])?)?
        .and_not(&several)?
        .project(&["expression", "type"])
}

/// `{type, attribute, attribute_type}`: the attributes of each relation type among the `type`s of
/// `types`, and of the relation types those attributes have in turn.
///
/// This and [`types_of_headings`] are the steps of working out types that aren't relational: a
/// type is its text, which the algebra can't take apart or build from its parts.
fn headings_of_types(types: &Relation) -> Result<Relation, Error> {
    taken_apart(types, true, false)
}

/// `{type, attribute, attribute_type}`: the attributes of each relation type and tuple type among
/// the `type`s of `types`, and of the relation types and tuple types those attributes have in
/// turn.
fn headings_of_types_and_tuples(types: &Relation) -> Result<Relation, Error> {
    taken_apart(types, true, true)
}

/// `{type, attribute, attribute_type}`: the attributes of each tuple type among the `type`s of
/// `types`, and of the tuple types those attributes have in turn.
fn headings_of_tuple_types(types: &Relation) -> Result<Relation, Error> {
    taken_apart(types, false, true)
}

/// The attributes of the relation types among the `type`s of `types` if `relations`, and of the
/// tuple types if `tuples`, and of those that their attributes have in turn.
fn taken_apart(types: &Relation, relations: bool, tuples: bool) -> Result<Relation, Error> {
    let mut pending: Vec<String> = types
        .tuples()
        .iter()
        .map(|tuple| {
            let row = Row {
                relation: types,
                tuple,
            };
            row.text("type").to_owned()
        })
        .collect();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut rows: Vec<Vec<Value>> = Vec::new();
    while let Some(ty) = pending.pop() {
        if !seen.insert(ty.clone()) {
            continue;
        }
        let heading = match parse_type(&ty) {
            Some(TypeExpression::Relation {
                heading,
                others: None,
                ..
            }) if relations => heading,
            Some(TypeExpression::Tuple { heading, .. }) if tuples => heading,
            _ => continue,
        };
        for attribute in heading {
            let attribute_type = attribute.ty.text();
            rows.push(vec![
                ty.as_str().into(),
                attribute.name.text.as_str().into(),
                attribute_type.as_str().into(),
            ]);
            pending.push(attribute_type);
        }
    }

    Relation::new(
        vec![
            Attribute::new("type", Type::Text),
            Attribute::new("attribute", Type::Text),
            Attribute::new("attribute_type", Type::Text),
        ],
        rows,
    )
}

/// `{type, attribute, attribute_type}` and `{type}`: the attributes that the relation types with
/// `...` among the `type`s of `types` require, and those types, whether they require any or not.
/// No attribute's type has `...`, so the attributes' own types are relation types with whole
/// headings, if relation types at all. See [`headings_of_types`].
fn open_types(types: &Relation) -> Result<(Relation, Relation), Error> {
    let mut required: Vec<Vec<Value>> = Vec::new();
    let mut open: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        let ty = row.text("type");
        let Some(TypeExpression::Relation {
            heading,
            others: Some(_),
            ..
        }) = parse_type(ty)
        else {
            continue;
        };
        open.push(vec![ty.into()]);
        for attribute in heading {
            required.push(vec![
                ty.into(),
                attribute.name.text.as_str().into(),
                attribute.ty.text().as_str().into(),
            ]);
        }
    }

    Ok((
        Relation::new(
            vec![
                Attribute::new("type", Type::Text),
                Attribute::new("attribute", Type::Text),
                Attribute::new("attribute_type", Type::Text),
            ],
            required,
        )?,
        Relation::new(vec![Attribute::new("type", Type::Text)], open)?,
    ))
}

/// `{expression, type}`: for each of `expressions` (`{expression}`), the relation type of its
/// attributes in `attributes` (`{expression, attribute, type}`), which must give each attribute
/// one type. An expression without attributes is a Boolean. See [`headings_of_types`].
fn types_of_headings(attributes: &Relation, expressions: &Relation) -> Result<Relation, Error> {
    headings_as(attributes, expressions, relation_type)
}

/// `{expression, type}`: for each of `expressions` (`{expression}`), the tuple type of its
/// attributes in `attributes` (`{expression, attribute, type}`), which must give each attribute
/// one type.
fn tuple_types_of_headings(
    attributes: &Relation,
    expressions: &Relation,
) -> Result<Relation, Error> {
    headings_as(attributes, expressions, tuple_type)
}

/// `{expression, type}`: for each of `expressions` (`{expression}`), the type that `written`
/// writes for its attributes in `attributes` (`{expression, attribute, type}`), which must give
/// each attribute one type.
fn headings_as(
    attributes: &Relation,
    expressions: &Relation,
    written: fn(Vec<(String, String)>) -> String,
) -> Result<Relation, Error> {
    let mut headings: BTreeMap<i64, Vec<(String, String)>> = BTreeMap::new();
    for tuple in expressions.tuples() {
        let row = Row {
            relation: expressions,
            tuple,
        };
        headings.entry(row.integer("expression")).or_default();
    }
    for tuple in attributes.tuples() {
        let row = Row {
            relation: attributes,
            tuple,
        };
        if let Some(heading) = headings.get_mut(&row.integer("expression")) {
            heading.push((
                row.text("attribute").to_owned(),
                row.text("type").to_owned(),
            ));
        }
    }

    let rows: Vec<Vec<Value>> = headings
        .into_iter()
        .map(|(expression, heading)| vec![expression.into(), written(heading).into()])
        .collect();
    Relation::new(
        vec![
            Attribute::new("expression", Type::Integer),
            Attribute::new("type", Type::Text),
        ],
        rows,
    )
}

/// A function's body ends with its result, a value of the function's result type, and calls no
/// procedure, since a function changes nothing and a procedure can.
fn function_bodies(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const functions: Relation {routine: Integer, name: Text} =
            f.operators where kind = "function" project {routine, name};

        const resultless: Relation {
            declaration: Integer, name: Text, type: Text, file: Text, start: Integer,
            end: Integer,
        } = functions
            matching f.bodies
            not matching f.returned
            join f.results
            rename {routine as declaration}
            join f.declarations
            where file = f.checked;

        const mistyped: Relation {
            routine: Integer, expression: Integer, name: Text, result: Text, type: Text,
            start: Integer, end: Integer,
        } = join{
                f.returned,
                functions,
                f.results rename {type as result},
                v.expression_types,
                f.expression_spans,
            }
            where type <> result;

        const calling: Relation {call: Integer, routine: Integer, start: Integer, end: Integer} =
            f.calls
            not matching f.function_calls
            matching (f.operators where kind = "procedure")
            project {call, caller as routine}
            matching functions
            join f.call_spans;
    */
    let functions = f
        .operators
        .and(&constant("kind", "function"))?
        .project(&["routine", "name"])?;

    let resultless = functions
        .and(&f.bodies)?
        .and_not(&f.returned.project(&["routine"])?)?
        .and(&f.results)?
        .rename("routine", "declaration")?;
    let resultless = in_checked(&resultless, f)?;
    report(found, &resultless, |row| {
        format!(
            "`{}` must end with its result, a value of type `{}`",
            row.text("name"),
            row.text("type")
        )
    });

    let mistyped = unfitting(
        f,
        &f.returned
            .and(&functions)?
            .and(&f.results.rename("type", "result")?)?
            .and(&v.expression_types)?,
        "type",
        "result",
    )?
    .and(&f.expression_spans)?;
    report(found, &mistyped, |row| {
        format!(
            "`{}` gives `{}`, but this is `{}`",
            row.text("name"),
            row.text("result"),
            row.text("type")
        )
    });

    let procedures = f
        .operators
        .and(&constant("kind", "procedure"))?
        .project(&["name"])?;
    let calling = f
        .calls
        .and_not(&f.function_calls.project(&["call"])?)?
        .and(&procedures)?
        .project(&["call", "caller"])?
        .rename("caller", "routine")?
        .and(&functions.project(&["routine"])?)?
        .and(&f.call_spans)?;
    report(found, &calling, |_| {
        "a function changes nothing, so it can't call a procedure".to_owned()
    });

    // Nor can it have a transaction, which is for changing what the program's database holds.
    /*
        const transacting: Relation {routine: Integer, start: Integer, end: Integer} =
            f.transactions matching functions;
    */
    let transacting = f.transactions.and(&functions.project(&["routine"])?)?;
    report(found, &transacting, |_| {
        "a function changes nothing, so it can't have a transaction".to_owned()
    });

    Ok(())
}

/// Calls: what they name, the variables their arguments use, and whether the arguments fit.
/// Returns the calls that resolved to exactly one operator, by where they are, and the
/// parameter each of their arguments goes to, and `{call, candidate}`, the operator each of
/// those calls resolved to.
fn calls(
    f: &Facts,
    v: &Variables,
    b: &Bindings,
    found: &mut Vec<Diagnostic>,
) -> Result<(Relation, Relation, Relation), Error> {
    // A call statement whose name is a variable in scope, holding a procedure value, calls the
    // value (see `value_calls_checked`). Any other call calls an operator, but a call
    // expression that names a procedure binds some of its arguments instead, making a procedure
    // value. The rest are calls to a name that no operator of their kind has: either it names an
    // operator of the other kind, or nothing at all. Each `kind` is left out of what the calls
    // are matched with, since it is the kind they don't have.
    /*
        const held: Relation {
            call: Integer, name: Text, kind: Text, statement: Integer, declaration: Integer,
            type: Text,
        } = b.calls
            where kind = "procedure"
            join (f.calls project {call, statement})
            join (v.in_scope rename {variable as name})
            join (v.types project {declaration, type})
            matching procedure_types{v.types project {type}};

        const mismatched: Relation {call: Integer, name: Text, kind: Text} =
            b.calls
            not matching f.operators
            not matching b.values
            not matching held;

        const to_functions: Relation {
            call: Integer, name: Text, kind: Text, start: Integer, end: Integer,
        } = mismatched
            where kind = "procedure"
            matching (f.operators where kind = "function" project {name})
            join f.call_spans;

        const to_nothing: Relation {
            call: Integer, name: Text, kind: Text, start: Integer, end: Integer,
        } = mismatched
            not matching (f.operators project {name})
            join f.call_spans;
    */
    let named = |kind: &str| -> Result<Relation, Error> {
        f.operators.and(&constant("kind", kind))?.project(&["name"])
    };
    let held = b
        .calls
        .and(&constant("kind", "procedure"))?
        .and(&f.calls.project(&["call", "statement"])?)?
        .and(&v.in_scope.rename("variable", "name")?)?
        .and(&v.types.project(&["declaration", "type"])?)?;
    let held = held.and(&procedure_types(&held.project(&["type"])?)?)?;
    let value_calls = held.project(&["call"])?;
    let mismatched = b
        .calls
        .and_not(&f.operators.project(&["name", "kind"])?)?
        .and_not(&b.values.project(&["call"])?)?
        .and_not(&value_calls)?;
    let to_functions = mismatched
        .and(&constant("kind", "procedure"))?
        .and(&named("function")?)?
        .and(&f.call_spans)?;
    report(found, &to_functions, |row| {
        format!(
            "`{}` is a function; `call` only works with procedures",
            row.text("name")
        )
    });
    let to_nothing = mismatched
        .and_not(&f.operators.project(&["name"])?)?
        .and(&f.call_spans)?;
    report(found, &to_nothing, |row| {
        format!(
            "there is no {} named `{}`",
            row.text("kind"),
            row.text("name")
        )
    });

    passing_to_be_changed(f, v, found)?;

    // A call that nothing fits. With a single candidate, say exactly what is wrong; with
    // several, that none of them fit.
    /*
        const wrong_type: Relation {
            argument: Integer, call: Integer, candidate: Integer, parameter: Text, type: Text,
            parameter_type: Text,
        } = wrong_type{b, f, types: v.expression_types};

        const fits: Relation {call: Integer, candidate: Integer} =
            fits{b, f, types: v.expression_types};

        const several_candidates: Relation {call: Integer} =
            b.pairs
            project {call}
            where count{b.pairs{call}} > 1;

        const unfit: Relation {call: Integer} = b.pairs project {call} not matching fits;

        const explained: Relation {call: Integer, name: Text, kind: Text} =
            unfit minus several_candidates join b.calls;
    */
    let wrong_type = b.wrong_type(f, &v.expression_types)?;
    let pairs = b.pairs.and_not(&value_calls)?;
    let fits = b.fits(f, &v.expression_types)?.and_not(&value_calls)?;
    let several_candidates = more_than_one(&pairs, "candidate", &["call"])?;
    let unfit = pairs
        .project(&["call"])?
        .and_not(&fits.project(&["call"])?)?;
    let explained = unfit.and_not(&several_candidates)?.and(&b.calls)?;

    // Each reason a single candidate doesn't fit, where the call or the argument is.
    /*
        const unknown_names: Relation {
            argument: Integer, call: Integer, candidate: Integer, parameter: Text, name: Text,
            kind: Text, start: Integer, end: Integer,
        } = b.named_unknown join explained join f.argument_spans;

        const unbound: Relation {
            argument: Integer, call: Integer, candidate: Integer, name: Text, kind: Text,
            start: Integer, end: Integer,
        } = b.unbound join explained join f.argument_spans;

        const doubled: Relation {
            argument: Integer, call: Integer, candidate: Integer, parameter: Text, name: Text,
            kind: Text, start: Integer, end: Integer,
        } = b.doubled join explained join f.argument_spans;

        const mistyped: Relation {
            argument: Integer, call: Integer, candidate: Integer, parameter: Text, type: Text,
            parameter_type: Text, name: Text, kind: Text, start: Integer, end: Integer,
        } = wrong_type join explained join f.argument_spans;

        const mispassed: Relation {
            argument: Integer, call: Integer, candidate: Integer, parameter: Text, mode: Text,
            parameter_mode: Text, name: Text, kind: Text, start: Integer, end: Integer,
        } = b.wrong_mode join explained join f.argument_spans;

        const missing: Relation {
            call: Integer, candidate: Integer, parameter: Text, name: Text, kind: Text,
            start: Integer, end: Integer,
        } = b.missing join explained join f.call_spans;

        const conflicting: Relation {
            call: Integer, candidate: Integer, variable: Text, name: Text, kind: Text,
            start: Integer, end: Integer,
        } = b.conflicting{f, v.expression_types} join explained join f.call_spans;
    */
    let at_argument = |reason: &Relation| -> Result<Relation, Error> {
        reason.and(&explained)?.and(&f.argument_spans)
    };
    let unknown_names = at_argument(&b.named_unknown)?;
    report(found, &unknown_names, |row| {
        format!(
            "`{}` has no parameter named `{}`",
            row.text("name"),
            row.text("parameter")
        )
    });
    let unbound = at_argument(&b.unbound)?;
    report(found, &unbound, |_| {
        "say which parameter this argument is for, as in `name: value`".to_owned()
    });
    let doubled = at_argument(&b.doubled)?;
    report(found, &doubled, |row| {
        format!("`{}` is given more than once", row.text("parameter"))
    });
    let mistyped = at_argument(&wrong_type)?;
    report(found, &mistyped, |row| {
        format!(
            "`{}` takes `{}`, but this argument is `{}`",
            row.text("parameter"),
            row.text("parameter_type"),
            row.text("type")
        )
    });
    let mispassed = at_argument(&b.wrong_mode)?;
    report(found, &mispassed, |row| {
        let (parameter, wanted) = (row.text("parameter"), row.text("parameter_mode"));
        if wanted == "const" {
            format!(
                "`{}` doesn't change `{parameter}`, so pass it without `{}`",
                row.text("name"),
                row.text("mode")
            )
        } else {
            format!("`{parameter}` must be passed as `{wanted}`")
        }
    });
    let missing = b
        .missing
        .and_not(&b.values)?
        .and(&explained)?
        .and(&f.call_spans)?;
    report(found, &missing, |row| {
        format!(
            "`{}` needs an argument for `{}`",
            row.text("name"),
            row.text("parameter")
        )
    });
    let unbindable = b.unbindable.and(&explained)?.and(&f.call_spans)?;
    report(found, &unbindable, |row| {
        format!(
            "`{}` has a `var` or `out` parameter, so it can't be a procedure value",
            row.text("name")
        )
    });
    let conflicting = b
        .conflicting(f, &v.expression_types)?
        .and(&explained)?
        .and(&f.call_spans)?;
    report(found, &conflicting, |row| {
        let (name, variable) = (row.text("name"), row.text("variable"));
        if variable.starts_with("heading ") {
            format!("the arguments of `{name}` give `{variable}` more than one heading")
        } else {
            format!("the arguments of `{name}` give `type {variable}` more than one type")
        }
    });

    /*
        const fitting_none: Relation {
            call: Integer, name: Text, kind: Text, start: Integer, end: Integer,
        } = unfit
            matching several_candidates
            join b.calls
            join f.call_spans;

        -- A call with an argument whose type isn't known seems to fit every candidate, but the
        -- argument's own problem is reported instead.
        const ambiguous: Relation {call: Integer} =
            fits
            project {call}
            where count{fits{call}} > 1
            not matching (f.arguments
                not matching (v.expression_types project {expression})
                project {call});

        const ambiguous_calls: Relation {
            call: Integer, name: Text, kind: Text, start: Integer, end: Integer,
        } = ambiguous join b.calls join f.call_spans;
    */
    let at_call =
        |calls: &Relation| -> Result<Relation, Error> { calls.and(&b.calls)?.and(&f.call_spans) };
    let fitting_none = at_call(&unfit.and(&several_candidates)?)?;
    report(found, &fitting_none, |row| {
        format!(
            "none of the `{}` {}s take these arguments",
            row.text("name"),
            row.text("kind")
        )
    });
    let untyped_calls = f
        .arguments
        .and_not(&v.expression_types.project(&["expression"])?)?
        .project(&["call"])?;
    let ambiguous = more_than_one(&fits, "candidate", &["call"])?.and_not(&untyped_calls)?;
    let ambiguous_calls = at_call(&ambiguous)?;
    report(found, &ambiguous_calls, |row| {
        format!("this call could mean more than one `{}`", row.text("name"))
    });

    // A call that exactly one operator fits resolves to it. The stages after checking find
    // calls and operators in the syntax trees by position, so that is how they are given: a
    // call by where its name is, an operator by its file and where its name is.
    /*
        const resolved: Relation {call: Integer, candidate: Integer} =
            fits not matching ambiguous;

        const located: Relation {call: Integer, file: Text, operator: Integer} =
            resolved
            join (f.call_spans project {call, start})
            join (f.declarations project {declaration as candidate, file, start as operator})
            project {start as call, file, operator};

        const parameters: Relation {argument: Integer, parameter: Text} =
            b.bound
            join resolved
            join (f.argument_spans project {argument, start})
            project {start as argument, parameter};
    */
    let resolved = fits.and_not(&ambiguous)?;
    let located = resolved
        .and(&f.call_spans.project(&["call", "start"])?)?
        .and(
            &f.declarations
                .project(&["declaration", "file", "start"])?
                .rename_all(&[("declaration", "candidate"), ("start", "operator")])?,
        )?
        .project(&["start", "file", "operator"])?
        .rename("start", "call")?;

    // The parameter each argument of a resolved call goes to, by where the argument starts,
    // and of each call of a procedure value.
    let parameters = b
        .bound
        .and(&resolved)?
        .project(&["argument", "parameter"])?
        .or(&value_calls_checked(f, v, &held, found)?)?
        .and(&f.argument_spans.project(&["argument", "start"])?)?
        .project(&["start", "parameter"])?
        .rename("start", "argument")?;

    Ok((located, parameters, resolved))
}

/// Calls of procedure values: `held` (`{call, name, declaration, type, ...}`) is each call
/// statement whose name is a variable holding a procedure value, with the variable and its
/// procedure type. Its arguments go to the type's parameters as a call's go to an operator's,
/// and must give each exactly one, of its type, as a `const` argument. A function can't call
/// one, since it changes nothing. Returns `{argument, parameter}`: the parameter each argument
/// goes to.
fn value_calls_checked(
    f: &Facts,
    v: &Variables,
    held: &Relation,
    found: &mut Vec<Diagnostic>,
) -> Result<Relation, Error> {
    /*
        const parameters: Relation {call: Integer, parameter: Text, parameter_type: Text} =
            held
            join procedure_parameters{held project {type}}
            project {call, parameter, parameter_type};

        const arguments: Relation {argument: Integer, call: Integer, mode: Text, expression: Integer} =
            f.arguments matching held;

        const named: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer, parameter: Text,
        } = arguments join (f.named rename {name as parameter});

        const shorthand: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer, parameter: Text,
        } = arguments
            not matching f.named
            join (f.references rename {variable as parameter})
            matching parameters;

        const positional: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer,
        } = arguments not matching f.named not matching shorthand;

        const only: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer, parameter: Text,
        } = positional
            join (parameters where count{parameters{call}} = 1 project {call, parameter})
            where count{arguments{call}} = 1;

        const bound: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer, parameter: Text,
        } = union{named, shorthand, only};
    */
    let parameters = held
        .and(&procedure_parameters(&held.project(&["type"])?)?)?
        .project(&["call", "parameter", "parameter_type"])?;
    let arguments = f.arguments.and(&held.project(&["call"])?)?;
    let named = arguments.and(&f.named.rename("name", "parameter")?)?;
    let shorthand = arguments
        .and_not(&f.named.project(&["argument"])?)?
        .and(&f.references.rename("variable", "parameter")?)?
        .and(&parameters.project(&["call", "parameter"])?)?;
    let positional = arguments
        .and_not(&f.named.project(&["argument"])?)?
        .and_not(&shorthand.project(&["argument"])?)?;
    let names = parameters.project(&["call", "parameter"])?;
    let several_parameters = more_than_one(&names, "parameter", &["call"])?;
    let several_arguments = more_than_one(
        &arguments.project(&["argument", "call"])?,
        "argument",
        &["call"],
    )?;
    let only = positional
        .and_not(&several_arguments)?
        .and(&names.and_not(&several_parameters)?)?;
    let bound = named.or(&shorthand)?.or(&only)?;

    // What makes a call of a procedure value wrong, reported where the call's name or the
    // argument is.
    let at_argument = |reason: &Relation| -> Result<Relation, Error> {
        reason
            .and(&f.calls.project(&["call", "name"])?)?
            .and(&f.argument_spans)
    };
    let unknown = at_argument(&bound.and_not(&names)?)?;
    report(found, &unknown, |row| {
        format!(
            "`{}` has no parameter named `{}`",
            row.text("name"),
            row.text("parameter")
        )
    });
    let unbound = at_argument(&positional.and_not(&only.project(&["argument"])?)?)?;
    report(found, &unbound, |_| {
        "say which parameter this argument is for, as in `name: value`".to_owned()
    });
    let known = bound.and(&names)?;
    let doubled = at_argument(&more_than_one(
        &known,
        "argument",
        &["argument", "call", "parameter"],
    )?)?;
    report(found, &doubled, |row| {
        format!("`{}` is given more than once", row.text("parameter"))
    });
    let mistyped = at_argument(&unfitting(
        f,
        &known.and(&parameters)?.and(&v.expression_types)?,
        "type",
        "parameter_type",
    )?)?;
    report(found, &mistyped, |row| {
        format!(
            "`{}` takes `{}`, but this argument is `{}`",
            row.text("parameter"),
            row.text("parameter_type"),
            row.text("type")
        )
    });
    let mispassed = at_argument(&known.and_not(&constant("mode", "const"))?)?;
    report(found, &mispassed, |row| {
        format!(
            "`{}` doesn't change `{}`, so pass it without `{}`",
            row.text("name"),
            row.text("parameter"),
            row.text("mode")
        )
    });
    let missing = names
        .and_not(&known.project(&["call", "parameter"])?)?
        .and(&f.calls.project(&["call", "name"])?)?
        .and(&f.call_spans)?;
    report(found, &missing, |row| {
        format!(
            "`{}` needs an argument for `{}`",
            row.text("name"),
            row.text("parameter")
        )
    });

    // A function changes nothing, so it calls no procedure, by its name or as a value.
    let functions = f
        .operators
        .and(&constant("kind", "function"))?
        .project(&["routine"])?
        .rename("routine", "caller")?;
    let in_functions = held
        .project(&["call"])?
        .and(&f.calls.project(&["call", "caller"])?)?
        .and(&functions)?
        .and(&f.call_spans)?;
    report(found, &in_functions, |_| {
        "a function changes nothing, so it can't call a procedure".to_owned()
    });

    known.project(&["argument", "parameter"])
}

/// `{type}`: those of the `type`s of `types` that are procedure types.
fn procedure_types(types: &Relation) -> Result<Relation, Error> {
    types_where(types, |ty| matches!(ty, TypeExpression::Procedure { .. }))
}

/// `{type}`: those of the `type`s of `types` that are tuple types.
fn tuple_types(types: &Relation) -> Result<Relation, Error> {
    types_where(types, |ty| matches!(ty, TypeExpression::Tuple { .. }))
}

/// `{type}`: those of the `type`s of `types` that `form` holds for.
fn types_where(types: &Relation, form: fn(&TypeExpression) -> bool) -> Result<Relation, Error> {
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        let ty = row.text("type");
        if parse_type(ty).is_some_and(|parsed| form(&parsed)) {
            rows.push(vec![ty.into()]);
        }
    }
    Relation::new(vec![Attribute::new("type", Type::Text)], rows)
}

/// `{type, values}`: those of the `type`s of `types` whose `=` and `<>` are the language's own,
/// the procedure types, the tuple types, the types with definitions, and the program's types
/// without, which are dummy types, with what messages call their values: `"procedure values"`,
/// `"tuples"`, or `"values"`. Such a type can have other operators too, by functions of the
/// program's own.
fn equality_types(f: &Facts, types: &Relation) -> Result<Relation, Error> {
    let own = f.selectors.project(&["type"])?.or(&f
        .types
        .and(&f.declarations.and(&constant("file", PROGRAM))?)?
        .project(&["type"])?)?;
    let defined = types.and(&own)?;
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        let ty = row.text("type");
        let values = match parse_type(ty) {
            Some(TypeExpression::Procedure { .. }) => "procedure values",
            Some(TypeExpression::Tuple { .. }) => "tuples",
            _ => continue,
        };
        rows.push(vec![ty.into(), values.into()]);
    }
    Relation::new(
        vec![
            Attribute::new("type", Type::Text),
            Attribute::new("values", Type::Text),
        ],
        rows,
    )?
    .or(&defined.and(&constant("values", "values"))?)
}

/// `{type, parameter, parameter_type}`: the parameters of each of the procedure types among the
/// `type`s of `types`.
fn procedure_parameters(types: &Relation) -> Result<Relation, Error> {
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        let ty = row.text("type");
        if let Some(TypeExpression::Procedure { heading, .. }) = parse_type(ty) {
            for parameter in heading {
                rows.push(vec![
                    ty.into(),
                    parameter.name.text.as_str().into(),
                    parameter.ty.text().as_str().into(),
                ]);
            }
        }
    }
    Relation::new(
        vec![
            Attribute::new("type", Type::Text),
            Attribute::new("parameter", Type::Text),
            Attribute::new("parameter_type", Type::Text),
        ],
        rows,
    )
}

/// How the arguments of every call go to the parameters of every operator it could mean, as far
/// as that can be told without the arguments' types. Those depend on what the calls resolve to,
/// since a call expression has the type of its function's result, so they are worked out in
/// rounds (see [`Variables`]), and the arguments' types are held to the parameters' last (see
/// [`Bindings::fits`]).
///
/// A call statement can mean any procedure with the name it calls, and a call expression any
/// function. A named argument goes to the parameter it names. An unnamed variable goes to the
/// parameter named like it, if there is one. Otherwise an unnamed argument goes to the only
/// parameter of a heading that has one, provided it is the call's only argument.
struct Bindings {
    /// `{call, name, kind}`: every call, the name it calls, and the kind of operator it can
    /// mean, `"procedure"` for a call statement and `"function"` for a call expression.
    calls: Relation,
    /// `{call, candidate}`: each call, and every operator it could mean.
    pairs: Relation,
    /// `{call, candidate}`: those of `pairs` where a call expression names a procedure, which
    /// binds some of its arguments rather than calling it, making a procedure value of it.
    values: Relation,
    /// `{call, candidate}`: those of `values` whose procedure has a `var` or `out` parameter,
    /// which a procedure value can't have, since a value can't hold a variable to change.
    unbindable: Relation,
    /// `{candidate, parameter, parameter_type, parameter_mode}`: the parameters of each operator.
    parameters: Relation,
    /// `{argument, call, candidate, parameter}`: the parameter each argument goes to, in each
    /// operator its call could mean.
    bound: Relation,
    /// `{argument, call, candidate, parameter}`: the arguments that name a parameter the
    /// candidate lacks, with the name.
    named_unknown: Relation,
    /// `{argument, call, candidate}`: the unnamed arguments that go to no parameter.
    unbound: Relation,
    /// `{call, candidate, parameter}`: the parameters no argument goes to.
    missing: Relation,
    /// `{argument, call, candidate, parameter}`: the arguments that go to a parameter another
    /// argument goes to as well.
    doubled: Relation,
    /// `{argument, call, candidate, parameter, mode, parameter_mode}`: the arguments passed in
    /// another mode than their parameter's.
    wrong_mode: Relation,
}

impl Bindings {
    fn gather(f: &Facts) -> Result<Bindings, Error> {
        /*
            const calls: Relation {call: Integer, name: Text, kind: Text} = union{
                f.calls
                    project {call, name}
                    matching f.function_calls
                    times Relation{ {kind: "function"} },
                f.calls
                    project {call, name}
                    not matching f.function_calls
                    times Relation{ {kind: "procedure"} },
            };

            const values: Relation {call: Integer, candidate: Integer} =
                calls
                where kind = "function"
                join (f.operators where kind = "procedure" rename {routine as candidate})
                project {call, candidate};

            const pairs: Relation {call: Integer, candidate: Integer} = union{
                calls join (f.operators rename {routine as candidate}) project {call, candidate},
                values,
            };

            const parameters: Relation {
                candidate: Integer, parameter: Text, parameter_type: Text, parameter_mode: Text,
            } = f.parameters project {
                routine as candidate, parameter, type as parameter_type, mode as parameter_mode,
            };

            const unbindable: Relation {call: Integer, candidate: Integer} =
                values
                matching (parameters where parameter_mode <> "const")
                project {call, candidate};

            const parameter_names: Relation {candidate: Integer, parameter: Text} =
                parameters project {candidate, parameter};

            const argument_calls: Relation {argument: Integer, call: Integer} =
                f.arguments project {argument, call};

            const argument_variables: Relation {argument: Integer, variable: Text} =
                f.arguments join f.references project {argument, variable};

            const tried: Relation {argument: Integer, call: Integer, candidate: Integer} =
                argument_calls join pairs;
        */
        let expressions = f.function_calls.project(&["call"])?;
        let names = f.calls.project(&["call", "name"])?;
        let calls = names
            .and(&expressions)?
            .and(&constant("kind", "function"))?
            .or(&names
                .and_not(&expressions)?
                .and(&constant("kind", "procedure"))?)?;

        // Every argument tried against every operator its call could mean, a call expression's
        // against the procedures of its name too, whose arguments it binds.
        let operators = f
            .operators
            .rename_all(&[("routine", "candidate")])?
            .project(&["candidate", "name", "kind"])?;
        let values = names
            .and(&expressions)?
            .and(
                &operators
                    .and(&constant("kind", "procedure"))?
                    .project(&["candidate", "name"])?,
            )?
            .project(&["call", "candidate"])?;
        let pairs = calls
            .and(&operators)?
            .project(&["call", "candidate"])?
            .or(&values)?;
        let parameters = f
            .parameters
            .project(&["routine", "parameter", "type", "mode"])?
            .rename_all(&[
                ("routine", "candidate"),
                ("type", "parameter_type"),
                ("mode", "parameter_mode"),
            ])?;
        let unbindable = values
            .and(&parameters.and_not(&constant("parameter_mode", "const"))?)?
            .project(&["call", "candidate"])?;
        let parameter_names = parameters.project(&["candidate", "parameter"])?;
        let argument_calls = f.arguments.project(&["argument", "call"])?;
        let argument_variables = f
            .arguments
            .project(&["argument", "expression"])?
            .and(&f.references)?
            .project(&["argument", "variable"])?;
        let tried = argument_calls.and(&pairs)?;

        // A named argument goes to the parameter it names, if there is one.
        /*
            const named: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
            } = tried join (f.named rename {name as parameter});

            const named_bound: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
            } = named matching parameter_names;

            const named_unknown: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
            } = named not matching parameter_names;
        */
        let named = tried.and(&f.named.rename("name", "parameter")?)?;
        let named_bound = named.and(&parameter_names)?;
        let named_unknown = named.and_not(&parameter_names)?;

        // An unnamed variable goes to the parameter named like it. Any other unnamed argument
        // goes to the only parameter of a one-parameter heading, if it is the call's only
        // argument.
        /*
            const unnamed: Relation {argument: Integer, call: Integer, candidate: Integer} =
                tried not matching f.named;

            const shorthand_bound: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
            } = unnamed
                join (argument_variables rename {variable as parameter})
                matching parameter_names;

            const positional: Relation {argument: Integer, call: Integer, candidate: Integer} =
                unnamed not matching shorthand_bound;

            const only_parameter: Relation {candidate: Integer, parameter: Text} =
                parameter_names
                where count{parameter_names{candidate}} = 1;

            const several_arguments: Relation {call: Integer} =
                argument_calls
                project {call}
                where count{argument_calls{call}} > 1;

            const positional_bound: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
            } = positional
                join only_parameter
                not matching several_arguments;

            const unbound: Relation {argument: Integer, call: Integer, candidate: Integer} =
                positional not matching positional_bound;
        */
        let unnamed = tried.and_not(&f.named.project(&["argument"])?)?;
        let shorthand_bound = unnamed
            .and(&argument_variables.rename("variable", "parameter")?)?
            .and(&parameter_names)?;
        let positional = unnamed.and_not(&shorthand_bound.project(&["argument", "candidate"])?)?;
        let several_parameters = more_than_one(&parameter_names, "parameter", &["candidate"])?;
        let only_parameter = parameter_names.and_not(&several_parameters)?;
        let several_arguments = more_than_one(&argument_calls, "argument", &["call"])?;
        let positional_bound = positional
            .and(&only_parameter)?
            .and_not(&several_arguments)?;
        let unbound = positional.and_not(&positional_bound.project(&["argument", "candidate"])?)?;

        /*
            const bound: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
            } = union{named_bound, shorthand_bound, positional_bound};

            const missing: Relation {call: Integer, candidate: Integer, parameter: Text} =
                pairs join parameter_names not matching bound;

            const doubled: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
            } = bound
                where count{bound{call, candidate, parameter}} > 1;

            const wrong_mode: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                mode: Text, parameter_mode: Text,
            } = bound
                join parameters
                join (f.arguments project {argument, mode})
                where mode <> parameter_mode
                project {argument, call, candidate, parameter, mode, parameter_mode};
        */
        let bound = named_bound.or(&shorthand_bound.or(&positional_bound)?)?;

        // What can stop a heading from fitting a call, besides the arguments' types.
        let missing = pairs.and(&parameter_names)?.and_not(&bound.project(&[
            "call",
            "candidate",
            "parameter",
        ])?)?;
        let doubled = more_than_one(
            &bound,
            "argument",
            &["argument", "call", "candidate", "parameter"],
        )?;
        let wrong_mode = bound
            .and(&parameters)?
            .and(&f.arguments.project(&["argument", "mode"])?)?
            .and_relconst(&Relconst::not_equal("mode", "parameter_mode"))?
            .project(&[
                "argument",
                "call",
                "candidate",
                "parameter",
                "mode",
                "parameter_mode",
            ])?;

        Ok(Bindings {
            calls,
            pairs,
            values,
            unbindable,
            parameters,
            bound,
            named_unknown,
            unbound,
            missing,
            doubled,
            wrong_mode,
        })
    }

    /// `{argument, call, candidate, parameter, parameter_type, parameter_mode, type}`: each
    /// argument whose type is known, as `types` (`{expression, type}`) has it, and its parameter
    /// in each candidate.
    fn typed(&self, f: &Facts, types: &Relation) -> Result<Relation, Error> {
        /*
            const typed: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                parameter_type: Text, parameter_mode: Text, type: Text,
            } = self.bound
                join self.parameters
                join (f.arguments join types project {argument, type});
        */
        let argument_types = f
            .arguments
            .project(&["argument", "expression"])?
            .and(types)?
            .project(&["argument", "type"])?;
        self.bound.and(&self.parameters)?.and(&argument_types)
    }

    /// `{call, candidate, variable, given}`: the type that each argument of each call gives each
    /// type variable in its parameter's type, in each candidate whose parameter's type it
    /// matches, and the heading, as the tuple type of it, that each argument of a relation type or
    /// a tuple type gives its parameter's (`heading of p`). Two arguments can give one variable
    /// different types, as one whose parameter's type is written with another's heading can.
    fn given(&self, f: &Facts, types: &Relation) -> Result<Relation, Error> {
        /*
            const typed: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                parameter_type: Text, parameter_mode: Text, type: Text,
            } = typed{self, f, types};

            const given: Relation {call: Integer, candidate: Integer, variable: Text, given: Text} =
                union{
                    typed join matched_types{typed project {parameter_type, type}}.given,
                    typed join headings_of_arguments{typed project {parameter, type}},
                }
                project {call, candidate, variable, given};
        */
        let typed = self.typed(f, types)?;
        let matched = matched_types(&typed.project(&["parameter_type", "type"])?)?;
        typed
            .and(&matched.given)?
            .project(&["call", "candidate", "variable", "given"])?
            .or(&typed
                .and(&headings_of_arguments(
                    &typed.project(&["parameter", "type"])?,
                )?)?
                .project(&["call", "candidate", "variable", "given"])?)
    }

    /// `{call, candidate, variable}`: the calls whose arguments give a type variable of a
    /// candidate more than one type.
    fn conflicting(&self, f: &Facts, types: &Relation) -> Result<Relation, Error> {
        /*
            const given: Relation {call: Integer, candidate: Integer, variable: Text, given: Text} =
                given{self, f, types};

            const conflicting: Relation {call: Integer, candidate: Integer, variable: Text} =
                given
                where count{given{call, candidate, variable}} > 1
                project {call, candidate, variable};
        */
        let given = self.given(f, types)?;
        more_than_one(&given, "given", &["call", "candidate", "variable"])
    }

    /// `{argument, call, candidate, parameter, type, parameter_type}`: the arguments whose type,
    /// as `types` (`{expression, type}`) has it, isn't their parameter's.
    fn wrong_type(&self, f: &Facts, types: &Relation) -> Result<Relation, Error> {
        // A parameter whose relation type has `...` in its heading, which only built-ins have,
        // takes any relation type that has the attributes it names, of the same types: Boolean,
        // the type of the relations with no attributes, where it names none, and the types
        // written `Relation {...}`.
        // A parameter whose type has type variables or `_` in it, which only built-ins have,
        // takes any argument whose type matches it, giving each variable a type.
        /*
            const differing: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                parameter_type: Text, parameter_mode: Text, type: Text,
            } = typed{self, f, types}
                where type <> parameter_type
                not matching (
                    proper_supertypes{f} rename {supertype as parameter_type}
                    times Relation{ {parameter_mode: "const"} }
                );

            const matched: Tuple {
                patterned: Relation {parameter_type: Text, type: Text},
                matching: Relation {parameter_type: Text, type: Text},
                given: Relation {parameter_type: Text, type: Text, variable: Text, given: Text},
            } = matched_types{differing project {parameter_type, type}};

            const unmatched: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                type: Text, parameter_type: Text,
            } = differing
                matching matched.patterned
                not matching matched.matching
                project {argument, call, candidate, parameter, type, parameter_type};

            const unequal: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                type: Text, parameter_type: Text,
            } = differing
                not matching matched.patterned
                project {argument, call, candidate, parameter, type, parameter_type};

            const open: Tuple {
                required: Relation {type: Text, attribute: Text, attribute_type: Text},
                types: Relation {type: Text},
            } = open_types{unequal project {parameter_type as type}};

            const generic: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                type: Text, parameter_type: Text,
            } = unequal
                matching (open.types rename {type as parameter_type})
                matching relation_types{unequal project {type}};

            const lacking: Relation {argument: Integer, candidate: Integer} =
                generic
                join (open.required rename {type as parameter_type})
                not matching headings_of_types{generic project {type}}
                project {argument, candidate};

            const wrong_type: Relation {
                argument: Integer, call: Integer, candidate: Integer, parameter: Text,
                type: Text, parameter_type: Text,
            } = union{unequal minus (generic not matching lacking), unmatched};
        */
        let row = [
            "argument",
            "call",
            "candidate",
            "parameter",
            "type",
            "parameter_type",
        ];
        let substitutable = constant("parameter_mode", "const")
            .and(&proper_supertypes(f)?.rename("supertype", "parameter_type")?)?;
        let differing = self
            .typed(f, types)?
            .and_relconst(&Relconst::not_equal("type", "parameter_type"))?
            .and_not(&substitutable)?;
        let matched = matched_types(&differing.project(&["parameter_type", "type"])?)?;
        let unmatched = differing
            .and(&matched.patterned)?
            .and_not(&matched.matching)?
            .project(&row)?;
        let unequal = differing.and_not(&matched.patterned)?.project(&row)?;
        let (required, open) = open_types(
            &unequal
                .project(&["parameter_type"])?
                .rename("parameter_type", "type")?,
        )?;
        let generic = unequal
            .and(&open.rename("type", "parameter_type")?)?
            .and(&relation_types(&unequal.project(&["type"])?)?)?;
        let lacking = generic
            .and(&required.rename("type", "parameter_type")?)?
            .and_not(&headings_of_types(&generic.project(&["type"])?)?)?
            .project(&["argument", "candidate"])?;
        unequal.and_not(&generic.and_not(&lacking)?)?.or(&unmatched)
    }

    /// `{call, candidate}`: the operators whose headings each call's arguments fit, with the
    /// arguments' types as `types` (`{expression, type}`) has them.
    fn fits(&self, f: &Facts, types: &Relation) -> Result<Relation, Error> {
        /*
            -- A procedure value takes the parameters no argument goes to.
            const failed: Relation {call: Integer, candidate: Integer} = union{
                self.named_unknown project {call, candidate},
                self.unbound project {call, candidate},
                self.missing project {call, candidate} minus self.values,
                self.unbindable,
                self.doubled project {call, candidate},
                self.wrong_mode project {call, candidate},
                wrong_type{self, f, types} project {call, candidate},
                conflicting{self, f, types} project {call, candidate},
            };

            const fits: Relation {call: Integer, candidate: Integer} = self.pairs minus failed;
        */
        let mut failed = self.named_unknown.project(&["call", "candidate"])?;
        let missing = self
            .missing
            .project(&["call", "candidate"])?
            .and_not(&self.values)?;
        for reason in [
            &self.unbound,
            &missing,
            &self.unbindable,
            &self.doubled,
            &self.wrong_mode,
            &self.wrong_type(f, types)?,
            &self.conflicting(f, types)?,
        ] {
            failed = failed.or(&reason.project(&["call", "candidate"])?)?;
        }
        self.pairs.and_not(&failed)
    }
}

/// Globals: global variables, which are in the program's database, and global constants, which
/// aren't. Only a transaction can read or change a global variable, so no function can, nor can
/// another global's value. One declared without a value holds a relation, which starts empty,
/// since nothing could prove that one of another type is assigned before it is read. Only a
/// program declares global variables, for now, while the prelude declares constants too.
fn globals(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    /*
        const variables: Relation {declaration: Integer, variable: Text} =
            f.globals not matching f.constants;

        const inside: Relation {statement: Integer} =
            f.ancestors
            matching (f.transactions project {statement as ancestor})
            project {statement};

        const read_outside: Relation {
            expression: Integer, declaration: Integer, variable: Text, start: Integer,
            end: Integer,
        } = v.bound
            join f.expressions
            not matching inside
            project {expression, declaration}
            join variables
            join f.expression_spans;

        const changed_outside: Relation {
            assignment: Integer, declaration: Integer, variable: Text, start: Integer,
            end: Integer,
        } = v.assigned
            join (f.assignments project {assignment, statement})
            not matching inside
            project {assignment, declaration}
            join variables
            join f.assignment_spans;
    */
    let variables = f.globals.and_not(&f.constants)?;
    let inside = f
        .ancestors
        .and(
            &f.transactions
                .project(&["statement"])?
                .rename("statement", "ancestor")?,
        )?
        .project(&["statement"])?;
    let outside = |uses: &Relation, spans: &Relation| -> Result<Relation, Error> {
        uses.and_not(&inside)?.and(&variables)?.and(spans)
    };
    let read_outside = outside(
        &v.bound
            .and(&f.expressions.project(&["expression", "statement"])?)?,
        &f.expression_spans,
    )?;
    let changed_outside = outside(
        &v.assigned
            .and(&f.assignments.project(&["assignment", "statement"])?)?,
        &f.assignment_spans,
    )?;
    for uses in [&read_outside, &changed_outside] {
        report(found, uses, |row| {
            format!(
                "`{}` is in the program's database, so only a transaction can read or change it",
                row.text("variable")
            )
        });
    }

    /*
        const valueless: Relation {
            declaration: Integer, variable: Text, type: Text, file: Text, start: Integer,
            end: Integer,
        } = f.globals
            not matching f.global_initializers
            join f.global_types
            not matching relation_types{f.global_types project {type}}
            join f.declarations
            where file = f.checked;
    */
    let valueless = f
        .globals
        .and_not(&f.global_initializers.project(&["declaration"])?)?
        .and(&f.global_types)?
        .and_not(&relation_types(&f.global_types.project(&["type"])?)?)?;
    report(found, &in_checked(&valueless, f)?, |row| {
        format!(
            "`{}` must be declared with its value, since a global of type `{}` can't be \
             without one",
            row.text("variable"),
            row.text("type")
        )
    });

    /*
        const mistyped: Relation {
            declaration: Integer, expression: Integer, variable: Text, variable_type: Text,
            type: Text, start: Integer, end: Integer,
        } = join{
                f.globals,
                f.global_initializers,
                f.global_types rename {type as variable_type},
                v.expression_types,
            }
            where type <> variable_type
            not matching (proper_supertypes{f} rename {supertype as variable_type})
            join f.expression_spans;
    */
    let mistyped = unfitting(
        f,
        &f.globals
            .and(&f.global_initializers)?
            .and(&f.global_types.rename("type", "variable_type")?)?
            .and(&v.expression_types)?,
        "type",
        "variable_type",
    )?
    .and(&f.expression_spans)?;
    report(found, &mistyped, |row| {
        format!(
            "`{}` takes `{}`, but this value is `{}`",
            row.text("variable"),
            row.text("variable_type"),
            row.text("type")
        )
    });

    /*
        const duplicates: Relation {
            declaration: Integer, variable: Text, file: Text, start: Integer, end: Integer,
        } = f.globals
            where count{f.globals{variable}} > 1
            join f.declarations
            where file = f.checked;
    */
    let duplicates = more_than_one(&f.globals, "declaration", &["declaration", "variable"])?;
    report(found, &in_checked(&duplicates, f)?, |row| {
        format!(
            "there is more than one global variable or constant named `{}`",
            row.text("variable")
        )
    });

    if f.checked == PRELUDE {
        report(found, &in_checked(&variables, f)?, |_| {
            "the prelude can't declare global variables yet".to_owned()
        });
    }

    Ok(())
}

/// A constant can't be worked out from itself: through its own value, the values of the other
/// constants its value uses, or the bodies of the functions it calls, since its value would
/// never be known. A function can call itself, since each call has arguments of its own, but a
/// constant has none. `applied` is `{expression, signature}`, the function each operation calls
/// and each function's name used as a value stands for, and `resolved` is `{call, candidate}`,
/// the operator each call calls.
fn constants_from_themselves(
    f: &Facts,
    v: &Variables,
    applied: &Relation,
    resolved: &Relation,
    found: &mut Vec<Diagnostic>,
) -> Result<(), Error> {
    /*
        const functions: Relation {candidate: Integer} =
            f.operators where kind = "function" project {routine as candidate};

        const uses: Relation {from: Integer, to: Integer} = union{
            v.bound join f.expressions project {routine as from, declaration as to},
            resolved
                matching functions
                join f.calls
                project {caller as from, candidate as to},
            applied join f.expressions project {routine as from, signature as to},
        };

        const circular: Relation {
            declaration: Integer, variable: Text, file: Text, start: Integer, end: Integer,
        } = uses
            tclose
            where from = to
            project {from as declaration}
            join (f.globals matching f.constants)
            join f.declarations
            where file = f.checked;
    */
    let functions = f
        .operators
        .and(&constant("kind", "function"))?
        .project(&["routine"])?
        .rename("routine", "candidate")?;
    let uses = v
        .bound
        .and(&f.expressions)?
        .project(&["routine", "declaration"])?
        .rename_all(&[("routine", "from"), ("declaration", "to")])?
        .or(&resolved
            .and(&functions)?
            .and(&f.calls)?
            .project(&["caller", "candidate"])?
            .rename_all(&[("caller", "from"), ("candidate", "to")])?)?
        .or(&applied
            .and(&f.expressions)?
            .project(&["routine", "signature"])?
            .rename_all(&[("routine", "from"), ("signature", "to")])?)?;
    let circular = uses
        .tclose()?
        .and_relconst(&Relconst::equal("from", "to"))?
        .project(&["from"])?
        .rename("from", "declaration")?
        .and(&f.globals.and(&f.constants)?)?;
    report(found, &in_checked(&circular, f)?, |row| {
        format!(
            "`{}` is worked out from `{}` itself",
            row.text("variable"),
            row.text("variable")
        )
    });

    Ok(())
}

/// `{type}`: those of the `type`s of `types` that are relation types, Boolean, the type of the
/// relations with no attributes, among them.
fn relation_types(types: &Relation) -> Result<Relation, Error> {
    let mut rows: Vec<Vec<Value>> = Vec::new();
    for tuple in types.tuples() {
        let row = Row {
            relation: types,
            tuple,
        };
        let ty = row.text("type");
        if ty == "Boolean" || matches!(parse_type(ty), Some(TypeExpression::Relation { .. })) {
            rows.push(vec![ty.into()]);
        }
    }
    Relation::new(vec![Attribute::new("type", Type::Text)], rows)
}

/// Arguments passed as `var` or `out`: they must be variables that may be changed, and no
/// variable may be passed that way twice in one call, since the order in which the changes
/// would be copied back is undefined.
fn passing_to_be_changed(
    f: &Facts,
    v: &Variables,
    found: &mut Vec<Diagnostic>,
) -> Result<(), Error> {
    // The condition needs its parentheses: a `where` condition ends at `or`, a relational
    // operator, and the union of the arguments passed as `var` with every `out` mode isn't it.
    /*
        const changeable: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer,
        } = f.arguments where (mode = "var" or mode = "out");

        const values: Relation {
            argument: Integer, mode: Text, expression: Integer, start: Integer, end: Integer,
        } = changeable
            project {argument, mode, expression}
            not matching f.references
            join f.argument_spans;

        const passed: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer, variable: Text,
            declaration: Integer, type: Text, variable_mode: Text,
        } = changeable join v.referenced;

        const unchangeable: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer, variable: Text,
            declaration: Integer, type: Text, variable_mode: Text, start: Integer, end: Integer,
        } = passed
            where variable_mode = "const"
            join f.argument_spans;

        const global: Relation {
            argument: Integer, call: Integer, mode: Text, expression: Integer, variable: Text,
            declaration: Integer, type: Text, variable_mode: Text, start: Integer, end: Integer,
        } = passed
            where variable_mode = "global"
            join f.argument_spans;

        const changed: Relation {argument: Integer, call: Integer, variable: Text} =
            passed project {argument, call, variable};

        const twice: Relation {argument: Integer, variable: Text, start: Integer, end: Integer} =
            changed
            where count{changed{call, variable}} > 1
            project {argument, variable}
            join f.argument_spans;
    */
    let changeable = f
        .arguments
        .and(&constant("mode", "var"))?
        .or(&f.arguments.and(&constant("mode", "out"))?)?;

    let values = changeable
        .project(&["argument", "mode", "expression"])?
        .and_not(&f.references.project(&["expression"])?)?
        .and(&f.argument_spans)?;
    report(found, &values, |row| {
        format!("only a variable can be passed as `{}`", row.text("mode"))
    });

    let passed = changeable.and(&v.referenced)?;
    let unchangeable = passed
        .and(&constant("variable_mode", "const"))?
        .and(&f.argument_spans)?;
    report(found, &unchangeable, |row| {
        format!(
            "`{}` can't be changed here, so it can't be passed as `{}`",
            row.text("variable"),
            row.text("mode")
        )
    });

    // The procedure could reach a global variable by its name as well as by the parameter, so
    // the two names for one variable would make the order of the changes matter.
    let global = passed
        .and(&constant("variable_mode", "global"))?
        .and(&f.argument_spans)?;
    report(found, &global, |row| {
        format!(
            "`{}` is in the program's database, so it can't be passed as `{}`",
            row.text("variable"),
            row.text("mode")
        )
    });

    let changed = passed.project(&["argument", "call", "variable"])?;
    let twice =
        more_than_one(&changed, "argument", &["argument", "variable"])?.and(&f.argument_spans)?;
    report(found, &twice, |row| {
        format!(
            "`{}` is passed to be changed more than once in this call",
            row.text("variable")
        )
    });

    Ok(())
}

// What the rules work out about variables, which several of them use.

/// Which variable each name refers to, and the variables' types.
struct Variables {
    /// `{declaration, statement, variable}`: each parameter and local in scope at each
    /// statement, by its declaration, with its name. A parameter is in scope throughout its
    /// routine, and a local variable or constant in the statements after its declaration in its
    /// block, and in everything those statements contain. Global variables are in scope too,
    /// wherever none of these has their name, but aren't among them.
    visible: Relation,
    /// `{declaration, statement, variable}`: each variable in scope at each statement, a global
    /// one among them where no parameter or local hides it.
    in_scope: Relation,
    /// `{declaration}`: the variables a routine owns, rather than its caller: its `out`
    /// parameters and its local variables. They are the ones that start without a value, and
    /// the only ones whose values can be moved.
    owned: Relation,
    /// `{expression, declaration}`: the variable each expression that names one refers to, which
    /// is the variable of that name in scope there.
    bound: Relation,
    /// `{assignment, declaration}`: the variable each assignment assigns.
    assigned: Relation,
    /// `{declaration, type, variable_mode}`: each variable whose type is known, with its type,
    /// and the mode it can be used in: a parameter's mode, `"local"` for a local variable,
    /// `"const"` for a constant, local or global, which is read like a `const` parameter, or
    /// `"global"` for a global variable.
    types: Relation,
    /// `{expression, variable, declaration, type, variable_mode}`: every expression that names a
    /// variable whose type is known, with the variable's type and mode.
    referenced: Relation,
    /// `{expression, routine, name}`: every expression that names functions rather than a
    /// variable, as [`named_functions`] has them.
    functions: Relation,
    /// The functions those expressions stand for.
    function_values: FunctionValues,
    /// `{expression, type}`: the type of every expression whose type is known.
    expression_types: Relation,
    /// The operands of the relational chain's operations, taken apart.
    chain: Chain,
}

impl Variables {
    fn work_out(f: &Facts, catalog: &Catalog, bindings: &Bindings) -> Result<Variables, Error> {
        /*
            const owned: Relation {declaration: Integer} = union{
                f.parameters where mode = "out" project {declaration},
                f.locals project {declaration},
            };
        */
        let owned = f
            .parameters
            .and(&constant("mode", "out"))?
            .project(&["declaration"])?
            .or(&f.locals.project(&["declaration"])?)?;

        // Scope: a parameter is in scope at every statement of its routine, and a local at
        // every statement with an ancestor after the local's declaration in the same block.
        /*
            const names: Relation {variable: Text, declaration: Integer} = union{
                f.parameters project {parameter as variable, declaration},
                f.locals project {variable, declaration},
            };

            const parameters: Relation {declaration: Integer, statement: Integer} =
                f.parameters join f.statements project {declaration, statement};

            const placed: Relation {statement: Integer, block: Integer, position: Integer} =
                f.statements project {statement, block, position};

            const declared_at: Relation {declaration: Integer, block: Integer, declared: Integer} =
                f.locals join placed project {declaration, block, position as declared};

            const locals: Relation {declaration: Integer, statement: Integer} =
                f.ancestors
                join (placed rename {statement as ancestor})
                join declared_at
                where declared < position
                project {declaration, statement};

            const visible: Relation {declaration: Integer, statement: Integer, variable: Text} =
                union{parameters, locals} join names;

            -- A global, variable or constant, is in scope at every statement, but where a
            -- parameter or a local of its name is: they hide it.
            const in_scope: Relation {declaration: Integer, statement: Integer, variable: Text} =
                union{
                    visible,
                    f.globals
                        times (f.statements project {statement})
                        not matching (visible project {statement, variable}),
                };
        */
        let names = f
            .parameters
            .project(&["parameter", "declaration"])?
            .rename("parameter", "variable")?
            .or(&f.locals.project(&["variable", "declaration"])?)?;
        let parameters = f
            .parameters
            .project(&["routine", "declaration"])?
            .and(&f.statements.project(&["statement", "routine"])?)?
            .project(&["declaration", "statement"])?;
        let placed = f.statements.project(&["statement", "block", "position"])?;
        let declared_at = f
            .locals
            .project(&["declaration", "statement"])?
            .and(&placed)?
            .project(&["declaration", "block", "position"])?
            .rename("position", "declared")?;
        let locals = f
            .ancestors
            .and(&placed.rename("statement", "ancestor")?)?
            .and(&declared_at)?
            .and_relconst(&Relconst::less("declared", "position"))?
            .project(&["declaration", "statement"])?;
        let visible = parameters.or(&locals)?.and(&names)?;
        let in_scope = visible.or(&f
            .globals
            .and(&f.statements.project(&["statement"])?)?
            .and_not(&visible.project(&["statement", "variable"])?)?)?;

        // A name refers to the variable of that name in scope at the statement that uses it.
        /*
            const bound: Relation {expression: Integer, declaration: Integer} =
                join{f.references, f.expressions, in_scope} project {expression, declaration};

            const assigned: Relation {assignment: Integer, declaration: Integer} =
                f.assignments
                rename {target as variable}
                join in_scope
                project {assignment, declaration};
        */
        let bound = f
            .references
            .and(&f.expressions.project(&["expression", "statement"])?)?
            .and(&in_scope)?
            .project(&["expression", "declaration"])?;
        let assigned = f
            .assignments
            .project(&["assignment", "target", "statement"])?
            .rename("target", "variable")?
            .and(&in_scope)?
            .project(&["assignment", "declaration"])?;

        // The types known without looking at variables are the literals'. An operation's is the
        // result of the signature its operands fit, which depends on their types.
        let mut values = f.literals.clone();

        // A local variable or a global declared without a type has its value's: the type of a
        // literal, an operation, or a call, or the type of the variable or constant it is a copy
        // of. That one may be a copy in turn, so the closure of the copies leads from each such
        // variable to one whose type is known. An `if` expression has its branches' type when they agree, an operation
        // the result type of the signature its operands fit, a call the result type of the
        // function its arguments fit, a relation literal without a heading the type its values
        // give it, an operation of the relational chain the type it makes of its operands', a
        // name in a value that `extend` or `replace` computes the type of the attribute it
        // names, and a function's name the type of the relation it defines, once the name turns
        // out to be no attribute; all depend on the types of other expressions, which may be
        // variables typed that way, so types are worked out in rounds, until a round finds no
        // more.
        /*
            var values: Relation {expression: Integer, type: Text} := f.literals;

            const untyped: Relation {declaration: Integer, expression: Integer} = union{
                f.initializers matching f.locals not matching f.local_types,
                f.global_initializers not matching f.global_types,
            };

            const copies: Relation {declaration: Integer, source: Integer} =
                untyped
                join (bound rename {declaration as source})
                project {declaration, source}
                tclose;

            loop [
                const from_values: Relation {declaration: Integer, type: Text} =
                    untyped join values project {declaration, type};

                const known: Relation {declaration: Integer, type: Text} = union{
                    f.parameters project {declaration, type},
                    f.local_types,
                    f.global_types,
                    from_values,
                };

                const from_copies: Relation {declaration: Integer, type: Text} =
                    copies
                    join (known rename {declaration as source})
                    project {declaration, type};

                const local_types: Relation {declaration: Integer, type: Text} = union{
                    f.local_types,
                    union{from_values, from_copies} matching f.locals,
                };

                const global_types: Relation {declaration: Integer, type: Text} = union{
                    f.global_types,
                    union{from_values, from_copies} matching f.globals,
                };

                const types: Relation {declaration: Integer, type: Text, variable_mode: Text} =
                    union{
                        f.parameters project {declaration, type, mode as variable_mode},
                        local_types
                            not matching f.constants
                            times Relation{ {variable_mode: "local"} },
                        local_types
                            matching f.constants
                            times Relation{ {variable_mode: "const"} },
                        global_types
                            not matching f.constants
                            times Relation{ {variable_mode: "global"} },
                        global_types
                            matching f.constants
                            times Relation{ {variable_mode: "const"} },
                    };

                const referenced: Relation {
                    expression: Integer, variable: Text, declaration: Integer, type: Text,
                    variable_mode: Text,
                } = join{f.references, bound, types};

                const expression_types: Relation {expression: Integer, type: Text} =
                    union{values, referenced project {expression, type}};

                const conditional_types: Relation {expression: Integer, type: Text} =
                    f.conditionals
                    join (expression_types rename {expression as then, type as then_type})
                    join (expression_types rename {expression as otherwise, type as otherwise_type})
                    where then_type = otherwise_type
                    project {expression, then_type as type};

                const functions: Relation {expression: Integer, routine: Integer, name: Text} =
                    named_functions{f, chain: chain{f, types: expression_types}, bound};

                const more: Relation {expression: Integer, type: Text} = union{
                    values,
                    conditional_types,
                    operation_types{f, catalog, types: expression_types},
                    call_types{f, bindings, types: expression_types},
                    literal_types{f, types: expression_types},
                    grouping_types{f, chain: chain{f, types: expression_types}},
                    ungrouping_types{f, chain: chain{f, types: expression_types}},
                    projection_types{f, chain: chain{f, types: expression_types}},
                    extension_types{
                        f,
                        chain: chain{f, types: expression_types},
                        types: expression_types,
                    },
                    attribute_types{f, chain: chain{f, types: expression_types}, bound},
                    combination_types{
                        f,
                        chain: chain{f, types: expression_types},
                        types: expression_types,
                    },
                    restriction_types{
                        f,
                        chain: chain{f, types: expression_types},
                        types: expression_types,
                    },
                    nary_signatures{f, catalog, types: expression_types} project {expression, type},
                    negation_types{f, chain: chain{f, types: expression_types}, types: expression_types},
                    closure_types{chain{f, types: expression_types}},
                    where_types{chain{f, types: expression_types}},
                    relation_comparison_types{f, chain: chain{f, types: expression_types}, types: expression_types},
                    image_types{f, chain: chain{f, types: expression_types}, types: expression_types},
                    FunctionValues{f, functions}.types,
                };

                -- The variables are those of the round that finds nothing more.
                if more = values then [ break; ];
                values := more;
            ] while true;
        */
        let untyped = f
            .locals
            .project(&["declaration"])?
            .and(&f.initializers)?
            .and_not(&f.local_types.project(&["declaration"])?)?
            .or(&f
                .global_initializers
                .and_not(&f.global_types.project(&["declaration"])?)?)?;
        let copies = untyped
            .and(&bound.rename("declaration", "source")?)?
            .project(&["declaration", "source"])?
            .tclose()?;
        loop {
            let from_values = untyped.and(&values)?.project(&["declaration", "type"])?;
            let known = f
                .parameters
                .project(&["declaration", "type"])?
                .or(&f.local_types)?
                .or(&f.global_types)?
                .or(&from_values)?;
            let from_copies = copies
                .and(&known.rename("declaration", "source")?)?
                .project(&["declaration", "type"])?;
            let worked_out = from_values.or(&from_copies)?;
            let local_types = f
                .local_types
                .or(&worked_out.and(&f.locals.project(&["declaration"])?)?)?;
            let global_types = f
                .global_types
                .or(&worked_out.and(&f.globals.project(&["declaration"])?)?)?;

            let types = f
                .parameters
                .project(&["declaration", "type", "mode"])?
                .rename("mode", "variable_mode")?
                .or(&local_types
                    .and_not(&f.constants)?
                    .and(&constant("variable_mode", "local"))?)?
                .or(&local_types
                    .and(&f.constants)?
                    .and(&constant("variable_mode", "const"))?)?
                .or(&global_types
                    .and_not(&f.constants)?
                    .and(&constant("variable_mode", "global"))?)?
                .or(&global_types
                    .and(&f.constants)?
                    .and(&constant("variable_mode", "const"))?)?;
            let referenced = f.references.and(&bound)?.and(&types)?;
            let expression_types = values.or(&referenced.project(&["expression", "type"])?)?;

            let branches = |branch: &str| -> Result<Relation, Error> {
                expression_types
                    .rename_all(&[("expression", branch), ("type", branch_type(branch))])
            };
            let conditional_types = f
                .conditionals
                .and(&branches("then")?)?
                .and(&branches("otherwise")?)?
                .and_relconst(&Relconst::equal("then_type", "otherwise_type"))?
                .project(&["expression", "then_type"])?
                .rename("then_type", "type")?;
            let chain = Chain::new(f, &expression_types)?;
            let functions = named_functions(f, &chain, &bound)?;
            let more = values
                .or(&conditional_types)?
                .or(&operation_types(f, catalog, &expression_types)?)?
                .or(&call_types(f, bindings, &expression_types)?)?
                .or(&literal_types(f, &expression_types)?)?
                .or(&extraction_types(f, &expression_types)?)?
                .or(&membership_types(f, &expression_types)?)?
                .or(&grouping_types(f, &chain)?)?
                .or(&ungrouping_types(f, &chain)?)?
                .or(&projection_types(f, &chain)?)?
                .or(&extension_types(f, &chain, &expression_types)?)?
                .or(&combination_types(f, &chain, &expression_types)?)?
                .or(&restriction_types(f, &chain, &expression_types)?)?
                .or(&nary_signatures(f, catalog, &expression_types)?
                    .project(&["expression", "type"])?)?
                .or(&attribute_types(f, &chain, &bound)?)?
                .or(&negation_types(f, &chain, &expression_types)?)?
                .or(&closure_types(&chain)?)?
                .or(&where_types(&chain)?)?
                .or(&relation_comparison_types(f, &chain, &expression_types)?)?
                .or(&image_types(f, &chain, &expression_types)?)?
                .or(&as_relation_types(f, &chain, &expression_types)?)?;
            let function_values = FunctionValues::new(f, &functions)?;
            let more = more.or(&function_values.types)?;

            if more == values {
                return Ok(Variables {
                    visible,
                    in_scope,
                    owned,
                    bound,
                    assigned,
                    types,
                    referenced,
                    functions,
                    function_values,
                    expression_types,
                    chain,
                });
            }
            values = more;
        }
    }
    /// `{expression, declaration, node}`: every read of a variable, which is any use of it but
    /// as an `out` argument, with the statement that reads it.
    fn reads(&self, f: &Facts) -> Result<Relation, Error> {
        /*
            const reads: Relation {expression: Integer, declaration: Integer, node: Integer} =
                self.bound
                not matching out_arguments{f}
                join f.expressions
                project {expression, declaration, statement as node};
        */
        let reads = self
            .bound
            .and_not(&out_arguments(f)?)?
            .and(&f.expressions.project(&["expression", "statement"])?)?
            .rename("statement", "node")?;
        Ok(reads)
    }

    /// `{declaration, node}`: the statements that give variables values, by `out` arguments, by
    /// assignments, and by the values local variables are declared with.
    fn given(&self, f: &Facts) -> Result<Relation, Error> {
        /*
            const given: Relation {declaration: Integer, node: Integer} = union{
                self.bound
                    matching out_arguments{f}
                    join f.expressions
                    project {declaration, statement as node},
                self.assigned
                    join f.assignments
                    project {declaration, statement as node},
                f.locals
                    matching f.initializers
                    project {declaration, statement as node},
            };
        */
        let passed_out = self
            .bound
            .and(&out_arguments(f)?)?
            .and(&f.expressions.project(&["expression", "statement"])?)?
            .project(&["declaration", "statement"])?;
        let assigned = self
            .assigned
            .and(&f.assignments.project(&["assignment", "statement"])?)?
            .project(&["declaration", "statement"])?;
        let initialized = f
            .locals
            .and(&f.initializers.project(&["declaration"])?)?
            .project(&["declaration", "statement"])?;

        let given = passed_out
            .or(&assigned)?
            .or(&initialized)?
            .rename("statement", "node")?;
        Ok(given)
    }
}

/// The operators, as the rules need them: each one's operand roles and result, with their types,
/// by the operator as it is written and its number of operands, as the facts identify an
/// operation's.
///
/// An operator that the table of symbols names is the function it calls, and each overload of
/// that function whose parameters are the operator's operands, `left` and `right` or
/// `operand`, is one of the operator's signatures, numbered as its routine is. The prelude
/// declares these functions for the built-in types. A program can give an operator a meaning
/// only for its own types, so an overload it declares counts only if it takes a type the program
/// declares; any other is one of the `orphans`. The operators the language has of its own,
/// `not`, `and`, `or`, `xor`, and `implies`, aren't among them: they take any relations, which
/// their headings type, as they do the other operations on relations.
struct Catalog {
    /// `{operator, arity, signature, role, type}`: the type of each operand role in each of
    /// each operator's signatures.
    roles: Relation,
    /// `{operator, arity, signature, type}`: the type of each operator's result in each of its
    /// signatures.
    results: Relation,
    /// `{operator, arity}`: the operators with more than one signature, whose operands pick one
    /// by their types.
    overloaded: Relation,
    /// `{operator, arity, function, signature}`: the overloads the program declares of a
    /// function an operator calls that take no type the program declares, which aren't
    /// signatures.
    orphans: Relation,
}

impl Catalog {
    fn new(f: &Facts) -> Result<Catalog, Error> {
        // Every overload of a function the table names might be a signature of its operator.
        /*
            const candidates: Relation {
                signature: Integer, function: Text, operator: Text, arity: Integer,
            } = f.operators
                where kind = "function"
                project {routine as signature, name as function}
                join f.symbols;

            const parameters: Relation {
                signature: Integer, function: Text, operator: Text, arity: Integer, role: Text,
                type: Text,
            } = candidates
                join (f.parameters project {routine as signature, parameter as role, type});
        */
        let candidates = f
            .operators
            .and(&constant("kind", "function"))?
            .project(&["routine", "name"])?
            .rename_all(&[("routine", "signature"), ("name", "function")])?
            .and(&f.symbols)?;
        let parameters = candidates.and(
            &f.parameters
                .project(&["routine", "parameter", "type"])?
                .rename_all(&[("routine", "signature"), ("parameter", "role")])?,
        )?;

        // It is one if its parameters are exactly the operator's operands: it has none that
        // isn't one, and lacks none.
        /*
            const stray: Relation {
                signature: Integer, function: Text, operator: Text, arity: Integer, role: Text,
                type: Text,
            } = parameters not matching operand_roles;

            const missing: Relation {
                signature: Integer, function: Text, operator: Text, arity: Integer, role: Text,
            } = candidates join operand_roles not matching parameters;

            const overloads: Relation {
                signature: Integer, function: Text, operator: Text, arity: Integer,
            } = candidates not matching stray not matching missing;
        */
        let operands = operand_roles()?;
        let stray = parameters.and_not(&operands)?;
        let missing = candidates
            .and(&operands)?
            .and_not(&parameters.project(&["signature", "role"])?)?;
        let overloads = candidates
            .and_not(&stray.project(&["signature"])?)?
            .and_not(&missing.project(&["signature"])?)?;

        // One the program declares must take a type the program declares.
        /*
            const in_program: Relation {declaration: Integer} =
                f.declarations where file = "program" project {declaration};

            const owning: Relation {signature: Integer} =
                parameters
                matching (f.types matching in_program project {type})
                project {signature};

            const orphans: Relation {
                signature: Integer, function: Text, operator: Text, arity: Integer,
            } = overloads
                matching (in_program rename {declaration as signature})
                not matching owning;

            const signatures: Relation {
                signature: Integer, function: Text, operator: Text, arity: Integer,
            } = overloads not matching orphans;
        */
        let in_program = f
            .declarations
            .and(&constant("file", PROGRAM))?
            .project(&["declaration"])?;
        let program_types = f.types.and(&in_program)?.project(&["type"])?;
        let owning = parameters.and(&program_types)?.project(&["signature"])?;
        let orphans = overloads
            .and(&in_program.rename("declaration", "signature")?)?
            .and_not(&owning)?;
        let signatures = overloads.and_not(&orphans.project(&["signature"])?)?;

        /*
            const roles: Relation {
                operator: Text, arity: Integer, signature: Integer, role: Text, type: Text,
            } = signatures join parameters project {operator, arity, signature, role, type};

            const results: Relation {
                operator: Text, arity: Integer, signature: Integer, type: Text,
            } = signatures
                join (f.results rename {routine as signature})
                project {operator, arity, signature, type};

            const signature_ids: Relation {operator: Text, arity: Integer, signature: Integer} =
                roles project {operator, arity, signature};

            const overloaded: Relation {operator: Text, arity: Integer} =
                signature_ids
                project {operator, arity}
                where count{signature_ids{operator, arity}} > 1;
        */
        let roles = signatures.and(&parameters)?.project(&[
            "operator",
            "arity",
            "signature",
            "role",
            "type",
        ])?;
        let results = signatures
            .and(&f.results.rename("routine", "signature")?)?
            .project(&["operator", "arity", "signature", "type"])?;
        let overloaded = more_than_one(
            &roles.project(&["operator", "arity", "signature"])?,
            "signature",
            &["operator", "arity"],
        )?;

        Ok(Catalog {
            roles,
            results,
            overloaded,
            orphans,
        })
    }
}

/// `{arity, role}`: the roles of an operator's operands, by how many it has.
/*
    const operand_roles: Relation {arity: Integer, role: Text} = Relation{
        {arity: 1, role: "operand"},
        {arity: 2, role: "left"},
        {arity: 2, role: "right"},
    };
*/
fn operand_roles() -> Result<Relation, Error> {
    Relation::new(
        vec![
            Attribute::new("arity", Type::Integer),
            Attribute::new("role", Type::Text),
        ],
        [
            vec![1_i64.into(), "operand".into()],
            vec![2_i64.into(), "left".into()],
            vec![2_i64.into(), "right".into()],
        ],
    )
}

/// `{operator, signature, type}`: the signatures of binary operators whose operands and result
/// are all of one type, `type`. They are the ones an operator applied to a list of operands can
/// be of, since each application's result is an operand of the next.
fn closed_signatures(catalog: &Catalog) -> Result<Relation, Error> {
    /*
        const closed_signatures: Relation {operator: Text, signature: Integer, type: Text} =
            join{
                catalog.results where arity = 2 project {operator, signature, type},
                catalog.roles
                    where arity = 2 and role = "left"
                    project {operator, signature, type},
                catalog.roles
                    where arity = 2 and role = "right"
                    project {operator, signature, type},
            };
    */
    let binary = constant("arity", 2);
    let role = |name: &str| -> Result<Relation, Error> {
        catalog
            .roles
            .and(&binary)?
            .and(&constant("role", name))?
            .project(&["operator", "signature", "type"])
    };
    catalog
        .results
        .and(&binary)?
        .project(&["operator", "signature", "type"])?
        .and(&role("left")?)?
        .and(&role("right")?)
}

/// `{operator, signature, type}`: the [`closed_signatures`] an operator can be applied to a
/// list of operands with: every one of an operator whose laws make it associative, and those
/// of an operator whose result on a list is the exact one whose type is one it has that for.
fn list_signatures(f: &Facts, catalog: &Catalog) -> Result<Relation, Error> {
    /*
        const list_signatures: Relation {operator: Text, signature: Integer, type: Text} =
            union{
                closed_signatures{catalog} matching f.folded_lists,
                closed_signatures{catalog} matching f.exact_lists,
            };
    */
    let closed = closed_signatures(catalog)?;
    closed
        .and(&f.folded_lists)?
        .or(&closed.and(&f.exact_lists)?)
}

/// `{expression, signature, type}`: the signature that each operator applied to a list of
/// operands is of, with its type, which is the result's: one of the operator's
/// [`list_signatures`], whose type every operand has, as `types` (`{expression, type}`) has
/// them.
fn nary_signatures(f: &Facts, catalog: &Catalog, types: &Relation) -> Result<Relation, Error> {
    /*
        const operand_types: Relation {expression: Integer, operator: Text, type: Text} =
            join{f.nary, f.nary_operands, types rename {expression as operand}}
            project {expression, operator, type};

        const typed: Relation {expression: Integer} =
            f.nary
            not matching (f.nary_operands not matching (types project {expression as operand}))
            project {expression};

        const mixed: Relation {expression: Integer} =
            operand_types
            join (operand_types rename {type as other})
            where type <> other
            project {expression};

        const nary_signatures: Relation {expression: Integer, signature: Integer, type: Text} =
            operand_types
            matching typed
            not matching mixed
            join list_signatures{f, catalog}
            project {expression, signature, type};
    */
    let operand_types = f
        .nary
        .and(&f.nary_operands)?
        .and(&types.rename("expression", "operand")?)?
        .project(&["expression", "operator", "type"])?;
    let typed = f.nary.project(&["expression"])?.and_not(
        &f.nary_operands
            .and_not(
                &types
                    .project(&["expression"])?
                    .rename("expression", "operand")?,
            )?
            .project(&["expression"])?,
    )?;
    let mixed = operand_types
        .and(&operand_types.rename("type", "other")?)?
        .and_relconst(&Relconst::not_equal("type", "other"))?
        .project(&["expression"])?;
    operand_types
        .and(&typed)?
        .and_not(&mixed)?
        .and(&list_signatures(f, catalog)?)?
        .project(&["expression", "signature", "type"])
}

/// An operator applied to a list of operands takes operands of one type, which its signatures
/// take as both their operands and their result, and which it has a list form for: any type,
/// for an operator whose laws make it associative, or one of the prelude's types it has an
/// exact result for.
fn nary_operations(
    f: &Facts,
    v: &Variables,
    catalog: &Catalog,
    found: &mut Vec<Diagnostic>,
) -> Result<(), Error> {
    /*
        const operand_types: Relation {
            expression: Integer, operator: Text, operand: Integer, type: Text,
        } = join{f.nary, f.nary_operands, v.expression_types rename {expression as operand}};

        const taken: Relation {operator: Text, type: Text} =
            closed_signatures{catalog} project {operator, type};

        const untaken: Relation {
            expression: Integer, operator: Text, operand: Integer, type: Text, start: Integer,
            end: Integer,
        } = operand_types
            not matching taken
            join (f.expression_spans rename {expression as operand});

        const unlisted: Relation {
            expression: Integer, operator: Text, type: Text, start: Integer, end: Integer,
        } = operand_types
            matching taken
            not matching list_signatures{f, catalog}
            project {expression, operator, type}
            join f.nary_spans;

        const mixed: Relation {
            expression: Integer, operator: Text, type: Text, other: Text, start: Integer,
            end: Integer,
        } = operand_types
            matching taken
            project {expression, operator, type}
            join (operand_types matching taken project {expression, type as other})
            where type < other
            join f.nary_spans;
    */
    let operand_types = f
        .nary
        .and(&f.nary_operands)?
        .and(&v.expression_types.rename("expression", "operand")?)?;
    let taken = closed_signatures(catalog)?.project(&["operator", "type"])?;
    let untaken = operand_types
        .and_not(&taken)?
        .and(&f.expression_spans.rename("expression", "operand")?)?;
    report(found, &untaken, |row| {
        format!(
            "`{}` doesn't take `{}`",
            row.text("operator"),
            row.text("type")
        )
    });
    let typed = operand_types
        .and(&taken)?
        .project(&["expression", "operator", "type"])?;
    let unlisted = typed
        .and_not(&list_signatures(f, catalog)?.project(&["operator", "type"])?)?
        .and(&f.nary_spans)?;
    report(found, &unlisted, |row| {
        format!(
            "`{}` can't take a list of `{}`, since no law makes it associative on it",
            row.text("operator"),
            row.text("type")
        )
    });
    let mixed = typed
        .and(
            &typed
                .project(&["expression", "type"])?
                .rename("type", "other")?,
        )?
        .and_relconst(&Relconst::less("type", "other"))?
        .and(&f.nary_spans)?;
    report(found, &mixed, |row| {
        format!(
            "`{}` takes operands of one type, but these are `{}` and `{}`",
            row.text("operator"),
            row.text("type"),
            row.text("other")
        )
    });

    Ok(())
}

/// `{expression, signature}`: the signature each operation is of. An operator with one
/// signature has only that one, whatever its operands, whose types are held to it one by one.
/// For an overloaded operator, it is the signature its operands fit, as far as their types are
/// known: one that matches at least one operand's type and is ruled out by none. The type of any
/// one role determines a signature, so there is at most one.
fn fitting(f: &Facts, catalog: &Catalog, types: &Relation) -> Result<Relation, Error> {
    /*
        const sole: Relation {expression: Integer, signature: Integer} =
            f.operations
            not matching catalog.overloaded
            join catalog.roles
            project {expression, signature};

        const tried: Relation {
            expression: Integer, operand: Integer, role: Text, type: Text, operator: Text,
            arity: Integer, signature: Integer, role_type: Text,
        } = join{
            f.operands,
            types rename {expression as operand},
            f.operations,
            catalog.roles rename {type as role_type},
        };

        const ruled_out: Relation {expression: Integer, signature: Integer} =
            tried
            where type <> role_type
            not matching (proper_supertypes{f} rename {supertype as role_type})
            project {expression, signature};

        const fitted: Relation {expression: Integer, signature: Integer} =
            union{sole, tried project {expression, signature} minus ruled_out};
    */
    let sole = f
        .operations
        .and_not(&catalog.overloaded)?
        .and(&catalog.roles)?
        .project(&["expression", "signature"])?;

    let tried = f
        .operands
        .and(&types.rename("expression", "operand")?)?
        .and(&f.operations)?
        .and(&catalog.roles.rename("type", "role_type")?)?;
    let ruled_out =
        unfitting(f, &tried, "type", "role_type")?.project(&["expression", "signature"])?;

    let fitted = sole.or(&tried
        .project(&["expression", "signature"])?
        .and_not(&ruled_out)?)?;
    Ok(fitted)
}

/// `{expression, type}`: the type of each call expression whose function is known: the only
/// function with its name, or the only one whose heading the arguments fit, with `types` as
/// the types of the expressions known so far. Like an operator with one signature, a function
/// that is the only one of its name gives its result's type even when an argument is wrong, so
/// that the mistake is reported once.
fn call_types(f: &Facts, bindings: &Bindings, types: &Relation) -> Result<Relation, Error> {
    /*
        const sole: Relation {call: Integer, candidate: Integer} =
            bindings.pairs
            where count{bindings.pairs{call}} = 1;

        const fits: Relation {call: Integer, candidate: Integer} = fits{bindings, f, types};

        const only_fit: Relation {call: Integer, candidate: Integer} =
            fits where count{fits{call}} = 1;

        const results: Relation {call: Integer, candidate: Integer, expression: Integer, type: Text} =
            union{sole, only_fit}
            join f.function_calls
            join (f.results rename {routine as candidate});

        const generic: Relation {type: Text} =
            variables_of_types{results project {type}} project {type};

        -- A call expression that names a procedure is a procedure value, of the parameters
        -- its arguments don't go to.
        const values: Relation {expression: Integer, type: Text} =
            value_types{bindings, union{sole, only_fit} matching bindings.values}
            join f.function_calls
            project {expression, type};

        const typed: Relation {expression: Integer, type: Text} = union{
            results not matching generic project {expression, type},
            instantiated{results matching generic, given{bindings, f, types}},
            values,
        };
    */
    let pairs = &bindings.pairs;
    let sole = pairs.and_not(&more_than_one(pairs, "candidate", &["call"])?)?;
    let fits = bindings.fits(f, types)?;
    let only_fit = fits.and_not(&more_than_one(&fits, "candidate", &["call"])?)?;

    // A result whose type has type variables has the type the arguments give it, if they give
    // each variable one.
    let results = sole
        .or(&only_fit)?
        .and(&f.function_calls)?
        .and(&f.results.rename("routine", "candidate")?)?;
    let generic = variables_of_types(&results.project(&["type"])?)?.project(&["type"])?;
    let values = value_types(bindings, &sole.or(&only_fit)?.and(&bindings.values)?)?
        .and(&f.function_calls)?
        .project(&["expression", "type"])?;
    let typed = results
        .and_not(&generic)?
        .project(&["expression", "type"])?
        .or(&instantiated(
            &results.and(&generic)?,
            &bindings.given(f, types)?,
        )?)?
        .or(&values)?;
    Ok(typed)
}

/// `{call, candidate, type}`: for each of `values` (`{call, candidate}`), where a call expression
/// binds some arguments of a procedure, the type of the procedure value it makes: a procedure
/// type of the parameters that none of the arguments go to.
fn value_types(bindings: &Bindings, values: &Relation) -> Result<Relation, Error> {
    /*
        const left: Relation {
            call: Integer, candidate: Integer, parameter: Text, parameter_type: Text,
        } = values
            join bindings.parameters
            not matching bindings.bound
            project {call, candidate, parameter, parameter_type};
    */
    let left = values
        .and(&bindings.parameters)?
        .and_not(
            &bindings
                .bound
                .project(&["call", "candidate", "parameter"])?,
        )?;

    let mut headings: BTreeMap<(i64, i64), Vec<(String, String)>> = BTreeMap::new();
    for tuple in values.tuples() {
        let row = Row {
            relation: values,
            tuple,
        };
        headings
            .entry((row.integer("call"), row.integer("candidate")))
            .or_default();
    }
    for tuple in left.tuples() {
        let row = Row {
            relation: &left,
            tuple,
        };
        if let Some(heading) = headings.get_mut(&(row.integer("call"), row.integer("candidate"))) {
            heading.push((
                row.text("parameter").to_owned(),
                row.text("parameter_type").to_owned(),
            ));
        }
    }

    let rows: Vec<Vec<Value>> = headings
        .into_iter()
        .map(|((call, candidate), heading)| {
            vec![
                call.into(),
                candidate.into(),
                procedure_type(heading).into(),
            ]
        })
        .collect();
    Relation::new(
        vec![
            Attribute::new("call", Type::Integer),
            Attribute::new("candidate", Type::Integer),
            Attribute::new("type", Type::Text),
        ],
        rows,
    )
}

/// `{expression, type}`: the type of each operation whose signature is known: that signature's
/// result.
fn operation_types(f: &Facts, catalog: &Catalog, types: &Relation) -> Result<Relation, Error> {
    /*
        const typed: Relation {expression: Integer, type: Text} =
            fitting{f, catalog, types}
            join f.operations
            join catalog.results
            project {expression, type};
    */
    let typed = fitting(f, catalog, types)?
        .and(&f.operations)?
        .and(&catalog.results)?
        .project(&["expression", "type"])?;
    Ok(typed)
}

/// The attribute that holds the type of an `if` expression's branch `branch`.
fn branch_type(branch: &str) -> &'static str {
    match branch {
        "then" => "then_type",
        _ => "otherwise_type",
    }
}

/// `{expression}`: the values of the arguments passed as `out`.
fn out_arguments(f: &Facts) -> Result<Relation, Error> {
    /*
        const out: Relation {expression: Integer} =
            f.arguments where mode = "out" project {expression};
    */
    let out = f
        .arguments
        .and(&constant("mode", "out"))?
        .project(&["expression"])?;
    Ok(out)
}

// Relational helpers.

/// The tuples of `r` whose `distinct` attribute has more than one value for the same values of
/// the other attributes, projected onto `keep`. For example, with `distinct` being `argument`,
/// the calls that have more than one argument. The Detour comments count instead, as in
/// `r project {call} where count{r{call}} > 1`.
fn more_than_one(r: &Relation, distinct: &str, keep: &[&str]) -> Result<Relation, Error> {
    r.and(&r.rename(distinct, "other")?)?
        .and_relconst(&Relconst::not_equal(distinct, "other"))?
        .project(keep)
}

/// `{type, supertype}`: each declared type with each of its proper supertypes: the types it is
/// declared an immediate subtype of, and theirs, and so on.
fn proper_supertypes(f: &Facts) -> Result<Relation, Error> {
    /*
        const proper_supertypes: Relation {type: Text, supertype: Text} = f.supertypes tclose;
    */
    f.supertypes.tclose()
}

/// The tuples of `r` whose value doesn't fit where it goes: its type, the attribute `value`, is
/// neither the type it meets there, the attribute `declared`, nor one of that type's subtypes.
/// The Detour comments write it out as `r where value <> declared not matching
/// (proper_supertypes{f} rename {type as value, supertype as declared})`.
fn unfitting(f: &Facts, r: &Relation, value: &str, declared: &str) -> Result<Relation, Error> {
    r.and_relconst(&Relconst::not_equal(value, declared))?
        .and_not(&proper_supertypes(f)?.rename_all(&[("type", value), ("supertype", declared)])?)
}

/// The tuples of `r`, which has a `declaration` attribute, declared in the file being checked,
/// joined with where they are declared: `r join f.declarations where file = f.checked`, as the
/// Detour comments write it out.
fn in_checked(r: &Relation, f: &Facts) -> Result<Relation, Error> {
    r.and(&f.declarations.and(&constant("file", f.checked))?)
}

/// The relation with a single attribute and a single tuple. ◄AND► with it restricts to the
/// tuples where `attribute` has `value`, which the Detour comments write as a `where`.
fn constant(attribute: &str, value: impl Into<Value>) -> Relation {
    let value = value.into();
    Relation::new(vec![Attribute::new(attribute, value.ty())], [vec![value]])
        .expect("one value of the attribute's own type")
}

// Turning violations into diagnostics.

/// Reports every tuple of `violations`, which must have `start` and `end` attributes.
fn report(found: &mut Vec<Diagnostic>, violations: &Relation, message: impl Fn(&Row) -> String) {
    for tuple in violations.tuples() {
        let row = Row {
            relation: violations,
            tuple,
        };
        found.push(Diagnostic {
            span: row.span(),
            message: message(&row),
        });
    }
}

/// One tuple of a relation, with its attributes looked up by name.
struct Row<'r> {
    relation: &'r Relation,
    tuple: &'r Tuple,
}

impl Row<'_> {
    fn value(&self, name: &str) -> &Value {
        let position = self
            .relation
            .position(name)
            .unwrap_or_else(|| panic!("a violation without `{name}`"));
        &self.tuple[position]
    }

    fn text(&self, name: &str) -> &str {
        match self.value(name) {
            Value::Text(text) => text.as_str(),
            other => panic!("`{name}` should be text, but is {other}"),
        }
    }

    fn integer(&self, name: &str) -> i64 {
        match self.value(name) {
            Value::Integer(integer) => *integer,
            other => panic!("`{name}` should be an integer, but is {other}"),
        }
    }

    fn span(&self) -> Span {
        self.integer("start") as usize..self.integer("end") as usize
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet, HashMap};

    use detour_algebra::Operator;
    use detour_syntax::ast::{BinaryOperator, UnaryOperator};
    use detour_syntax::parser::parse;

    use super::*;
    use crate::PRELUDE;
    use crate::facts::Aliases;

    /// Each operator's signatures, by the operator and its number of operands: the type of each
    /// operand role, in the order of the roles' names, and the type of the result.
    type Signatures = BTreeMap<(String, i64), BTreeSet<(Vec<(String, String)>, String)>>;

    /// The catalog of the real prelude.
    fn catalog() -> Catalog {
        let prelude = parse(PRELUDE).file;
        let aliases = Aliases::new(&[&prelude]);
        Catalog::new(&Facts::gather(&prelude, None, &aliases, &HashMap::new()).unwrap()).unwrap()
    }

    /// The signatures in `catalog`.
    fn declared(catalog: &Catalog) -> Signatures {
        let text = |relation: &Relation, tuple: &Tuple, name: &str| -> String {
            match &tuple[relation.position(name).unwrap()] {
                Value::Text(text) => text.to_string(),
                Value::Integer(integer) => integer.to_string(),
                other => panic!("`{name}` is {other}"),
            }
        };
        let key = |relation: &Relation, tuple: &Tuple| {
            (
                text(relation, tuple, "operator"),
                text(relation, tuple, "arity").parse::<i64>().unwrap(),
                text(relation, tuple, "signature"),
            )
        };

        let mut operands: BTreeMap<_, Vec<(String, String)>> = BTreeMap::new();
        for tuple in catalog.roles.tuples() {
            let role = text(&catalog.roles, tuple, "role");
            let ty = text(&catalog.roles, tuple, "type");
            operands
                .entry(key(&catalog.roles, tuple))
                .or_default()
                .push((role, ty));
        }

        let mut signatures = Signatures::new();
        for tuple in catalog.results.tuples() {
            let (operator, arity, signature) = key(&catalog.results, tuple);
            let mut roles = operands[&(operator.clone(), arity, signature)].clone();
            roles.sort();
            signatures
                .entry((operator, arity))
                .or_default()
                .insert((roles, text(&catalog.results, tuple, "type")));
        }
        signatures
    }

    /// The signatures of the engine's operators.
    fn implemented() -> Signatures {
        let mut signatures = Signatures::new();
        for operator in Operator::ALL {
            // The language's own operators are typed by their operands' headings, as the other
            // operations on relations are, rather than by signatures.
            if matches!(
                operator,
                Operator::Not | Operator::And | Operator::Or | Operator::Xor | Operator::Implies
            ) {
                continue;
            }
            for signature in operator.signatures() {
                let (operands, result) = signature.split_at(operator.arity());
                let mut roles: Vec<(String, String)> = operator
                    .roles()
                    .iter()
                    .zip(operands)
                    .map(|(role, ty)| (role.to_string(), ty.to_string()))
                    .collect();
                roles.sort();
                let result = result.first().map_or("Boolean".to_owned(), Type::to_string);
                signatures
                    .entry((operator.symbol().to_owned(), operator.arity() as i64))
                    .or_default()
                    .insert((roles, result));
            }
        }
        signatures
    }

    #[test]
    fn every_signature_has_a_result_type() {
        let catalog = catalog();
        let signatures = catalog
            .roles
            .project(&["operator", "arity", "signature"])
            .unwrap();
        let results = catalog
            .results
            .project(&["operator", "arity", "signature"])
            .unwrap();
        assert_eq!(signatures, results);
        assert_eq!(
            results.cardinality(),
            catalog.results.cardinality(),
            "a signature with two result types"
        );
    }

    /// The prelude declares exactly the overloads the engine evaluates, so that what the checker
    /// accepts is what the program can do, but for `and`, which takes any relations.
    #[test]
    fn the_prelude_declares_what_the_engine_implements() {
        assert_eq!(declared(&catalog()), implemented());
    }

    /// The facts give operands the roles `left` and `right`, or `operand`, which must be the
    /// engine's, and the engine names each operator after the function the table of symbols
    /// says it calls, or after itself when it is one of the language's own.
    #[test]
    fn the_table_of_symbols_names_the_engines_operators() {
        let engines = |symbol: &str, arity: usize| -> Operator {
            Operator::ALL
                .into_iter()
                .find(|o| o.symbol() == symbol && o.arity() == arity)
                .unwrap_or_else(|| panic!("no `{symbol}` with {arity} operands"))
        };
        let binary = BinaryOperator::ALL
            .into_iter()
            .map(|o| (o.symbol(), 2, o.function()));
        let unary = UnaryOperator::ALL
            .into_iter()
            .map(|o| (o.symbol(), 1, o.function()));
        for (symbol, arity, function) in binary.chain(unary) {
            let operator = engines(symbol, arity);
            let operands: &[&str] = match arity {
                1 => &["operand"],
                _ => &["left", "right"],
            };
            assert_eq!(&operator.roles()[..arity], operands);
            assert_eq!(operator.name(), function.unwrap_or(symbol));
        }
    }
}
