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
//! - every variable a statement uses is in scope, a local variable from the statement after its
//!   declaration, and no two variables in a routine share a name;
//! - a local variable's value, if it is declared with one, has its declared type;
//! - every call names a procedure, and its arguments fit exactly one of the procedures with that
//!   name;
//! - only a variable that may be changed is passed as `var` or `out`, and no variable is passed
//!   that way twice in one call;
//! - only a variable that may be changed is assigned, and only a value of its type;
//! - a variable has a value before it is read, and an `out` parameter has one before its
//!   procedure returns or the program ends;
//! - every integer literal fits in an Integer.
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
//! Fitting arguments to a heading follows the language's rules. A named argument goes to the
//! parameter of that name. An unnamed variable goes to the parameter named like it, if there is
//! one: `{line}` is shorthand for `{line: line}`. Otherwise an unnamed argument goes to the only
//! parameter of a heading that has one, provided it is the call's only argument. A heading fits
//! when every argument goes to exactly one parameter, every parameter gets exactly one argument,
//! and the types and modes agree.

use detour_algebra::{
    Attribute, Error, Name, Relation, Relconst, Tuple, Value, and, and_not, and_relconst, or,
    remove, rename, tclose,
};
use detour_syntax::ast::Span;
use detour_syntax::parser::Diagnostic;

use crate::facts::{Facts, PRELUDE};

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
}

pub(crate) fn apply(f: &Facts) -> Result<Outcome, Error> {
    let mut found = Vec::new();
    let v = Variables::work_out(f)?;
    builtins(f, &mut found)?;
    types(f, &mut found)?;
    parameters(f, &mut found)?;
    program(f, &mut found)?;
    literals(f, &mut found)?;
    scope(f, &v, &mut found)?;
    locals(f, &v, &mut found)?;
    assignments(f, &v, &mut found)?;
    definite_assignment(f, &v, &mut found)?;
    let (calls, arguments) = calls(f, &v, &mut found)?;

    // The stages after checking find local variables and expressions in the syntax trees by
    // where they start.
    let local_types = and(
        &and(&project(&f.locals, &["declaration"])?, &v.types)?,
        &project(&f.declarations, &["declaration", "start"])?,
    )?;
    let moved = and(
        &moves(f, &v)?,
        &project(&f.expression_spans, &["expression", "start"])?,
    )?;

    Ok(Outcome {
        diagnostics: found,
        calls,
        arguments,
        locals: rename(
            &project(&local_types, &["start", "type"])?,
            "start",
            "local",
        )?,
        moves: rename(&project(&moved, &["start"])?, "start", "expression")?,
    })
}

/// Built-ins declared in the program. Only the prelude declares built-ins, since nothing would
/// implement one that a program declared.
fn builtins(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    if f.checked == PRELUDE {
        return Ok(());
    }

    let operators = in_checked(
        &rename(
            &project(&f.operators, &["routine", "name"])?,
            "routine",
            "declaration",
        )?,
        f,
    )?;
    let bodiless = and_not(&operators, &rename(&f.bodies, "routine", "declaration")?)?;
    report(found, &bodiless, |row| {
        format!(
            "`{}` has no body; only the prelude declares built-in operators",
            row.text("name")
        )
    });

    // Type definitions can't be written yet, so every type a program declares is built in.
    report(found, &in_checked(&f.types, f)?, |row| {
        format!(
            "`{}` has no definition; only the prelude declares built-in types",
            row.text("type")
        )
    });

    Ok(())
}

/// Unknown types in headings, and types declared more than once.
fn types(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let declared = project(&f.types, &["type"])?;
    let unknown = and_not(&f.type_uses, &declared)?;
    report(found, &and(&unknown, &f.use_spans)?, |row| {
        format!("there is no type named `{}`", row.text("type"))
    });

    // Two declarations of one name, reported where the program makes them.
    let others = rename(&f.types, "declaration", "other")?;
    let pairs = and(&f.types, &others)?;
    let duplicates = project(
        &and_relconst(&pairs, &Relconst::not_equal("declaration", "other"))?,
        &["type", "declaration"],
    )?;
    report(found, &in_checked(&duplicates, f)?, |row| {
        format!("there is more than one type named `{}`", row.text("type"))
    });

    Ok(())
}

/// Headings that name two parameters alike, and functions with parameters they could change.
fn parameters(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let parameters = project(&f.parameters, &["routine", "parameter", "declaration"])?;
    let others = rename(&parameters, "declaration", "other")?;
    let duplicates = project(
        &and_relconst(
            &and(&parameters, &others)?,
            &Relconst::not_equal("declaration", "other"),
        )?,
        &["parameter", "declaration"],
    )?;
    report(found, &in_checked(&duplicates, f)?, |row| {
        format!(
            "this heading already has a parameter named `{}`",
            row.text("parameter")
        )
    });

    // A function sees its parameters only as values; changing them is for procedures.
    let functions = project(
        &and(&f.operators, &constant("kind", "function"))?,
        &["routine"],
    )?;
    let changeable = and_not(&f.parameters, &constant("mode", "const"))?;
    report(
        found,
        &in_checked(&and(&changeable, &functions)?, f)?,
        |row| {
            format!(
                "a function's parameters can't be `{}`; only procedures change their arguments",
                row.text("mode")
            )
        },
    );

    Ok(())
}

/// The `program` declaration. A program must have exactly one, with a body, and its heading may
/// ask only for what the prelude's `program` says the runtime supplies, declared exactly as
/// there; the heading can leave out whatever the program doesn't use. The prelude has at most
/// one, without a body, since its heading only says what the runtime supplies.
fn program(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let declared = in_checked(&rename(&f.programs, "routine", "declaration")?, f)?;
    let ours = project(&declared, &["declaration"])?;
    let several = more_than_one(&ours, "declaration", &["declaration"])?;
    report(found, &and(&several, &f.declarations)?, |_| {
        "there is more than one `program`".to_owned()
    });

    let bodies = rename(&f.bodies, "routine", "declaration")?;
    if f.checked == PRELUDE {
        report(found, &and(&declared, &bodies)?, |_| {
            "the prelude's `program` has no body; its heading says what the runtime supplies"
                .to_owned()
        });
        return Ok(());
    }

    if declared.cardinality() == 0 {
        found.push(Diagnostic {
            span: 0..0,
            message: "a program needs a `program` declaration, which is where it starts".to_owned(),
        });
    }

    let bodiless = and_not(&declared, &bodies)?;
    report(found, &bodiless, |_| {
        "this `program` has no body; only the prelude declares `program` without one".to_owned()
    });

    // What the program asks for, against what the prelude's `program` supplies.
    let theirs = rename(&ours, "declaration", "routine")?;
    let preludes = and_not(&f.programs, &theirs)?;
    let supplied = rename_all(
        &project(
            &and(&f.parameters, &preludes)?,
            &["parameter", "type", "mode"],
        )?,
        &[("type", "supplied_type"), ("mode", "supplied_mode")],
    )?;
    let asked = project(
        &and(&f.parameters, &theirs)?,
        &["parameter", "type", "mode", "declaration"],
    )?;

    let unknown = and_not(&asked, &project(&supplied, &["parameter"])?)?;
    report(found, &in_checked(&unknown, f)?, |row| {
        format!("the runtime doesn't supply `{}`", row.text("parameter"))
    });

    let matched = and(&asked, &supplied)?;
    let wrong_type = and_relconst(&matched, &Relconst::not_equal("type", "supplied_type"))?;
    report(found, &in_checked(&wrong_type, f)?, |row| {
        format!(
            "the runtime supplies `{}` as `{}`, not `{}`",
            row.text("parameter"),
            row.text("supplied_type"),
            row.text("type")
        )
    });
    let wrong_mode = and_relconst(&matched, &Relconst::not_equal("mode", "supplied_mode"))?;
    report(found, &in_checked(&wrong_mode, f)?, |row| {
        format!(
            "`{}` must be `{}`, as the runtime supplies it",
            row.text("parameter"),
            row.text("supplied_mode")
        )
    });

    Ok(())
}

/// Integer literals that don't fit in an Integer, which holds 64 bits.
fn literals(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let too_large = and_not(
        &f.integer_literals,
        &project(&f.integer_values, &["expression"])?,
    )?;
    report(found, &and(&too_large, &f.expression_spans)?, |row| {
        format!(
            "`{}` is too large for an Integer, whose largest value is {}",
            row.text("digits"),
            i64::MAX
        )
    });

    Ok(())
}

/// Variables that aren't in scope where a statement uses them, as a value or as the target of
/// an assignment.
fn scope(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let message = |row: &Row| format!("there is no `{}` here", row.text("variable"));

    let unbound = and_not(&f.references, &project(&v.bound, &["expression"])?)?;
    report(found, &and(&unbound, &f.expression_spans)?, message);

    let targets = rename(
        &project(&f.assignments, &["assignment", "target"])?,
        "target",
        "variable",
    )?;
    let unassignable = and_not(&targets, &project(&v.assigned, &["assignment"])?)?;
    report(found, &and(&unassignable, &f.assignment_spans)?, message);

    Ok(())
}

/// Local variables: none is named like a variable declared before it in its routine, and a
/// value it is declared with has its declared type.
fn locals(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let earlier = rename_all(
        &v.declared,
        &[("declaration", "other"), ("from", "other_from")],
    )?;
    let named_alike = and_relconst(
        &and(&rename(&f.locals, "step", "from")?, &earlier)?,
        &Relconst::less("other_from", "from"),
    )?;
    report(
        found,
        &in_checked(&project(&named_alike, &["declaration", "variable"])?, f)?,
        |row| {
            format!(
                "there is already a variable named `{}` here",
                row.text("variable")
            )
        },
    );

    let declared = and(
        &and(
            &project(&f.locals, &["declaration", "variable"])?,
            &rename(&f.local_types, "type", "variable_type")?,
        )?,
        &f.initializers,
    )?;
    let wrong_type = and_relconst(
        &and(&declared, &v.expression_types)?,
        &Relconst::not_equal("type", "variable_type"),
    )?;
    report(
        found,
        &and(
            &project(
                &wrong_type,
                &["expression", "variable", "variable_type", "type"],
            )?,
            &f.expression_spans,
        )?,
        |row| {
            format!(
                "`{}` takes `{}`, but this value is `{}`",
                row.text("variable"),
                row.text("variable_type"),
                row.text("type")
            )
        },
    );

    Ok(())
}

/// Assignments: only a variable that may be changed can be assigned, and only a value of its
/// type.
fn assignments(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let targets = and(
        &and(
            &rename(
                &project(&f.assignments, &["assignment", "target", "expression"])?,
                "target",
                "variable",
            )?,
            &v.assigned,
        )?,
        &rename(&v.types, "type", "variable_type")?,
    )?;

    let unchangeable = and(&targets, &constant("variable_mode", "const"))?;
    report(found, &and(&unchangeable, &f.assignment_spans)?, |row| {
        format!(
            "`{}` can't be changed here, so it can't be assigned",
            row.text("variable")
        )
    });

    let wrong_type = and_relconst(
        &and(&targets, &v.expression_types)?,
        &Relconst::not_equal("type", "variable_type"),
    )?;
    report(
        found,
        &and(
            &project(
                &wrong_type,
                &["expression", "variable", "variable_type", "type"],
            )?,
            &f.expression_spans,
        )?,
        |row| {
            format!(
                "`{}` takes `{}`, but this value is `{}`",
                row.text("variable"),
                row.text("variable_type"),
                row.text("type")
            )
        },
    );

    Ok(())
}

/// Variables must have a value before they are read, and an `out` parameter must have one
/// before its procedure returns.
///
/// A `const` or `var` parameter gets its value from the caller, so only the variables a routine
/// owns can lack one: its `out` parameters and its local variables. A variable is given a value
/// by being passed as an `out` argument, once the call returns, by being assigned, once the
/// assignment is done, or by the value it is declared with: in every case in the steps after
/// the statement's own, and not yet in the statement's other expressions. A procedure without a
/// body is built in and keeps the rule by itself.
fn definite_assignment(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let given = rename(&v.given(f)?, "step", "given")?;

    // An `out` parameter of a routine with a body that no step gives a value.
    let out_parameters = rename(
        &project(
            &and(&f.parameters, &constant("mode", "out"))?,
            &["routine", "parameter", "declaration"],
        )?,
        "parameter",
        "variable",
    )?;
    let procedures = rename(
        &project(&f.operators, &["routine", "name"])?,
        "name",
        "procedure",
    )?;
    let never = and(
        &and_not(
            &and(&out_parameters, &f.bodies)?,
            &project(&given, &["declaration"])?,
        )?,
        &f.declarations,
    )?;
    report(found, &and(&never, &procedures)?, |row| {
        format!(
            "`{}` must be given a value before `{}` returns",
            row.text("variable"),
            row.text("procedure")
        )
    });
    report(found, &and(&never, &f.programs)?, |row| {
        format!(
            "`{}` must be given a value before the program ends",
            row.text("variable")
        )
    });

    // A read of a variable the routine owns, with nothing giving it a value at an earlier step.
    let reads = and(&v.reads(f)?, &v.owned)?;
    let given_earlier = project(
        &and_relconst(&and(&reads, &given)?, &Relconst::less("given", "step"))?,
        &["expression"],
    )?;
    let too_early = and_not(&reads, &given_earlier)?;
    report(
        found,
        &and(&and(&too_early, &f.references)?, &f.expression_spans)?,
        |row| format!("`{}` has no value yet here", row.text("variable")),
    );

    Ok(())
}

/// `{expression}`: the variables read for their values, by an assignment or as a value a local
/// variable is declared with, whose values can be moved rather than copied, because nothing
/// reads the variable again before something gives it a new value.
///
/// Only a variable the routine owns can be moved from, since the others belong to the caller.
/// An `out` parameter's value is read when the routine returns. So far every body is
/// straight-line code, so what happens after a read is what happens at later steps.
fn moves(f: &Facts, v: &Variables) -> Result<Relation, Error> {
    let by_value = or(
        &project(&f.assignments, &["expression"])?,
        &project(&f.initializers, &["expression"])?,
    )?;
    let candidates = and(
        &and(&v.bound, &by_value)?,
        &and(&v.owned, &project(&f.expressions, &["expression", "step"])?)?,
    )?;

    let reads = rename_all(
        &v.reads(f)?,
        &[("expression", "read"), ("step", "read_step")],
    )?;
    let writes = rename(&v.given(f)?, "step", "write_step")?;

    // A read at a later step needs the value, unless a write in between replaces it.
    let later = and_relconst(
        &and(&candidates, &reads)?,
        &Relconst::less("step", "read_step"),
    )?;
    let replaced = project(
        &and_relconst(
            &and_relconst(
                &and(&later, &writes)?,
                &Relconst::less("step", "write_step"),
            )?,
            &Relconst::less("write_step", "read_step"),
        )?,
        &["expression", "read"],
    )?;
    let needed_later = project(&and_not(&later, &replaced)?, &["expression"])?;

    // So does returning an `out` parameter, unless a later write replaces the value.
    let outs = and(
        &candidates,
        &project(
            &and(&f.parameters, &constant("mode", "out"))?,
            &["declaration"],
        )?,
    )?;
    let rewritten = project(
        &and_relconst(&and(&outs, &writes)?, &Relconst::less("step", "write_step"))?,
        &["expression"],
    )?;
    let returned = and_not(&project(&outs, &["expression"])?, &rewritten)?;

    and_not(
        &and_not(&project(&candidates, &["expression"])?, &needed_later)?,
        &returned,
    )
}

/// Calls: what they name, the variables their arguments use, and whether the arguments fit.
/// Returns the calls that resolved to exactly one procedure, and the parameter each of their
/// arguments goes to.
fn calls(
    f: &Facts,
    v: &Variables,
    found: &mut Vec<Diagnostic>,
) -> Result<(Relation, Relation), Error> {
    let procedures = and(&f.operators, &constant("kind", "procedure"))?;
    let functions = and(&f.operators, &constant("kind", "function"))?;
    let names = |operators: &Relation| -> Result<Relation, Error> {
        rename(&project(operators, &["name"])?, "name", "procedure")
    };
    let procedure_names = names(&procedures)?;
    let function_names = names(&functions)?;
    let call_names = project(&f.calls, &["call", "procedure"])?;

    // Calls to a name that no procedure has: either it names only functions, or nothing at all.
    let not_procedures = and_not(&f.calls, &procedure_names)?;
    report(
        found,
        &and(&and(&not_procedures, &function_names)?, &f.call_spans)?,
        |row| {
            format!(
                "`{}` is a function; `call` only works with procedures",
                row.text("procedure")
            )
        },
    );
    report(
        found,
        &and(&and_not(&not_procedures, &function_names)?, &f.call_spans)?,
        |row| format!("there is no procedure named `{}`", row.text("procedure")),
    );

    // The type of each argument whose type is known, and the variable of each argument that
    // is one.
    let argument_calls = project(&f.arguments, &["argument", "call"])?;
    let argument_expressions = project(&f.arguments, &["argument", "expression"])?;
    let argument_types = project(
        &and(&argument_expressions, &v.expression_types)?,
        &["argument", "type"],
    )?;
    let argument_variables = project(
        &and(&argument_expressions, &f.references)?,
        &["argument", "variable"],
    )?;

    passing_to_be_changed(f, v, found)?;

    // Every argument tried against every procedure its call could mean.
    let candidates = and(
        &call_names,
        &rename_all(
            &project(&procedures, &["routine", "name"])?,
            &[("routine", "candidate"), ("name", "procedure")],
        )?,
    )?;
    let pairs = project(&candidates, &["call", "candidate"])?;
    let candidate_parameters = rename_all(
        &project(&f.parameters, &["routine", "parameter", "type", "mode"])?,
        &[
            ("routine", "candidate"),
            ("type", "parameter_type"),
            ("mode", "parameter_mode"),
        ],
    )?;
    let parameter_names = project(&candidate_parameters, &["candidate", "parameter"])?;
    let tried = and(&argument_calls, &pairs)?;

    // A named argument goes to the parameter it names, if there is one.
    let named = and(&tried, &rename(&f.named, "name", "parameter")?)?;
    let named_bound = and(&named, &parameter_names)?;
    let named_unknown = and_not(&named, &parameter_names)?;

    // An unnamed variable goes to the parameter named like it. Any other unnamed argument goes
    // to the only parameter of a one-parameter heading, if it is the call's only argument.
    let unnamed = and_not(&tried, &project(&f.named, &["argument"])?)?;
    let shorthand_bound = and(
        &and(
            &unnamed,
            &rename(&argument_variables, "variable", "parameter")?,
        )?,
        &parameter_names,
    )?;
    let positional = and_not(
        &unnamed,
        &project(&shorthand_bound, &["argument", "candidate"])?,
    )?;
    let several_parameters = more_than_one(&parameter_names, "parameter", &["candidate"])?;
    let only_parameter = and_not(&parameter_names, &several_parameters)?;
    let several_arguments = more_than_one(&argument_calls, "argument", &["call"])?;
    let positional_bound = and_not(&and(&positional, &only_parameter)?, &several_arguments)?;
    let unbound = and_not(
        &positional,
        &project(&positional_bound, &["argument", "candidate"])?,
    )?;

    let bindings = or(&named_bound, &or(&shorthand_bound, &positional_bound)?)?;

    // What can stop a heading from fitting a call.
    let missing = and_not(
        &and(&pairs, &parameter_names)?,
        &project(&bindings, &["call", "candidate", "parameter"])?,
    )?;
    let doubled = more_than_one(
        &bindings,
        "argument",
        &["argument", "call", "candidate", "parameter"],
    )?;
    let wrong_type = and_relconst(
        &and(&and(&bindings, &candidate_parameters)?, &argument_types)?,
        &Relconst::not_equal("type", "parameter_type"),
    )?;
    let wrong_mode = and_relconst(
        &and(
            &and(&bindings, &candidate_parameters)?,
            &project(&f.arguments, &["argument", "mode"])?,
        )?,
        &Relconst::not_equal("mode", "parameter_mode"),
    )?;

    let mut failed = project(&named_unknown, &["call", "candidate"])?;
    for reason in [&unbound, &missing, &doubled, &wrong_type, &wrong_mode] {
        failed = or(&failed, &project(reason, &["call", "candidate"])?)?;
    }
    let fits = and_not(&pairs, &failed)?;

    // A call that nothing fits. With a single candidate, say exactly what is wrong; with
    // several, that none of them fit.
    let several_candidates = more_than_one(&pairs, "candidate", &["call"])?;
    let unfit = and_not(&project(&pairs, &["call"])?, &project(&fits, &["call"])?)?;
    let explained = and(&and_not(&unfit, &several_candidates)?, &call_names)?;

    let at_argument = |reason: &Relation| -> Result<Relation, Error> {
        and(&and(reason, &explained)?, &f.argument_spans)
    };
    report(found, &at_argument(&named_unknown)?, |row| {
        format!(
            "`{}` has no parameter named `{}`",
            row.text("procedure"),
            row.text("parameter")
        )
    });
    report(found, &at_argument(&unbound)?, |_| {
        "say which parameter this argument is for, as in `name: value`".to_owned()
    });
    report(found, &at_argument(&doubled)?, |row| {
        format!("`{}` is given more than once", row.text("parameter"))
    });
    report(found, &at_argument(&wrong_type)?, |row| {
        format!(
            "`{}` takes `{}`, but this argument is `{}`",
            row.text("parameter"),
            row.text("parameter_type"),
            row.text("type")
        )
    });
    report(found, &at_argument(&wrong_mode)?, |row| {
        let (parameter, wanted) = (row.text("parameter"), row.text("parameter_mode"));
        if wanted == "const" {
            format!(
                "`{}` doesn't change `{parameter}`, so pass it without `{}`",
                row.text("procedure"),
                row.text("mode")
            )
        } else {
            format!("`{parameter}` must be passed as `{wanted}`")
        }
    });
    report(
        found,
        &and(&and(&missing, &explained)?, &f.call_spans)?,
        |row| {
            format!(
                "`{}` needs an argument for `{}`",
                row.text("procedure"),
                row.text("parameter")
            )
        },
    );

    let at_call = |calls: &Relation| -> Result<Relation, Error> {
        and(&and(calls, &call_names)?, &f.call_spans)
    };
    report(
        found,
        &at_call(&and(&unfit, &several_candidates)?)?,
        |row| {
            format!(
                "none of the `{}` procedures take these arguments",
                row.text("procedure")
            )
        },
    );
    let ambiguous = more_than_one(&fits, "candidate", &["call"])?;
    report(found, &at_call(&ambiguous)?, |row| {
        format!(
            "this call could mean more than one `{}`",
            row.text("procedure")
        )
    });

    // A call that exactly one procedure fits resolves to it. The stages after checking find
    // calls and operators in the syntax trees by position, so that is how they are given: a
    // call by where its procedure name is, an operator by its file and where its name is.
    let resolved = and_not(&fits, &ambiguous)?;
    let calls_at = rename(
        &project(&f.call_spans, &["call", "start"])?,
        "start",
        "position",
    )?;
    let operators_at = rename_all(
        &project(&f.declarations, &["declaration", "file", "start"])?,
        &[("declaration", "candidate"), ("start", "operator")],
    )?;
    let located = project(
        &and(&and(&resolved, &calls_at)?, &operators_at)?,
        &["position", "file", "operator"],
    )?;

    // The parameter each argument of a resolved call goes to, by where the argument starts.
    let arguments_at = rename(
        &project(&f.argument_spans, &["argument", "start"])?,
        "start",
        "position",
    )?;
    let bound = project(
        &and(&and(&bindings, &resolved)?, &arguments_at)?,
        &["position", "parameter"],
    )?;

    Ok((
        rename(&located, "position", "call")?,
        rename(&bound, "position", "argument")?,
    ))
}

/// Arguments passed as `var` or `out`: they must be variables that may be changed, and no
/// variable may be passed that way twice in one call, since the order in which the changes
/// would be copied back is undefined.
fn passing_to_be_changed(
    f: &Facts,
    v: &Variables,
    found: &mut Vec<Diagnostic>,
) -> Result<(), Error> {
    let changeable = or(
        &and(&f.arguments, &constant("mode", "var"))?,
        &and(&f.arguments, &constant("mode", "out"))?,
    )?;

    let literals = and(
        &project(&changeable, &["argument", "mode", "expression"])?,
        &f.literals,
    )?;
    report(found, &and(&literals, &f.argument_spans)?, |row| {
        format!("only a variable can be passed as `{}`", row.text("mode"))
    });

    let passed = and(&changeable, &v.referenced)?;
    let unchangeable = and(&passed, &constant("variable_mode", "const"))?;
    report(found, &and(&unchangeable, &f.argument_spans)?, |row| {
        format!(
            "`{}` can't be changed here, so it can't be passed as `{}`",
            row.text("variable"),
            row.text("mode")
        )
    });

    let changed = project(&passed, &["argument", "call", "variable"])?;
    let twice = more_than_one(&changed, "argument", &["argument", "variable"])?;
    report(found, &and(&twice, &f.argument_spans)?, |row| {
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
    /// `{routine, variable, declaration, from}`: every variable each routine has, and the step
    /// after which it is in scope: a local variable's declaration's step, and for a parameter,
    /// which is in scope throughout, -1.
    declared: Relation,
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
    /// and the mode it can be used in: a parameter's mode, or `"local"`.
    types: Relation,
    /// `{expression, variable, declaration, type, variable_mode}`: every expression that names a
    /// variable whose type is known, with the variable's type and mode.
    referenced: Relation,
    /// `{expression, type}`: the type of every expression whose type is known.
    expression_types: Relation,
}

impl Variables {
    fn work_out(f: &Facts) -> Result<Variables, Error> {
        let parameters = and(
            &rename(
                &project(&f.parameters, &["routine", "parameter", "declaration"])?,
                "parameter",
                "variable",
            )?,
            &constant("from", -1),
        )?;
        let declared = or(&parameters, &rename(&f.locals, "step", "from")?)?;
        let owned = or(
            &project(
                &and(&f.parameters, &constant("mode", "out"))?,
                &["declaration"],
            )?,
            &project(&f.locals, &["declaration"])?,
        )?;

        // A name refers to the variable of that name that is in scope at the step that uses it.
        let in_scope = |uses: &Relation, key: &str| -> Result<Relation, Error> {
            project(
                &and_relconst(&and(uses, &declared)?, &Relconst::less("from", "step"))?,
                &[key, "declaration"],
            )
        };
        let bound = in_scope(
            &and(
                &f.references,
                &project(&f.expressions, &["expression", "routine", "step"])?,
            )?,
            "expression",
        )?;
        let assigned = in_scope(
            &rename(
                &project(&f.assignments, &["assignment", "routine", "target", "step"])?,
                "target",
                "variable",
            )?,
            "assignment",
        )?;

        // A local variable declared without a type has its value's: a literal's type, or the
        // type of the variable it is a copy of. That variable may be a copy in turn, so the
        // closure of the copies leads from each such variable to one whose type is known.
        let parameter_types = project(&f.parameters, &["declaration", "type"])?;
        let untyped = and_not(
            &and(&project(&f.locals, &["declaration"])?, &f.initializers)?,
            &project(&f.local_types, &["declaration"])?,
        )?;
        let from_literals = project(&and(&untyped, &f.literals)?, &["declaration", "type"])?;
        let copies = project(
            &and(&untyped, &rename(&bound, "declaration", "source")?)?,
            &["declaration", "source"],
        )?;
        let known = or(&or(&parameter_types, &f.local_types)?, &from_literals)?;
        let from_copies = project(
            &and(&tclose(&copies)?, &rename(&known, "declaration", "source")?)?,
            &["declaration", "type"],
        )?;
        let local_types = or(&or(&f.local_types, &from_literals)?, &from_copies)?;

        let types = or(
            &rename(
                &project(&f.parameters, &["declaration", "type", "mode"])?,
                "mode",
                "variable_mode",
            )?,
            &and(&local_types, &constant("variable_mode", "local"))?,
        )?;
        let referenced = and(&and(&f.references, &bound)?, &types)?;
        let expression_types = or(&f.literals, &project(&referenced, &["expression", "type"])?)?;

        Ok(Variables {
            declared,
            owned,
            bound,
            assigned,
            types,
            referenced,
            expression_types,
        })
    }

    /// `{expression, declaration, step}`: every read of a variable, which is any use of it but
    /// as an `out` argument, with its step.
    fn reads(&self, f: &Facts) -> Result<Relation, Error> {
        and(
            &and_not(&self.bound, &out_arguments(f)?)?,
            &project(&f.expressions, &["expression", "step"])?,
        )
    }

    /// `{declaration, step}`: the steps at which variables are given values, by `out` arguments,
    /// by assignments, and by the values local variables are declared with.
    fn given(&self, f: &Facts) -> Result<Relation, Error> {
        let passed_out = project(
            &and(
                &and(&self.bound, &out_arguments(f)?)?,
                &project(&f.expressions, &["expression", "step"])?,
            )?,
            &["declaration", "step"],
        )?;
        let assigned = project(
            &and(
                &self.assigned,
                &project(&f.assignments, &["assignment", "step"])?,
            )?,
            &["declaration", "step"],
        )?;
        let initialized = project(
            &and(&f.locals, &project(&f.initializers, &["declaration"])?)?,
            &["declaration", "step"],
        )?;

        or(&or(&passed_out, &assigned)?, &initialized)
    }
}

/// `{expression}`: the values of the arguments passed as `out`.
fn out_arguments(f: &Facts) -> Result<Relation, Error> {
    project(
        &and(&f.arguments, &constant("mode", "out"))?,
        &["expression"],
    )
}

// Relational helpers.

/// The tuples of `r` whose `distinct` attribute has more than one value for the same values of
/// the other attributes, projected onto `keep`. For example, with `distinct` being `argument`,
/// the calls that have more than one argument.
fn more_than_one(r: &Relation, distinct: &str, keep: &[&str]) -> Result<Relation, Error> {
    let others = rename(r, distinct, "other")?;
    let pairs = and_relconst(&and(r, &others)?, &Relconst::not_equal(distinct, "other"))?;

    project(&pairs, keep)
}

/// The tuples of `r`, which has a `declaration` attribute, declared in the file being checked,
/// joined with where they are declared.
fn in_checked(r: &Relation, f: &Facts) -> Result<Relation, Error> {
    let checked = and(&f.declarations, &constant("file", f.checked))?;

    and(r, &checked)
}

/// `r` with only the attributes in `keep`.
fn project(r: &Relation, keep: &[&str]) -> Result<Relation, Error> {
    let others: Vec<Name> = r
        .layout()
        .iter()
        .filter(|attribute| !keep.contains(&&*attribute.name))
        .map(|attribute| attribute.name.clone())
        .collect();

    remove(r, &others)
}

fn rename_all(r: &Relation, renames: &[(&str, &str)]) -> Result<Relation, Error> {
    let mut result = r.clone();
    for (from, to) in renames {
        result = rename(&result, from, to)?;
    }

    Ok(result)
}

/// The relation with a single attribute and a single tuple. ◄AND► with it restricts to the
/// tuples where `attribute` has `value`.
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
