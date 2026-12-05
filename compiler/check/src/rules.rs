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
//! - every call names a procedure, and its arguments fit exactly one of the procedures with that
//!   name;
//! - only a variable that may be changed is passed as `var` or `out`, and no variable is passed
//!   that way twice in one call;
//! - only a variable that may be changed is assigned, and only a value of its type, which rules
//!   out constants and `const` parameters;
//! - a variable has a value before it is read, and an `out` parameter has one before its
//!   procedure returns or the program ends;
//! - every operator calls a function that is declared, and every operand has a type its
//!   operator takes;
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

use detour_algebra::{Attribute, Error, Operator, Relation, Relconst, Tuple, Type, Value};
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
    /// `{start, end, type}`, as described for [`crate::Checked::types`].
    pub types: Relation,
    /// `{start, end, file, function}`, as described for [`crate::Checked::functions`].
    pub functions: Relation,
}

pub(crate) fn apply(f: &Facts) -> Result<Outcome, Error> {
    let mut found = Vec::new();
    let catalog = Catalog::new(f)?;
    let v = Variables::work_out(f, &catalog)?;
    builtins(f, &mut found)?;
    types(f, &mut found)?;
    parameters(f, &mut found)?;
    program(f, &mut found)?;
    literals(f, &mut found)?;
    operations(f, &v, &catalog, &mut found)?;
    conditionals(f, &v, &mut found)?;
    scope(f, &v, &mut found)?;
    locals(f, &v, &mut found)?;
    assignments(f, &v, &mut found)?;
    definite_assignment(f, &v, &mut found)?;
    let (calls, arguments) = calls(f, &v, &mut found)?;

    // The stages after checking find local variables and expressions in the syntax trees by
    // where they start.
    let locals = f
        .locals
        .project(&["declaration"])?
        .and(&v.types)?
        .and(&f.declarations.project(&["declaration", "start"])?)?
        .project(&["start", "type"])?
        .rename("start", "local")?;
    let moves = moves(f, &v)?
        .and(&f.expression_spans.project(&["expression", "start"])?)?
        .project(&["start"])?
        .rename("start", "expression")?;

    let types = v
        .expression_types
        .and(&f.expression_spans)?
        .project(&["start", "end", "type"])?;

    // The function each operation calls is the overload its operands fit, which is the routine
    // its signature is numbered as. The language's own operators call none.
    let functions = fitting(f, &catalog, &v.expression_types)?
        .and(&f.operations.and(&f.symbols)?.project(&["expression"])?)?
        .rename("signature", "declaration")?
        .and(&f.declarations.project(&["declaration", "file", "start"])?)?
        .rename("start", "function")?
        .and(&f.expression_spans)?
        .project(&["start", "end", "file", "function"])?;

    Ok(Outcome {
        diagnostics: found,
        calls,
        arguments,
        locals,
        moves,
        types,
        functions,
    })
}

/// Built-ins declared in the program. Only the prelude declares built-ins, since nothing would
/// implement one that a program declared.
fn builtins(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    if f.checked == PRELUDE {
        return Ok(());
    }

    let operators = in_checked(
        &f.operators
            .project(&["routine", "name"])?
            .rename("routine", "declaration")?,
        f,
    )?;
    let bodiless = operators.and_not(&f.bodies.rename("routine", "declaration")?)?;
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
    let unknown = f.type_uses.and_not(&f.types.project(&["type"])?)?;
    report(found, &unknown.and(&f.use_spans)?, |row| {
        format!("there is no type named `{}`", row.text("type"))
    });

    // Two declarations of one name, reported where the program makes them.
    let duplicates = f
        .types
        .and(&f.types.rename("declaration", "other")?)?
        .and_relconst(&Relconst::not_equal("declaration", "other"))?
        .project(&["type", "declaration"])?;
    report(found, &in_checked(&duplicates, f)?, |row| {
        format!("there is more than one type named `{}`", row.text("type"))
    });

    Ok(())
}

/// Headings that name two parameters alike, and functions with parameters they could change.
fn parameters(f: &Facts, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let parameters = f
        .parameters
        .project(&["routine", "parameter", "declaration"])?;
    let duplicates = parameters
        .and(&parameters.rename("declaration", "other")?)?
        .and_relconst(&Relconst::not_equal("declaration", "other"))?
        .project(&["parameter", "declaration"])?;
    report(found, &in_checked(&duplicates, f)?, |row| {
        format!(
            "this heading already has a parameter named `{}`",
            row.text("parameter")
        )
    });

    // A function sees its parameters only as values; changing them is for procedures.
    let functions = f
        .operators
        .and(&constant("kind", "function"))?
        .project(&["routine"])?;
    let changeable = f
        .parameters
        .and_not(&constant("mode", "const"))?
        .and(&functions)?;
    report(found, &in_checked(&changeable, f)?, |row| {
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
    let declared = in_checked(&f.programs.rename("routine", "declaration")?, f)?;
    let ours = declared.project(&["declaration"])?;
    let several = more_than_one(&ours, "declaration", &["declaration"])?;
    report(found, &several.and(&f.declarations)?, |_| {
        "there is more than one `program`".to_owned()
    });

    let bodies = f.bodies.rename("routine", "declaration")?;
    if f.checked == PRELUDE {
        report(found, &declared.and(&bodies)?, |_| {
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

    report(found, &declared.and_not(&bodies)?, |_| {
        "this `program` has no body; only the prelude declares `program` without one".to_owned()
    });

    // What the program asks for, against what the prelude's `program` supplies.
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

    let unknown = asked.and_not(&supplied.project(&["parameter"])?)?;
    report(found, &in_checked(&unknown, f)?, |row| {
        format!("the runtime doesn't supply `{}`", row.text("parameter"))
    });

    let matched = asked.and(&supplied)?;
    let wrong_type = matched.and_relconst(&Relconst::not_equal("type", "supplied_type"))?;
    report(found, &in_checked(&wrong_type, f)?, |row| {
        format!(
            "the runtime supplies `{}` as `{}`, not `{}`",
            row.text("parameter"),
            row.text("supplied_type"),
            row.text("type")
        )
    });
    let wrong_mode = matched.and_relconst(&Relconst::not_equal("mode", "supplied_mode"))?;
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
    let too_large = f
        .integer_literals
        .and_not(&f.integer_values.project(&["expression"])?)?;
    report(found, &too_large.and(&f.expression_spans)?, |row| {
        format!(
            "`{}` is too large for an Integer, whose largest value is {}",
            row.text("digits"),
            i64::MAX
        )
    });

    let too_close = f.approximate_underflows.and(&f.approximate_literals)?;
    report(found, &too_close.and(&f.expression_spans)?, |row| {
        format!(
            "`{}` is too close to zero for an Approximate, whose smallest positive value is {:e}",
            row.text("digits"),
            f64::from_bits(1)
        )
    });
    let too_large = f
        .approximate_literals
        .and_not(&f.approximate_values.project(&["expression"])?)?
        .and_not(&f.approximate_underflows)?;
    report(found, &too_large.and(&f.expression_spans)?, |row| {
        format!(
            "`{}` is too large for an Approximate, whose largest value is {:e}",
            row.text("digits"),
            f64::MAX
        )
    });

    Ok(())
}

/// Operators that call functions nothing declares, and operands of types their operator doesn't
/// take.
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

    let roles = &catalog.roles;
    let overloaded = &catalog.overloaded;
    let operand_types = f
        .operands
        .and(&v.expression_types.rename("expression", "operand")?)?;

    let wrong_type = operand_types
        .and(&f.operations)?
        .and(&roles.and_not(overloaded)?.rename("type", "operand_type")?)?
        .and_relconst(&Relconst::not_equal("type", "operand_type"))?
        .project(&["operand", "operator", "operand_type", "type"])?
        .rename("operand", "expression")?;
    report(found, &wrong_type.and(&f.expression_spans)?, |row| {
        format!(
            "`{}` takes `{}`, but this operand is `{}`",
            row.text("operator"),
            row.text("operand_type"),
            row.text("type")
        )
    });

    // The operations of overloaded operators whose operands fit none of the signatures.
    let fits = fitting(f, catalog, &v.expression_types)?.project(&["expression"])?;
    let unfit = f.operations.and(overloaded)?.and_not(&fits)?;

    // Each is described by the types of its operands.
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

/// Conditions, of `if` expressions, `if` statements, and loops, must be Booleans, and an `if`
/// expression's branches must have the same type, which is the type of the expression.
fn conditionals(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    let not_boolean = f
        .conditionals
        .project(&["condition"])?
        .or(&f
            .conditions
            .project(&["expression"])?
            .rename("expression", "condition")?)?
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

    let unbound = f.references.and_not(&v.bound.project(&["expression"])?)?;
    report(found, &unbound.and(&f.expression_spans)?, message);

    let unassignable = f
        .assignments
        .project(&["assignment", "target"])?
        .rename("target", "variable")?
        .and_not(&v.assigned.project(&["assignment"])?)?;
    report(found, &unassignable.and(&f.assignment_spans)?, message);

    Ok(())
}

/// Local variables and constants: none is named like a variable or constant already in scope
/// where it is declared, and a value a local variable is declared with has its declared type.
fn locals(f: &Facts, v: &Variables, found: &mut Vec<Diagnostic>) -> Result<(), Error> {
    // A local isn't in scope in its own declaration, so any declaration of its name in scope
    // there is another one.
    let named_alike = f
        .locals
        .project(&["declaration", "variable", "statement"])?
        .and(&v.visible.rename("declaration", "other")?)?
        .project(&["declaration", "variable"])?;
    report(found, &in_checked(&named_alike, f)?, |row| {
        format!("`{}` is already declared here", row.text("variable"))
    });

    let wrong_type = f
        .locals
        .project(&["declaration", "variable"])?
        .and(&f.local_types.rename("type", "variable_type")?)?
        .and(&f.initializers)?
        .and(&v.expression_types)?
        .and_relconst(&Relconst::not_equal("type", "variable_type"))?
        .project(&["expression", "variable", "variable_type", "type"])?;
    report(found, &wrong_type.and(&f.expression_spans)?, |row| {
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
    let targets = f
        .assignments
        .project(&["assignment", "target", "expression"])?
        .rename("target", "variable")?
        .and(&v.assigned)?
        .and(&v.types.rename("type", "variable_type")?)?;

    let unchangeable = targets.and(&constant("variable_mode", "const"))?;
    report(found, &unchangeable.and(&f.assignment_spans)?, |row| {
        format!(
            "`{}` can't be changed here, so it can't be assigned",
            row.text("variable")
        )
    });

    let wrong_type = targets
        .and(&v.expression_types)?
        .and_relconst(&Relconst::not_equal("type", "variable_type"))?
        .project(&["expression", "variable", "variable_type", "type"])?;
    report(found, &wrong_type.and(&f.expression_spans)?, |row| {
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
    let never = out_parameters
        .and(&f.exits)?
        .and(&lacking)?
        .project(&["routine", "variable", "declaration"])?
        .and(&f.declarations)?;
    let procedures = f
        .operators
        .project(&["routine", "name"])?
        .rename("name", "procedure")?;
    report(found, &never.and(&procedures)?, |row| {
        format!(
            "`{}` must be given a value before `{}` returns",
            row.text("variable"),
            row.text("procedure")
        )
    });
    report(found, &never.and(&f.programs)?, |row| {
        format!(
            "`{}` must be given a value before the program ends",
            row.text("variable")
        )
    });

    // A read where the variable may have no value.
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
    // The values of assignments and initial values are read by value, and so are the branches
    // of an `if` expression that is, however deeply the `if` expressions nest. Only one branch
    // runs, so reads in the two don't need each other's values.
    let values = f
        .assignments
        .project(&["expression"])?
        .or(&f.initializers.project(&["expression"])?)?;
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
    let needed_after = candidates
        .and(&f.flow.rename("from", "node")?)?
        .and(&needed.rename("node", "to")?)?
        .project(&["expression"])?;
    let replaced = candidates.and(&given)?.project(&["expression"])?;

    candidates
        .project(&["expression"])?
        .and_not(&needed_after.and_not(&replaced)?)
}

/// `{declaration, node}`: the variables whose values are needed when control reaches each node:
/// used there, as `uses` says, or needed at a node that follows it, unless it gives the variable
/// a new value, as `given` says. Worked out backwards along the flow in rounds, until a round
/// finds no more.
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

/// Calls: what they name, the variables their arguments use, and whether the arguments fit.
/// Returns the calls that resolved to exactly one procedure, and the parameter each of their
/// arguments goes to.
fn calls(
    f: &Facts,
    v: &Variables,
    found: &mut Vec<Diagnostic>,
) -> Result<(Relation, Relation), Error> {
    let procedures = f.operators.and(&constant("kind", "procedure"))?;
    let names = |kind: &str| -> Result<Relation, Error> {
        f.operators
            .and(&constant("kind", kind))?
            .project(&["name"])?
            .rename("name", "procedure")
    };
    let procedure_names = names("procedure")?;
    let function_names = names("function")?;
    let call_names = f.calls.project(&["call", "procedure"])?;

    // Calls to a name that no procedure has: either it names only functions, or nothing at all.
    let not_procedures = f.calls.and_not(&procedure_names)?;
    let to_functions = not_procedures.and(&function_names)?.and(&f.call_spans)?;
    report(found, &to_functions, |row| {
        format!(
            "`{}` is a function; `call` only works with procedures",
            row.text("procedure")
        )
    });
    let to_nothing = not_procedures
        .and_not(&function_names)?
        .and(&f.call_spans)?;
    report(found, &to_nothing, |row| {
        format!("there is no procedure named `{}`", row.text("procedure"))
    });

    // The type of each argument whose type is known, and the variable of each argument that
    // is one.
    let argument_calls = f.arguments.project(&["argument", "call"])?;
    let argument_expressions = f.arguments.project(&["argument", "expression"])?;
    let argument_types = argument_expressions
        .and(&v.expression_types)?
        .project(&["argument", "type"])?;
    let argument_variables = argument_expressions
        .and(&f.references)?
        .project(&["argument", "variable"])?;

    passing_to_be_changed(f, v, found)?;

    // Every argument tried against every procedure its call could mean.
    let pairs = call_names
        .and(
            &procedures
                .project(&["routine", "name"])?
                .rename_all(&[("routine", "candidate"), ("name", "procedure")])?,
        )?
        .project(&["call", "candidate"])?;
    let candidate_parameters = f
        .parameters
        .project(&["routine", "parameter", "type", "mode"])?
        .rename_all(&[
            ("routine", "candidate"),
            ("type", "parameter_type"),
            ("mode", "parameter_mode"),
        ])?;
    let parameter_names = candidate_parameters.project(&["candidate", "parameter"])?;
    let tried = argument_calls.and(&pairs)?;

    // A named argument goes to the parameter it names, if there is one.
    let named = tried.and(&f.named.rename("name", "parameter")?)?;
    let named_bound = named.and(&parameter_names)?;
    let named_unknown = named.and_not(&parameter_names)?;

    // An unnamed variable goes to the parameter named like it. Any other unnamed argument goes
    // to the only parameter of a one-parameter heading, if it is the call's only argument.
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

    let bindings = named_bound.or(&shorthand_bound.or(&positional_bound)?)?;

    // What can stop a heading from fitting a call.
    let missing = pairs.and(&parameter_names)?.and_not(&bindings.project(&[
        "call",
        "candidate",
        "parameter",
    ])?)?;
    let doubled = more_than_one(
        &bindings,
        "argument",
        &["argument", "call", "candidate", "parameter"],
    )?;
    let wrong_type = bindings
        .and(&candidate_parameters)?
        .and(&argument_types)?
        .and_relconst(&Relconst::not_equal("type", "parameter_type"))?;
    let wrong_mode = bindings
        .and(&candidate_parameters)?
        .and(&f.arguments.project(&["argument", "mode"])?)?
        .and_relconst(&Relconst::not_equal("mode", "parameter_mode"))?;

    let mut failed = named_unknown.project(&["call", "candidate"])?;
    for reason in [&unbound, &missing, &doubled, &wrong_type, &wrong_mode] {
        failed = failed.or(&reason.project(&["call", "candidate"])?)?;
    }
    let fits = pairs.and_not(&failed)?;

    // A call that nothing fits. With a single candidate, say exactly what is wrong; with
    // several, that none of them fit.
    let several_candidates = more_than_one(&pairs, "candidate", &["call"])?;
    let unfit = pairs
        .project(&["call"])?
        .and_not(&fits.project(&["call"])?)?;
    let explained = unfit.and_not(&several_candidates)?.and(&call_names)?;

    let at_argument = |reason: &Relation| -> Result<Relation, Error> {
        reason.and(&explained)?.and(&f.argument_spans)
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
        &missing.and(&explained)?.and(&f.call_spans)?,
        |row| {
            format!(
                "`{}` needs an argument for `{}`",
                row.text("procedure"),
                row.text("parameter")
            )
        },
    );

    let at_call = |calls: &Relation| -> Result<Relation, Error> {
        calls.and(&call_names)?.and(&f.call_spans)
    };
    report(found, &at_call(&unfit.and(&several_candidates)?)?, |row| {
        format!(
            "none of the `{}` procedures take these arguments",
            row.text("procedure")
        )
    });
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

    // The parameter each argument of a resolved call goes to, by where the argument starts.
    let parameters = bindings
        .and(&resolved)?
        .and(&f.argument_spans.project(&["argument", "start"])?)?
        .project(&["start", "parameter"])?
        .rename("start", "argument")?;

    Ok((located, parameters))
}

/// Arguments passed as `var` or `out`: they must be variables that may be changed, and no
/// variable may be passed that way twice in one call, since the order in which the changes
/// would be copied back is undefined.
fn passing_to_be_changed(
    f: &Facts,
    v: &Variables,
    found: &mut Vec<Diagnostic>,
) -> Result<(), Error> {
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

    let changed = passed.project(&["argument", "call", "variable"])?;
    let twice = more_than_one(&changed, "argument", &["argument", "variable"])?;
    report(found, &twice.and(&f.argument_spans)?, |row| {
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
    /// `{declaration, statement, variable}`: each variable in scope at each statement, by its
    /// declaration, with its name. A parameter is in scope throughout its routine, and a local
    /// variable or constant in the statements after its declaration in its block, and in
    /// everything those statements contain.
    visible: Relation,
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
    /// and the mode it can be used in: a parameter's mode, `"local"` for a local variable, or
    /// `"const"` for a local constant, which is read like a `const` parameter.
    types: Relation,
    /// `{expression, variable, declaration, type, variable_mode}`: every expression that names a
    /// variable whose type is known, with the variable's type and mode.
    referenced: Relation,
    /// `{expression, type}`: the type of every expression whose type is known.
    expression_types: Relation,
}

impl Variables {
    fn work_out(f: &Facts, catalog: &Catalog) -> Result<Variables, Error> {
        let owned = f
            .parameters
            .and(&constant("mode", "out"))?
            .project(&["declaration"])?
            .or(&f.locals.project(&["declaration"])?)?;

        // Scope: a parameter is in scope at every statement of its routine, and a local at
        // every statement with an ancestor after the local's declaration in the same block.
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

        // A name refers to the variable of that name in scope at the statement that uses it.
        let bound = f
            .references
            .and(&f.expressions.project(&["expression", "statement"])?)?
            .and(&visible)?
            .project(&["expression", "declaration"])?;
        let assigned = f
            .assignments
            .project(&["assignment", "target", "statement"])?
            .rename("target", "variable")?
            .and(&visible)?
            .project(&["assignment", "declaration"])?;

        // The types known without looking at variables are the literals'. An operation's is the
        // result of the signature its operands fit, which depends on their types.
        let mut values = f.literals.clone();

        // A local variable declared without a type has its value's: the type of a literal or
        // an operation, or the type of the variable it is a copy of. That variable may be a
        // copy in turn, so the closure of the copies leads from each such variable to one whose
        // type is known. An `if` expression has its branches' type when they agree, and an
        // operation the result type of the signature its operands fit; both depend on the types
        // of other expressions, which may be variables typed that way, so types are worked out
        // in rounds, until a round finds no more.
        let untyped = f
            .locals
            .project(&["declaration"])?
            .and(&f.initializers)?
            .and_not(&f.local_types.project(&["declaration"])?)?;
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
                .or(&from_values)?;
            let from_copies = copies
                .and(&known.rename("declaration", "source")?)?
                .project(&["declaration", "type"])?;
            let local_types = f.local_types.or(&from_values)?.or(&from_copies)?;

            let types = f
                .parameters
                .project(&["declaration", "type", "mode"])?
                .rename("mode", "variable_mode")?
                .or(&local_types
                    .and_not(&f.constants)?
                    .and(&constant("variable_mode", "local"))?)?
                .or(&local_types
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
            let more = values.or(&conditional_types)?.or(&operation_types(
                f,
                catalog,
                &expression_types,
            )?)?;

            if more == values {
                return Ok(Variables {
                    visible,
                    owned,
                    bound,
                    assigned,
                    types,
                    referenced,
                    expression_types,
                });
            }
            values = more;
        }
    }
    /// `{expression, declaration, node}`: every read of a variable, which is any use of it but
    /// as an `out` argument, with the statement that reads it.
    fn reads(&self, f: &Facts) -> Result<Relation, Error> {
        self.bound
            .and_not(&out_arguments(f)?)?
            .and(&f.expressions.project(&["expression", "statement"])?)?
            .rename("statement", "node")
    }

    /// `{declaration, node}`: the statements that give variables values, by `out` arguments, by
    /// assignments, and by the values local variables are declared with.
    fn given(&self, f: &Facts) -> Result<Relation, Error> {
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

        passed_out
            .or(&assigned)?
            .or(&initialized)?
            .rename("statement", "node")
    }
}

/// The operators, as the rules need them: each one's operand roles and result, with their types,
/// by the operator as it is written and its number of operands, as the facts identify an
/// operation's.
///
/// An operator that the table of symbols names is the function it calls, and each overload of
/// that function whose parameters are the operator's operands, `left` and `right` or
/// `operand`, is one of the operator's signatures, numbered as its routine is. The prelude
/// declares these functions. The operators the language has of its own, `not`, `and`, `or`,
/// and `implies`, come from the engine (see `detour_algebra::operators`), with their signatures
/// numbered from 0.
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
}

impl Catalog {
    fn new(f: &Facts) -> Result<Catalog, Error> {
        // Every overload of a function the table names might be a signature of its operator.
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
        let operands = operand_roles()?;
        let stray = parameters.and_not(&operands)?;
        let missing = candidates
            .and(&operands)?
            .and_not(&parameters.project(&["signature", "role"])?)?;
        let signatures = candidates
            .and_not(&stray.project(&["signature"])?)?
            .and_not(&missing.project(&["signature"])?)?;

        let (own_roles, own_results) = own_operators(&f.symbols)?;
        let roles = signatures
            .and(&parameters)?
            .project(&["operator", "arity", "signature", "role", "type"])?
            .or(&own_roles)?;
        let results = signatures
            .and(&f.results.rename("routine", "signature")?)?
            .project(&["operator", "arity", "signature", "type"])?
            .or(&own_results)?;
        let overloaded = more_than_one(
            &roles.project(&["operator", "arity", "signature"])?,
            "signature",
            &["operator", "arity"],
        )?;

        Ok(Catalog {
            roles,
            results,
            overloaded,
        })
    }
}

/// `{arity, role}`: the roles of an operator's operands, by how many it has.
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

/// The roles and results of the engine's operators that `symbols`, the table of symbols, doesn't
/// name, which are the operators the language has of its own, as [`Catalog`] has them.
fn own_operators(symbols: &Relation) -> Result<(Relation, Relation), Error> {
    let mut roles: Vec<Vec<Value>> = Vec::new();
    let mut results: Vec<Vec<Value>> = Vec::new();
    for operator in Operator::ALL {
        let symbol = Value::from(operator.symbol());
        let arity = Value::from(operator.arity() as i64);
        for (number, signature) in operator.signatures().iter().enumerate() {
            let number = Value::from(number as i64);
            let (operands, result) = signature.split_at(operator.arity());
            for (role, ty) in operator.roles().iter().zip(operands) {
                roles.push(vec![
                    symbol.clone(),
                    arity.clone(),
                    number.clone(),
                    Value::from(*role),
                    Value::from(ty.to_string()),
                ]);
            }

            // A comparison's result is whether its operands are in its relation, a Boolean.
            let result = result.first().map_or("Boolean".to_owned(), Type::to_string);
            results.push(vec![
                symbol.clone(),
                arity.clone(),
                number,
                Value::from(result),
            ]);
        }
    }

    let attributes = |heading: &[(&str, Type)]| -> Vec<Attribute> {
        heading
            .iter()
            .map(|&(name, ty)| Attribute::new(name, ty))
            .collect()
    };
    let named = symbols.project(&["operator", "arity"])?;
    let roles = Relation::new(
        attributes(&[
            ("operator", Type::Text),
            ("arity", Type::Integer),
            ("signature", Type::Integer),
            ("role", Type::Text),
            ("type", Type::Text),
        ]),
        roles,
    )?;
    let results = Relation::new(
        attributes(&[
            ("operator", Type::Text),
            ("arity", Type::Integer),
            ("signature", Type::Integer),
            ("type", Type::Text),
        ]),
        results,
    )?;

    Ok((roles.and_not(&named)?, results.and_not(&named)?))
}

/// `{expression, signature}`: the signature each operation is of. An operator with one
/// signature has only that one, whatever its operands, whose types are held to it one by one.
/// For an overloaded operator, it is the signature its operands fit, as far as their types are
/// known: one that matches at least one operand's type and is ruled out by none. The type of any
/// one role determines a signature, so there is at most one.
fn fitting(f: &Facts, catalog: &Catalog, types: &Relation) -> Result<Relation, Error> {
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
    let matched = tried
        .and_relconst(&Relconst::equal("type", "role_type"))?
        .project(&["expression", "signature"])?;
    let ruled_out = tried
        .and_relconst(&Relconst::not_equal("type", "role_type"))?
        .project(&["expression", "signature"])?;

    sole.or(&matched.and_not(&ruled_out)?)
}

/// `{expression, type}`: the type of each operation whose signature is known: that signature's
/// result.
fn operation_types(f: &Facts, catalog: &Catalog, types: &Relation) -> Result<Relation, Error> {
    fitting(f, catalog, types)?
        .and(&f.operations)?
        .and(&catalog.results)?
        .project(&["expression", "type"])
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
    f.arguments
        .and(&constant("mode", "out"))?
        .project(&["expression"])
}

// Relational helpers.

/// The tuples of `r` whose `distinct` attribute has more than one value for the same values of
/// the other attributes, projected onto `keep`. For example, with `distinct` being `argument`,
/// the calls that have more than one argument.
fn more_than_one(r: &Relation, distinct: &str, keep: &[&str]) -> Result<Relation, Error> {
    r.and(&r.rename(distinct, "other")?)?
        .and_relconst(&Relconst::not_equal(distinct, "other"))?
        .project(keep)
}

/// The tuples of `r`, which has a `declaration` attribute, declared in the file being checked,
/// joined with where they are declared.
fn in_checked(r: &Relation, f: &Facts) -> Result<Relation, Error> {
    r.and(&f.declarations.and(&constant("file", f.checked))?)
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

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use detour_syntax::ast::{BinaryOperator, UnaryOperator};
    use detour_syntax::parser::parse;

    use super::*;
    use crate::PRELUDE;

    /// Each operator's signatures, by the operator and its number of operands: the type of each
    /// operand role, in the order of the roles' names, and the type of the result.
    type Signatures = BTreeMap<(String, i64), BTreeSet<(Vec<(String, String)>, String)>>;

    /// The catalog of the real prelude.
    fn catalog() -> Catalog {
        let prelude = parse(PRELUDE).file;
        Catalog::new(&Facts::gather(&prelude, None).unwrap()).unwrap()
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
    /// accepts is what the program can do.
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
