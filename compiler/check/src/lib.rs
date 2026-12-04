//! Checking a program against the prelude and against itself.
//!
//! The checker is relational. It gathers what the syntax trees of the prelude and the program
//! say into relations of facts, one relation per kind of fact (see [`facts`]). Each rule is
//! then a relational expression over those facts whose result is the set of violations of the
//! rule (see [`rules`]): a call to an unknown procedure, for example, is a call ◄AND► the
//! complement of the procedure names. Only turning violations into messages is plain Rust.
//!
//! The checker works on whatever the parser managed to build, so a program with syntax errors
//! is still checked as far as it goes, and its diagnostics come back together with the
//! parser's, in source order.

mod facts;
mod rules;

use detour_syntax::parser::{Diagnostic, parse};

use crate::facts::Facts;

/// The prelude: the declarations every program can use without declaring them.
pub const PRELUDE: &str = include_str!("../../prelude/prelude.detour");

/// Every problem in `program`, from the parser and the checker, in source order.
pub fn check(program: &str) -> Vec<Diagnostic> {
    let parsed = parse(program);
    let prelude = parse(PRELUDE);
    debug_assert!(
        prelude.diagnostics.is_empty(),
        "the prelude doesn't parse: {:?}",
        prelude.diagnostics
    );

    // A relational operation can only fail here if the checker itself is wrong, since every
    // relation it works on is one it built. Such a failure is reported rather than allowed to
    // bring down the editor.
    let mut diagnostics = parsed.diagnostics;
    match Facts::gather(&prelude.file, &parsed.file).and_then(|facts| rules::violations(&facts)) {
        Ok(violations) => diagnostics.extend(violations),
        Err(error) => diagnostics.push(Diagnostic {
            span: 0..0,
            message: format!("internal error in the checker: {error}"),
        }),
    }

    diagnostics.sort_by(|a, b| {
        (a.span.start, a.span.end, &a.message).cmp(&(b.span.start, b.span.end, &b.message))
    });
    diagnostics.dedup();

    diagnostics
}
