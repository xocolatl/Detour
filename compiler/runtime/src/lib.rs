//! The runtime every compiled Detour program links with.
//!
//! The compiler turns a program into Rust that calls into this crate: for the operators the
//! prelude declares without a body, and to start the program, handing it what the prelude's
//! `program` declaration says the runtime supplies (see [`run`]). The
//! values a program works with are the relational engine's own (see [`Text`]), so they move
//! between a program and its relations without being converted.
//!
//! A parameter the prelude declares as `const` is taken by reference, since the operator never
//! changes it: a call passes what it already has, and a literal costs nothing.
//!
//! Errors halt the program. Until rollback is designed, a runtime error writes a message to
//! standard error and ends the program with a failure status (see [`fail`]).

use std::io::{self, Write};
use std::process::{self, ExitCode};

pub use detour_algebra::Text;

/// What the runtime supplies to a program: one field for each attribute of the heading of the
/// prelude's `program` declaration. A program's own `program` takes whichever of them it asks
/// for, in the way the prelude declares them.
#[derive(Debug)]
pub struct Supplied {
    /// `var exit_code: Integer`: the status the process ends with.
    pub exit_code: i64,
}

/// Runs a program, given its `program` declaration as a function of what the runtime supplies,
/// and returns the status the process should end with. The generated `main` function of every
/// program is just a call to this.
pub fn run(program: impl FnOnce(&mut Supplied)) -> ExitCode {
    let mut supplied = Supplied { exit_code: 0 };
    program(&mut supplied);

    // Everything written so far must reach its destination before the program ends, and a
    // failure to deliver it is an error like any other.
    if let Err(error) = io::stdout().flush() {
        fail(&format!("couldn't write to standard output: {error}"));
    }

    // A process's exit status is a single byte. Integer is far wider, so a program can set an
    // exit code that can't be one; until it can be given a type of its own, that is an error
    // when the program ends.
    match u8::try_from(supplied.exit_code) {
        Ok(status) => ExitCode::from(status),
        Err(_) => fail(&format!(
            "`exit_code` must be from 0 to 255, but is {}",
            supplied.exit_code
        )),
    }
}

/// `procedure writeln{line: Text}`: writes `line` to standard output, followed by a line break.
pub fn writeln(line: &Text) {
    // Standard output is shared by the whole process. Holding its lock for both writes keeps
    // the line in one piece when several threads write at once: otherwise another thread's
    // output could land between the text and the line break. This has nothing to do with
    // transactions, which can't take back anything once it's written.
    let mut out = io::stdout().lock();
    if let Err(error) = write_line(&mut out, line) {
        fail(&format!("couldn't write to standard output: {error}"));
    }
}

// The operators on Integer and Text. Integer arithmetic is checked: a result that doesn't fit
// in an Integer, or a division by zero, is an error that halts the program, in every build.

/// Integer `+`.
#[inline]
pub fn add(left: i64, right: i64) -> i64 {
    left.checked_add(right).unwrap_or_else(|| overflow())
}

/// Integer `-`, with two operands.
#[inline]
pub fn subtract(left: i64, right: i64) -> i64 {
    left.checked_sub(right).unwrap_or_else(|| overflow())
}

/// Integer `-`, with one operand.
#[inline]
pub fn negate(operand: i64) -> i64 {
    operand.checked_neg().unwrap_or_else(|| overflow())
}

/// Integer `*`.
#[inline]
pub fn multiply(left: i64, right: i64) -> i64 {
    left.checked_mul(right).unwrap_or_else(|| overflow())
}

/// Integer `div`: the quotient, rounded down, so that `(a div b) * b + a mod b` is `a`.
#[inline]
pub fn divide(left: i64, right: i64) -> i64 {
    if right == 0 {
        division_by_zero();
    }

    // Rust's division rounds toward zero, which is one too high when the exact quotient is
    // negative and not whole.
    let quotient = left.checked_div(right).unwrap_or_else(|| overflow());
    if left % right != 0 && (left < 0) != (right < 0) {
        quotient - 1
    } else {
        quotient
    }
}

/// Integer `mod`: the remainder of `div`, which has the sign of `right` when it isn't zero.
#[inline]
pub fn modulo(left: i64, right: i64) -> i64 {
    if right == 0 {
        division_by_zero();
    }

    // The remainder can't overflow, though Rust's `%` would on `i64::MIN % -1`, whose
    // remainder is 0.
    let remainder = left.wrapping_rem(right);
    if remainder != 0 && (remainder < 0) != (right < 0) {
        remainder + right
    } else {
        remainder
    }
}

/// Text `||`: `left` followed by `right`.
pub fn concatenate(left: &Text, right: &Text) -> Text {
    let mut joined = String::with_capacity(left.len() + right.len());
    joined.push_str(left);
    joined.push_str(right);

    Text::from(joined)
}

fn overflow() -> ! {
    fail("the result is too large for an Integer")
}

fn division_by_zero() -> ! {
    fail("division by zero")
}

/// Writes `line` and a line break to `out`.
fn write_line(out: &mut impl Write, line: &str) -> io::Result<()> {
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
    fn division_rounds_down() {
        let cases = [
            (7, 2, 3, 1),
            (-7, 2, -4, 1),
            (7, -2, -4, -1),
            (-7, -2, 3, -1),
            (6, 3, 2, 0),
            (-6, 3, -2, 0),
            (i64::MIN, -2, 1 << 62, 0),
            (i64::MIN, 1, i64::MIN, 0),
        ];
        for (left, right, quotient, remainder) in cases {
            assert_eq!(divide(left, right), quotient, "{left} div {right}");
            assert_eq!(modulo(left, right), remainder, "{left} mod {right}");
            assert_eq!(quotient * right + remainder, left);
        }

        // The remainder of the one division that overflows is still defined.
        assert_eq!(modulo(i64::MIN, -1), 0);
    }

    #[test]
    fn concatenation_joins_texts() {
        let joined = concatenate(&Text::literal("Hello, "), &Text::from("world!".to_owned()));
        assert_eq!(joined.as_str(), "Hello, world!");
    }

    #[test]
    fn a_line_ends_with_a_line_break() {
        let mut out = Vec::new();
        write_line(&mut out, "Hello, world!").unwrap();
        assert_eq!(out, b"Hello, world!\n");
    }
}
