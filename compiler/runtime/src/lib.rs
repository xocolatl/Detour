//! The runtime every compiled Detour program links with.
//!
//! The compiler turns a program into Rust that calls into this crate: for the operators the
//! prelude declares without a body, and for the entry point that starts the program. The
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

/// Runs a program, given its `main` procedure, and returns the status the process should end
/// with. The generated `main` function of every program is just a call to this.
pub fn run(main: impl FnOnce()) -> ExitCode {
    main();

    // Everything written so far must reach its destination before the program ends, and a
    // failure to deliver it is an error like any other.
    if let Err(error) = io::stdout().flush() {
        fail(&format!("couldn't write to standard output: {error}"));
    }

    ExitCode::SUCCESS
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
    fn a_line_ends_with_a_line_break() {
        let mut out = Vec::new();
        write_line(&mut out, "Hello, world!").unwrap();
        assert_eq!(out, b"Hello, world!\n");
    }
}
