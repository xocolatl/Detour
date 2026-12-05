//! Runs small programs against the runtime, each in a process of its own, since a program's
//! outcome is its output and its exit status.
//!
//! Each test runs this very test executable again as the program, selecting itself by name and
//! marking the child process with an environment variable. The child runs the program and
//! exits; the parent checks what it wrote and how it ended.

use std::env;
use std::process::{self, Command, ExitCode, Output};

use detour_runtime::{Supplied, Text, add, divide, fail, modulo, negate, run, writeln};

const CHILD: &str = "DETOUR_RUNTIME_TEST_PROGRAM";

/// In the parent, runs `test` again as a child process and returns its output. In the child,
/// runs `program` under the runtime and ends the process with the status it returns.
fn as_program(test: &str, program: impl FnOnce(&mut Supplied)) -> Output {
    if env::var_os(CHILD).is_some() {
        // The test harness would end the process with its own status, so the child ends it
        // itself. An `ExitCode` can't be looked inside, only compared, so it finds out which
        // status it has that way.
        let status = run(program);
        let code = (0..=u8::MAX).find(|&code| status == ExitCode::from(code));
        process::exit(code.map_or(1, i32::from));
    }

    Command::new(env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env(CHILD, "1")
        .output()
        .unwrap()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn hello_world() {
    let output = as_program("hello_world", |_| {
        writeln(&Text::literal("Hello, world!"));
    });

    assert!(output.status.success());
    assert!(stdout(&output).contains("Hello, world!\n"));
}

#[test]
fn an_error_halts_the_program() {
    let output = as_program("an_error_halts_the_program", |_| {
        writeln(&Text::literal("before"));
        fail("something went wrong");
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stdout(&output).contains("before\n"));
    assert!(stderr(&output).contains("error: something went wrong\n"));
}

#[test]
fn the_program_sets_its_exit_code() {
    let output = as_program("the_program_sets_its_exit_code", |supplied| {
        assert_eq!(supplied.exit_code, 0);
        supplied.exit_code = 3;
    });

    assert_eq!(output.status.code(), Some(3));
}

#[test]
fn a_negative_exit_code_is_an_error() {
    let output = as_program("a_negative_exit_code_is_an_error", |supplied| {
        supplied.exit_code = -1;
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: `exit_code` must be from 0 to 255, but is -1\n"));
}

#[test]
fn an_exit_code_above_255_is_an_error() {
    let output = as_program("an_exit_code_above_255_is_an_error", |supplied| {
        supplied.exit_code = 256;
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: `exit_code` must be from 0 to 255, but is 256\n"));
}

#[test]
fn integer_overflow_is_an_error() {
    let output = as_program("integer_overflow_is_an_error", |supplied| {
        supplied.exit_code = add(i64::MAX, 1);
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: the result is too large for an Integer\n"));
}

#[test]
fn negating_the_smallest_integer_overflows() {
    let output = as_program("negating_the_smallest_integer_overflows", |supplied| {
        supplied.exit_code = negate(i64::MIN);
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: the result is too large for an Integer\n"));
}

#[test]
fn dividing_the_smallest_integer_by_minus_one_overflows() {
    let output = as_program(
        "dividing_the_smallest_integer_by_minus_one_overflows",
        |supplied| supplied.exit_code = divide(i64::MIN, -1),
    );

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: the result is too large for an Integer\n"));
}

#[test]
fn division_by_zero_is_an_error() {
    let output = as_program("division_by_zero_is_an_error", |supplied| {
        supplied.exit_code = modulo(1, 0);
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: division by zero\n"));
}
