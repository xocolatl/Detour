//! Runs small programs against the runtime, each in a process of its own, since a program's
//! outcome is its output and its exit status.
//!
//! Each test runs this very test executable again as the program, selecting itself by name and
//! marking the child process with an environment variable. The child runs the program and
//! exits; the parent checks what it wrote and how it ended.

use std::env;
use std::process::{self, Command, ExitCode, Output};

use detour_runtime::{
    Integer, Supplied, Text, add, divide, fail, modulo, negate, run, subtract, write_line,
};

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
    let output = as_program("hello_world", |supplied| {
        write_line(supplied.output, &Text::literal("Hello, world!"));
    });

    assert!(output.status.success());
    assert!(stdout(&output).contains("Hello, world!\n"));
}

#[test]
fn an_error_halts_the_program() {
    let output = as_program("an_error_halts_the_program", |supplied| {
        write_line(supplied.output, &Text::literal("before"));
        fail("something went wrong");
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stdout(&output).contains("before\n"));
    assert!(stderr(&output).contains("error: something went wrong\n"));
}

#[test]
fn the_program_sets_its_exit_code() {
    let output = as_program("the_program_sets_its_exit_code", |supplied| {
        assert_eq!(supplied.exit_code, Integer::from(0));
        supplied.exit_code = Integer::from(3);
    });

    assert_eq!(output.status.code(), Some(3));
}

#[test]
fn a_negative_exit_code_is_an_error() {
    let output = as_program("a_negative_exit_code_is_an_error", |supplied| {
        supplied.exit_code = Integer::from(-1);
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: `exit_code` must be from 0 to 255, but is -1\n"));
}

#[test]
fn an_exit_code_above_255_is_an_error() {
    let output = as_program("an_exit_code_above_255_is_an_error", |supplied| {
        supplied.exit_code = Integer::from(256);
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: `exit_code` must be from 0 to 255, but is 256\n"));
}

#[test]
fn integers_go_past_a_machine_word_and_back() {
    // `i64::MAX + 10 - i64::MAX`, `-i64::MIN + i64::MIN`, and `i64::MIN div -1 + i64::MIN` all
    // pass through Integers too large for an i64 on their way to small results.
    let output = as_program("integers_go_past_a_machine_word_and_back", |supplied| {
        let (max, min) = (Integer::from(i64::MAX), Integer::from(i64::MIN));
        let ten = subtract(&add(&max, &Integer::from(10)), &max);
        let zero = add(&negate(&min), &min);
        let also_zero = add(&divide(&min, &Integer::from(-1)), &min);
        supplied.exit_code = add(&ten, &add(&zero, &also_zero));
    });

    assert_eq!(output.status.code(), Some(10), "{}", stderr(&output));
}

#[test]
fn an_exit_code_past_a_machine_word_is_an_error() {
    let output = as_program("an_exit_code_past_a_machine_word_is_an_error", |supplied| {
        supplied.exit_code = add(&Integer::from(i64::MAX), &Integer::from(1));
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(
        stderr(&output)
            .contains("error: `exit_code` must be from 0 to 255, but is 9223372036854775808\n")
    );
}

#[test]
fn division_by_zero_is_an_error() {
    let output = as_program("division_by_zero_is_an_error", |supplied| {
        supplied.exit_code = modulo(&Integer::from(1), &Integer::from(0));
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).contains("error: division by zero\n"));
}
