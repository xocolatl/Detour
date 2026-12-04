//! Runs small programs against the runtime, each in a process of its own, since a program's
//! outcome is its output and its exit status.
//!
//! Each test runs this very test executable again as the program, selecting itself by name and
//! marking the child process with an environment variable. The child runs the program and
//! exits; the parent checks what it wrote and how it ended.

use std::env;
use std::process::{self, Command, Output};

use detour_runtime::{Text, fail, run, writeln};

const CHILD: &str = "DETOUR_RUNTIME_TEST_PROGRAM";

/// In the parent, runs `test` again as a child process and returns its output. In the child,
/// runs `program` under the runtime and exits with the status it returns.
fn as_program(test: &str, program: impl FnOnce()) -> Output {
    if env::var_os(CHILD).is_some() {
        let status = run(program);
        process::exit(if status == process::ExitCode::SUCCESS {
            0
        } else {
            1
        });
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
    let output = as_program("hello_world", || {
        writeln(&Text::literal("Hello, world!"));
    });

    assert!(output.status.success());
    assert!(stdout(&output).contains("Hello, world!\n"));
}

#[test]
fn an_error_halts_the_program() {
    let output = as_program("an_error_halts_the_program", || {
        writeln(&Text::literal("before"));
        fail("something went wrong");
    });

    assert_eq!(output.status.code(), Some(1));
    assert!(stdout(&output).contains("before\n"));
    assert!(stderr(&output).contains("error: something went wrong\n"));
}
