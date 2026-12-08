//! What the tests that run the `detour` command share.
//!
//! They share one cache in Cargo's directory for test files, so the runtime is compiled only
//! once however many programs they build. Each test file compiles this module for itself and
//! uses only some of it, so the rest isn't reported as unused.

#![allow(dead_code)]

use std::ffi::OsStr;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

/// Runs the `detour` command with `args`.
pub fn detour(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_detour"))
        .args(args)
        .env("DETOUR_CACHE", scratch().join("cache"))
        .output()
        .unwrap()
}

/// Runs the `detour` command with `args`, with the environment variables `set` set and those
/// named in `unset` removed, which `detour run` passes on to the program it runs.
pub fn detour_with_environment(args: &[&str], set: &[(&str, &OsStr)], unset: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_detour"));
    command
        .args(args)
        .env("DETOUR_CACHE", scratch().join("cache"));
    for (name, value) in set {
        command.env(name, value);
    }
    for name in unset {
        command.env_remove(name);
    }
    command.output().unwrap()
}

/// Runs the `detour` command with `args`, with `input` as its standard input, which `detour run`
/// passes on to the program it runs.
pub fn detour_with_input(args: &[&str], input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_detour"))
        .args(args)
        .env("DETOUR_CACHE", scratch().join("cache"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

/// A directory for this test run's files.
pub fn scratch() -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("detour")
}

/// Writes `source` to a file named `name` in the scratch directory and returns its path.
pub fn program(name: &str, source: &str) -> String {
    let path = scratch().join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, source).unwrap();
    path.to_string_lossy().into_owned()
}

pub fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

pub fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}
