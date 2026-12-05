//! What the tests that run the `detour` command share.
//!
//! They share one cache in Cargo's directory for test files, so the runtime is compiled only
//! once however many programs they build.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

/// Runs the `detour` command with `args`.
pub fn detour(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_detour"))
        .args(args)
        .env("DETOUR_CACHE", scratch().join("cache"))
        .output()
        .unwrap()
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
