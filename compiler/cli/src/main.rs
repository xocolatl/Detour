//! The `detour` command: checks, builds, and runs Detour programs.
//!
//! ```text
//! detour check <file>                         report the program's problems
//! detour build [--release] [-o <out>] <file>  build an executable, next to the source by default
//! detour run [--release] <file>               build the program and run it
//! ```
//!
//! Building checks the program, generates a Rust crate for it (see `detour-codegen`) in a cache
//! directory, and builds that crate with Cargo, whose output is shown only if the build fails.
//! Every program shares one Cargo target directory in the cache, so the runtime is compiled once
//! per build profile rather than once per program. Builds are debug builds unless `--release` asks
//! for an optimized one.
//!
//! The cache is `$DETOUR_CACHE` if it is set, and otherwise the user's cache directory:
//! `$XDG_CACHE_HOME/detour`, or `~/Library/Caches/detour` on macOS, or `~/.cache/detour`.
//!
//! The exit status is 0 on success, 1 when the program has problems, and 2 when the command
//! can't do what was asked, such as reading the file or running Cargo. `detour run` exits with
//! the program's own status.

use std::collections::hash_map::DefaultHasher;
use std::env;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use detour_check::{PRELUDE, check, check_prelude};
use detour_codegen::generate;

/// Where the runtime's sources are, for the generated crates to depend on.
const RUNTIME: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../runtime");

const USAGE: &str = "usage: detour check <file>
       detour build [--release] [-o <out>] <file>
       detour run [--release] <file>";

/// Why the command failed: the program has problems, or the command couldn't do its job.
enum Failure {
    Problems,
    Command(String),
}

impl From<String> for Failure {
    fn from(message: String) -> Self {
        Failure::Command(message)
    }
}

fn main() -> ExitCode {
    match run(env::args().skip(1).collect()) {
        Ok(status) => status,
        Err(Failure::Problems) => ExitCode::from(1),
        Err(Failure::Command(message)) => {
            eprintln!("detour: {message}");
            ExitCode::from(2)
        }
    }
}

/// The options shared by the commands.
struct Options {
    release: bool,
    output: Option<PathBuf>,
    file: PathBuf,
}

fn run(args: Vec<String>) -> Result<ExitCode, Failure> {
    let Some((command, rest)) = args.split_first() else {
        return Err(USAGE.to_owned().into());
    };
    let options = options(rest)?;

    match command.as_str() {
        "check" if !options.release && options.output.is_none() => {
            checked_source(&options.file)?;
            Ok(ExitCode::SUCCESS)
        }
        "build" => {
            let executable = build(&options)?;
            let output = match options.output {
                Some(output) => output,
                None => options.file.with_extension(""),
            };
            fs::copy(&executable, &output)
                .map_err(|e| format!("couldn't write {}: {e}", output.display()))?;
            Ok(ExitCode::SUCCESS)
        }
        "run" if options.output.is_none() => {
            let executable = build(&options)?;
            let status = Command::new(&executable)
                .status()
                .map_err(|e| format!("couldn't run {}: {e}", executable.display()))?;
            let code = status.code().unwrap_or(1);
            Ok(ExitCode::from(u8::try_from(code).unwrap_or(1)))
        }
        _ => Err(USAGE.to_owned().into()),
    }
}

fn options(args: &[String]) -> Result<Options, String> {
    let mut release = false;
    let mut output = None;
    let mut file = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--release" => release = true,
            "-o" => match args.next() {
                Some(path) => output = Some(PathBuf::from(path)),
                None => return Err(USAGE.to_owned()),
            },
            _ if file.is_none() && !arg.starts_with('-') => file = Some(PathBuf::from(arg)),
            _ => return Err(USAGE.to_owned()),
        }
    }

    match file {
        Some(file) => Ok(Options {
            release,
            output,
            file,
        }),
        None => Err(USAGE.to_owned()),
    }
}

/// Reads and checks the program, reporting its problems on standard error. Returns the source
/// and the checker's results if there are none.
fn checked_source(file: &Path) -> Result<(String, detour_check::Checked), Failure> {
    let source =
        fs::read_to_string(file).map_err(|e| format!("couldn't read {}: {e}", file.display()))?;
    let checked = check(&source);
    if checked.diagnostics.is_empty() {
        return Ok((source, checked));
    }

    for diagnostic in &checked.diagnostics {
        let (line, column) = line_and_column(&source, diagnostic.span.start);
        eprintln!(
            "{}:{line}:{column}: error: {}",
            file.display(),
            diagnostic.message
        );
    }

    Err(Failure::Problems)
}

/// The line and column, both counting from 1, of a byte position in `source`. Columns count
/// characters.
fn line_and_column(source: &str, position: usize) -> (usize, usize) {
    let before = &source[..position];
    let line = before.matches('\n').count() + 1;
    let line_start = before.rfind('\n').map_or(0, |at| at + 1);
    let column = source[line_start..position].chars().count() + 1;

    (line, column)
}

/// Builds the program and returns the path of its executable in the cache.
fn build(options: &Options) -> Result<PathBuf, Failure> {
    let (_, checked) = checked_source(&options.file)?;
    let file = fs::canonicalize(&options.file)
        .map_err(|e| format!("couldn't find {}: {e}", options.file.display()))?;
    let name = file
        .file_name()
        .map_or_else(|| "program".into(), |name| name.to_string_lossy());

    let main = generate(&checked, &check_prelude(PRELUDE), &name).map_err(|e| e.to_string())?;

    // Each program gets a crate of its own in the cache, named after the source file and a hash
    // of where it is, so that programs with the same name in different places don't collide.
    let cache = cache_directory()?;
    let package = package_name(&file);
    let crate_directory = cache.join("programs").join(&package);
    let runtime = fs::canonicalize(RUNTIME)
        .map_err(|e| format!("couldn't find the runtime at {RUNTIME}: {e}"))?;
    write_if_changed(
        &crate_directory.join("Cargo.toml"),
        &manifest(&package, &name, &runtime),
    )?;
    write_if_changed(&crate_directory.join("src").join("main.rs"), &main)?;

    let target = cache.join("target");
    let mut cargo = Command::new(env::var("CARGO").unwrap_or_else(|_| "cargo".to_owned()));
    cargo
        .arg("build")
        .arg("--quiet")
        .arg("--manifest-path")
        .arg(crate_directory.join("Cargo.toml"))
        .env("CARGO_TARGET_DIR", &target);
    if options.release {
        cargo.arg("--release");
    }
    // The generated crate is the compiler's own business, so what Cargo and the Rust compiler
    // have to say about it is shown only if it doesn't build, which is a bug in the compiler.
    let built = cargo
        .output()
        .map_err(|e| format!("couldn't run Cargo: {e}"))?;
    if !built.status.success() {
        return Err(format!(
            "the generated Rust didn't build, which is a bug in the compiler; it is in {}\n{}",
            crate_directory.display(),
            String::from_utf8_lossy(&built.stderr).trim_end()
        )
        .into());
    }

    let profile = if options.release { "release" } else { "debug" };
    Ok(target
        .join(profile)
        .join(format!("{package}{}", env::consts::EXE_SUFFIX)))
}

/// The cache directory, as described at the top of this file.
fn cache_directory() -> Result<PathBuf, String> {
    if let Some(cache) = env::var_os("DETOUR_CACHE") {
        return Ok(PathBuf::from(cache));
    }
    if let Some(cache) = env::var_os("XDG_CACHE_HOME") {
        return Ok(PathBuf::from(cache).join("detour"));
    }
    let Some(home) = env::var_os("HOME") else {
        return Err("set DETOUR_CACHE to say where to keep builds".to_owned());
    };
    let home = PathBuf::from(home);
    if cfg!(target_os = "macos") {
        Ok(home.join("Library").join("Caches").join("detour"))
    } else {
        Ok(home.join(".cache").join("detour"))
    }
}

/// The name of the program's crate: the source file's name, made into a valid package name,
/// and a hash of its full path.
fn package_name(file: &Path) -> String {
    let stem = file
        .file_stem()
        .map(|stem| stem.to_string_lossy().to_lowercase())
        .unwrap_or_default();
    let mut name: String = stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    if !name.starts_with(|c: char| c.is_ascii_alphabetic()) {
        name.insert_str(0, "program_");
    }

    let mut hasher = DefaultHasher::new();
    file.hash(&mut hasher);
    format!("{name}_{:016x}", hasher.finish())
}

/// The generated crate's manifest.
fn manifest(package: &str, source: &str, runtime: &Path) -> String {
    format!(
        "# Generated by the Detour compiler from {source}. Don't edit it.

[package]
name = {package:?}
version = \"0.0.0\"
edition = \"2024\"
publish = false

[dependencies]
detour-runtime = {{ path = {runtime:?} }}

# A release build is optimized as far as it goes, with the runtime inlined into the program.
[profile.release]
opt-level = 3
lto = \"fat\"
codegen-units = 1

# The crate stands alone, whatever workspace the cache might be inside.
[workspace]
",
        runtime = runtime.display().to_string()
    )
}

/// Writes `contents` to `path` unless it already holds exactly that, so that Cargo doesn't
/// rebuild a program that hasn't changed.
fn write_if_changed(path: &Path, contents: &str) -> Result<(), String> {
    if fs::read_to_string(path).is_ok_and(|existing| existing == contents) {
        return Ok(());
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("couldn't create {}: {e}", parent.display()))?;
    }

    fs::write(path, contents).map_err(|e| format!("couldn't write {}: {e}", path.display()))
}
