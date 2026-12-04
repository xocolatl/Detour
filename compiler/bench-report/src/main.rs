//! Turns benchmark results saved for a series of commits into a Markdown report.
//!
//! compiler/bench-commits benchmarks each commit with criterion, saving the results under a
//! baseline named after the commit, and appends a line describing the run to `commits.log` in
//! the results directory. This tool reads those results back and reports each benchmark's
//! median time at every commit, flagging the changes from one commit to the next.
//!
//! A change is flagged only when it passes two tests. The two runs' 95% confidence intervals
//! for the median must not overlap, which rules out the noise within each run. And the change
//! must be at least a threshold, 10% unless told otherwise, which rules out the drift between
//! separate runs: on an M1 Max, separate runs of unchanged code measured up to about 7% apart,
//! from machine load and from the compiler laying out unchanged code differently. Results are
//! comparable only when they come from the same machine and compiler, so the report lists both
//! for each commit and warns wherever they change.
//!
//! Usage: bench-report [--threshold <percent>] <results directory> <baseline>...
//!
//! The baselines are given in commit order, oldest first.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::env;
use std::ffi::OsStr;
use std::fmt::Write;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde_json::Value;

/// A benchmark's median time in one run, with its 95% confidence interval, in nanoseconds.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Estimate {
    median: f64,
    lower: f64,
    upper: f64,
}

/// What commits.log records about the run for one commit.
#[derive(Debug, Default)]
struct Run {
    date: String,
    rustc: String,
    cpu: String,
    subject: String,
}

/// A change between two runs that is larger than their noise, as a percentage of the earlier
/// median.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Change {
    Slower(f64),
    Faster(f64),
}

/// The smallest change flagged by default, in percent.
const DEFAULT_THRESHOLD: f64 = 10.0;

fn main() -> ExitCode {
    let usage = || {
        eprintln!("usage: bench-report [--threshold <percent>] <results directory> <baseline>...");
        ExitCode::from(2)
    };

    let mut args: Vec<String> = env::args().skip(1).collect();
    let mut threshold = DEFAULT_THRESHOLD;
    if args.first().is_some_and(|arg| arg == "--threshold") {
        match args.get(1).and_then(|value| value.parse().ok()) {
            Some(value) => threshold = value,
            None => return usage(),
        }
        args.drain(..2);
    }
    let [home, baselines @ ..] = args.as_slice() else {
        return usage();
    };
    if baselines.is_empty() {
        return usage();
    }

    match report(Path::new(home), baselines, threshold) {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("bench-report: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Reads the results saved under each baseline in `home` and renders the report, flagging
/// changes of at least `threshold` percent.
fn report(home: &Path, baselines: &[String], threshold: f64) -> io::Result<String> {
    let runs = read_runs(&home.join("commits.log"))?;
    let results = baselines
        .iter()
        .map(|baseline| read_baseline(home, baseline))
        .collect::<io::Result<Vec<_>>>()?;

    Ok(render(baselines, &runs, &results, threshold))
}

/// Reads commits.log, one tab-separated line per run: baseline, date, rustc version, CPU, and
/// commit subject. A missing log just means no run descriptions. When a commit was benchmarked
/// more than once, its last line wins.
fn read_runs(path: &Path) -> io::Result<HashMap<String, Run>> {
    let text = match fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(HashMap::new()),
        Err(error) => return Err(error),
    };

    Ok(text
        .lines()
        .filter_map(|line| {
            let mut fields = line.splitn(5, '\t');
            let baseline = fields.next()?.to_owned();
            let run = Run {
                date: fields.next()?.to_owned(),
                rustc: fields.next()?.to_owned(),
                cpu: fields.next()?.to_owned(),
                subject: fields.next()?.to_owned(),
            };
            Some((baseline, run))
        })
        .collect())
}

/// Reads every benchmark result saved under `baseline`, keyed by the benchmark's full id.
///
/// Criterion keeps each benchmark in a directory of its own, nested by group, function, and
/// input, and each saved run in a subdirectory named after its baseline. A run's directory
/// holds benchmark.json, which names the benchmark, and estimates.json, which holds the
/// statistics.
fn read_baseline(home: &Path, baseline: &str) -> io::Result<BTreeMap<String, Estimate>> {
    let mut results = BTreeMap::new();
    let mut pending = vec![home.to_path_buf()];
    while let Some(dir) = pending.pop() {
        let saved = dir.join(baseline);
        if saved.join("benchmark.json").is_file() {
            let (id, estimate) = read_run(&saved)?;
            results.insert(id, estimate);
        }

        // Look further down every directory except saved runs, which hold only files, and
        // criterion's HTML reports.
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            if path.is_dir()
                && !path.join("benchmark.json").is_file()
                && path.file_name() != Some(OsStr::new("report"))
            {
                pending.push(path);
            }
        }
    }

    Ok(results)
}

/// Reads one saved run: the benchmark's full id and its median time.
fn read_run(saved: &Path) -> io::Result<(String, Estimate)> {
    let malformed = || io::Error::other(format!("unexpected contents in {}", saved.display()));
    let benchmark = read_json(saved.join("benchmark.json"))?;
    let estimates = read_json(saved.join("estimates.json"))?;

    let id = benchmark["full_id"].as_str().ok_or_else(malformed)?;
    let median = &estimates["median"];
    let number = |value: &Value| value.as_f64().ok_or_else(malformed);
    let estimate = Estimate {
        median: number(&median["point_estimate"])?,
        lower: number(&median["confidence_interval"]["lower_bound"])?,
        upper: number(&median["confidence_interval"]["upper_bound"])?,
    };

    Ok((id.to_owned(), estimate))
}

fn read_json(path: PathBuf) -> io::Result<Value> {
    let bytes = fs::read(&path)?;
    serde_json::from_slice(&bytes)
        .map_err(|error| io::Error::other(format!("{}: {error}", path.display())))
}

/// How `after` differs from `before`, if the difference is more than noise: their confidence
/// intervals don't overlap, and the medians differ by at least `threshold` percent.
fn change(before: Estimate, after: Estimate, threshold: f64) -> Option<Change> {
    let percent = (after.median - before.median) / before.median * 100.0;
    if percent.abs() < threshold {
        None
    } else if after.lower > before.upper {
        Some(Change::Slower(percent))
    } else if after.upper < before.lower {
        Some(Change::Faster(percent))
    } else {
        None
    }
}

/// Renders the report: the commits, then the changes each one made, then every result.
///
/// `results` holds one map per baseline, in the same order as `baselines`. A benchmark that is
/// missing from a run, because it didn't exist yet or had been removed, shows as a dash.
fn render(
    baselines: &[String],
    runs: &HashMap<String, Run>,
    results: &[BTreeMap<String, Estimate>],
    threshold: f64,
) -> String {
    let no_run = Run::default();
    let run = |baseline: &str| runs.get(baseline).unwrap_or(&no_run);
    let ids: BTreeSet<&String> = results.iter().flat_map(|r| r.keys()).collect();
    let mut out = String::new();

    // The commits, with what each was measured on.
    let commits = if baselines.len() == 1 {
        "commit"
    } else {
        "commits"
    };
    writeln!(out, "# Benchmarks of {} {commits}\n", baselines.len()).unwrap();
    writeln!(out, "| Commit | Date | Subject | rustc | CPU |").unwrap();
    writeln!(out, "|---|---|---|---|---|").unwrap();
    for baseline in baselines {
        let r = run(baseline);
        writeln!(
            out,
            "| `{baseline}` | {} | {} | {} | {} |",
            r.date,
            r.subject.replace('|', "\\|"),
            r.rustc,
            r.cpu
        )
        .unwrap();
    }

    // What each commit changed relative to the one before it, regressions first and the
    // largest changes first within each kind.
    if baselines.len() > 1 {
        writeln!(out, "\n## Changes\n").unwrap();
        writeln!(
            out,
            "Changes are listed when they are at least {threshold}% and the confidence \
             intervals don't overlap. Smaller differences are within the drift between \
             separate runs, even of unchanged code."
        )
        .unwrap();
    }
    for i in 1..baselines.len() {
        let (before, after) = (run(&baselines[i - 1]), run(&baselines[i]));
        writeln!(out, "\n### `{}` {}\n", baselines[i], after.subject).unwrap();
        if before.rustc != after.rustc || before.cpu != after.cpu {
            writeln!(
                out,
                "> Measured with a different compiler or on a different machine from `{}`, so \
                 the changes below may not be caused by the code.\n",
                baselines[i - 1]
            )
            .unwrap();
        }

        let mut changes: Vec<(&String, Estimate, Estimate, Change)> = ids
            .iter()
            .filter_map(|&id| {
                let (a, b) = (*results[i - 1].get(id)?, *results[i].get(id)?);
                Some((id, a, b, change(a, b, threshold)?))
            })
            .collect();
        changes.sort_by(|x, y| {
            let key = |c: Change| match c {
                Change::Slower(p) => (0, -p),
                Change::Faster(p) => (1, p),
            };
            key(x.3).partial_cmp(&key(y.3)).unwrap()
        });

        if changes.is_empty() {
            writeln!(out, "No significant changes.").unwrap();
        }
        for (id, a, b, c) in changes {
            let word = match c {
                Change::Slower(_) => "slower",
                Change::Faster(_) => "faster",
            };
            writeln!(
                out,
                "- **{word}** `{id}`: {} → {} ({})",
                format_duration(a.median),
                format_duration(b.median),
                format_change(c)
            )
            .unwrap();
        }
    }

    // Every result, one row per benchmark and one column per commit.
    writeln!(out, "\n## All results\n").unwrap();
    write!(out, "| Benchmark |").unwrap();
    for baseline in baselines {
        write!(out, " `{baseline}` |").unwrap();
    }
    writeln!(out, "\n|---|{}", "---|".repeat(baselines.len())).unwrap();
    for id in ids {
        write!(out, "| `{id}` |").unwrap();
        for i in 0..baselines.len() {
            let cell = match results[i].get(id) {
                None => "—".to_owned(),
                Some(&b) => match i.checked_sub(1).and_then(|p| results[p].get(id)) {
                    Some(&a) => match change(a, b, threshold) {
                        Some(c) => format!("{} {}", format_duration(b.median), format_change(c)),
                        None => format_duration(b.median),
                    },
                    None => format_duration(b.median),
                },
            };
            write!(out, " {cell} |").unwrap();
        }
        writeln!(out).unwrap();
    }

    out
}

/// A time in nanoseconds, in the largest unit that keeps it at least 1, to three significant
/// figures.
fn format_duration(ns: f64) -> String {
    let (value, unit) = if ns < 1e3 {
        (ns, "ns")
    } else if ns < 1e6 {
        (ns / 1e3, "µs")
    } else if ns < 1e9 {
        (ns / 1e6, "ms")
    } else {
        (ns / 1e9, "s")
    };
    let decimals = if value >= 100.0 {
        0
    } else if value >= 10.0 {
        1
    } else {
        2
    };

    format!("{value:.decimals$} {unit}")
}

/// ▲ marks a slowdown and ▼ a speed-up, followed by the change as a percentage.
fn format_change(change: Change) -> String {
    match change {
        Change::Slower(percent) => format!("▲ {percent:+.1}%"),
        Change::Faster(percent) => format!("▼ {percent:+.1}%"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn estimate(median: f64, spread: f64) -> Estimate {
        Estimate {
            median,
            lower: median - spread,
            upper: median + spread,
        }
    }

    #[test]
    fn durations_use_three_significant_figures() {
        assert_eq!(format_duration(33.89), "33.9 ns");
        assert_eq!(format_duration(59_678.5), "59.7 µs");
        assert_eq!(format_duration(4_587_000.0), "4.59 ms");
        assert_eq!(format_duration(104_300_000.0), "104 ms");
        assert_eq!(format_duration(2_500_000_000.0), "2.50 s");
    }

    #[test]
    fn only_changes_beyond_the_noise_count() {
        // Overlapping intervals: no change, however different the medians look.
        assert_eq!(
            change(estimate(100.0, 10.0), estimate(115.0, 10.0), 10.0),
            None
        );

        // Separate intervals, but a change smaller than the threshold: within the drift
        // between runs.
        assert_eq!(
            change(estimate(100.0, 1.0), estimate(106.0, 1.0), 10.0),
            None
        );
        assert_eq!(
            change(estimate(100.0, 1.0), estimate(106.0, 1.0), 5.0),
            Some(Change::Slower(6.0))
        );

        assert_eq!(
            change(estimate(100.0, 1.0), estimate(150.0, 1.0), 10.0),
            Some(Change::Slower(50.0))
        );
        assert_eq!(
            change(estimate(100.0, 1.0), estimate(25.0, 1.0), 10.0),
            Some(Change::Faster(-75.0))
        );
    }

    /// Writes one saved run the way criterion lays it out.
    fn save(home: &Path, id: &str, baseline: &str, median: f64) {
        let dir = home.join(id).join(baseline);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("benchmark.json"),
            format!(r#"{{"full_id":"{id}"}}"#),
        )
        .unwrap();
        fs::write(
            dir.join("estimates.json"),
            format!(
                r#"{{"median":{{"point_estimate":{median},"confidence_interval":
                    {{"lower_bound":{},"upper_bound":{}}}}}}}"#,
                median * 0.99,
                median * 1.01
            ),
        )
        .unwrap();
    }

    #[test]
    fn report_flags_changes_between_commits() {
        let home = env::temp_dir().join(format!("bench-report-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&home);

        save(&home, "and/aligned/1000", "aaa", 1_000.0);
        save(&home, "and/aligned/1000", "bbb", 2_000.0);
        save(&home, "tclose/chain/100", "aaa", 50_000.0);
        save(&home, "tclose/chain/100", "bbb", 50_100.0);
        save(&home, "new/1000", "bbb", 300.0);
        fs::write(
            home.join("commits.log"),
            "aaa\t2026-12-04 22:00\trustc 1.95.0\tApple M1 Max\tFirst\n\
             bbb\t2026-12-04 22:05\trustc 1.95.0\tOther CPU\tSecond\n",
        )
        .unwrap();

        let text = report(
            &home,
            &["aaa".to_owned(), "bbb".to_owned()],
            DEFAULT_THRESHOLD,
        )
        .unwrap();
        fs::remove_dir_all(&home).unwrap();

        assert!(text.starts_with("# Benchmarks of 2 commits"));
        assert!(text.contains("| `bbb` | 2026-12-04 22:05 | Second | rustc 1.95.0 | Other CPU |"));
        assert!(text.contains("> Measured with a different compiler or on a different machine"));
        assert!(text.contains("- **slower** `and/aligned/1000`: 1.00 µs → 2.00 µs (▲ +100.0%)"));
        assert!(!text.contains("**faster**"));
        assert!(text.contains("| `and/aligned/1000` | 1.00 µs | 2.00 µs ▲ +100.0% |"));
        assert!(text.contains("| `new/1000` | — | 300 ns |"));
        assert!(text.contains("| `tclose/chain/100` | 50.0 µs | 50.1 µs |"));
    }
}
