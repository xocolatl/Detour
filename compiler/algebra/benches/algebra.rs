//! Benchmarks for relation values and the Algebra A operators.
//!
//! Each group times one operation at a few input sizes. Where an operation has a cheap path
//! and an expensive one, both are measured side by side, so the cost of the expensive path is
//! visible: for example, joining inputs already laid out with their common attributes first,
//! against inputs that must be re-sorted first.
//!
//! All data comes from a fixed-seed generator, so every run measures exactly the same inputs.
//! Building the inputs is never timed.
//!
//! Results are kept in compiler/benchmarks (set by .cargo/config.toml), outside the target
//! directory, so they survive `cargo clean`.
//!
//! To benchmark every commit in a range and get a report of what each one changed, run
//! compiler/bench-commits; it is meant to be left running overnight. For quick checks while
//! working:
//!
//!     cargo bench -p detour-algebra                        # compare with the previous run
//!     cargo bench -p detour-algebra -- --save-baseline X   # keep this run as baseline X
//!     cargo bench -p detour-algebra -- --baseline X        # compare a new run with X

use std::hint::black_box;
use std::time::Duration;

use criterion::{BatchSize, BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use detour_algebra::{
    Attribute, Heading, Relation, Relconst, Type, Value, and, and_not, and_relconst, group, or,
    remove, tclose, ungroup,
};

/// Input sizes, in tuples, for the operations that scale linearly or close to it.
const SIZES: [usize; 3] = [1_000, 10_000, 100_000];

/// A small, fast, deterministic random number generator (SplitMix64). The benchmarks need the
/// same data on every run more than they need good randomness.
struct Rng(u64);

impl Rng {
    fn new() -> Self {
        Rng(0x5EED)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A value from `0..n`.
    fn below(&mut self, n: usize) -> i64 {
        (self.next() % n as u64) as i64
    }
}

/// Rows of `width` random integers, each drawn from `0..domain`.
fn random_rows(n: usize, width: usize, domain: usize) -> Vec<Vec<i64>> {
    let mut rng = Rng::new();
    (0..n)
        .map(|_| (0..width).map(|_| rng.below(domain)).collect())
        .collect()
}

/// A relation of integer attributes, laid out in the order the names are given.
fn relation(names: &[&str], rows: &[Vec<i64>]) -> Relation {
    let layout = names
        .iter()
        .map(|name| Attribute::new(name, Type::Integer))
        .collect();
    let tuples = rows
        .iter()
        .map(|row| row.iter().copied().map(Value::from).collect::<Vec<_>>());

    Relation::new(layout, tuples).unwrap()
}

/// Rows `[k, f(k)]` for every key `k` in `0..n`: a key and one value that depends on it.
fn keyed_rows(n: usize, f: impl Fn(i64) -> i64) -> Vec<Vec<i64>> {
    (0..n as i64).map(|k| vec![k, f(k)]).collect()
}

/// `n` rows `[k, i]` where `k` is random in `0..keys` and `i` is the row's index. The index
/// keeps every row distinct however few keys there are, so no rows collapse into duplicates.
fn skewed_rows(n: usize, keys: usize, seed: u64) -> Vec<Vec<i64>> {
    let mut rng = Rng(seed);
    (0..n as i64).map(|i| vec![rng.below(keys), i]).collect()
}

/// Building a relation from unsorted rows, which sorts them and drops duplicates.
fn construction(c: &mut Criterion) {
    let mut group = c.benchmark_group("new");
    for n in SIZES {
        let rows = random_rows(n, 2, n);
        let layout = vec![
            Attribute::new("a", Type::Integer),
            Attribute::new("b", Type::Integer),
        ];

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::from_parameter(n), &rows, |b, rows| {
            b.iter_batched(
                || {
                    rows.iter()
                        .map(|row| row.iter().copied().map(Value::from).collect::<Vec<_>>())
                        .collect::<Vec<_>>()
                },
                |tuples| Relation::new(layout.clone(), tuples).unwrap(),
                BatchSize::LargeInput,
            );
        });
    }
    group.finish();
}

/// Asking for a layout the relation already has (free), and for one it doesn't (re-sort).
fn layouts(c: &mut Criterion) {
    let mut group = c.benchmark_group("with_prefix");
    for n in SIZES {
        let r = relation(&["a", "b"], &random_rows(n, 2, n));

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("in_order", n), &r, |b, r| {
            b.iter(|| black_box(r.with_prefix(&["a"]).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("reorder", n), &r, |b, r| {
            b.iter(|| black_box(r.with_prefix(&["b"]).unwrap()));
        });
    }
    group.finish();
}

/// Removing the last attribute keeps the tuples sorted, so only adjacent duplicates are
/// dropped. Removing the first attribute forces a full re-sort.
fn removal(c: &mut Criterion) {
    let mut group = c.benchmark_group("remove");
    for n in SIZES {
        let r = relation(&["a", "b"], &random_rows(n, 2, n));

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("trailing", n), &r, |b, r| {
            b.iter(|| black_box(remove(r, &["b"]).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("leading", n), &r, |b, r| {
            b.iter(|| black_box(remove(r, &["a"]).unwrap()));
        });
    }
    group.finish();
}

/// One-to-one joins on a key. When both inputs lead with the key the join is a single merge;
/// when one input stores the key last it must be re-sorted first.
fn joins(c: &mut Criterion) {
    let mut group = c.benchmark_group("and");
    for n in SIZES {
        let a = relation(&["k", "x"], &keyed_rows(n, |k| k * 7));
        let b_rows: Vec<Vec<i64>> = keyed_rows(n, |k| k * 13);
        let b_key_first = relation(&["k", "y"], &b_rows);
        let b_key_last = relation(
            &["y", "k"],
            &b_rows
                .iter()
                .map(|row| vec![row[1], row[0]])
                .collect::<Vec<_>>(),
        );

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("aligned", n), &b_key_first, |bench, b| {
            bench.iter(|| black_box(and(&a, b).unwrap()));
        });
        group.bench_with_input(
            BenchmarkId::new("misaligned", n),
            &b_key_last,
            |bench, b| {
                bench.iter(|| black_box(and(&a, b).unwrap()));
            },
        );
    }
    group.finish();
}

/// Many-to-many joins on a key with only n/100 distinct values, so each key matches about 100
/// tuples on each side and the result is about 100 times the size of an input. Kept to small
/// sizes, since the result grows that fast.
fn skewed_joins(c: &mut Criterion) {
    let mut group = c.benchmark_group("and_skewed");
    for n in [1_000, 10_000] {
        let a = relation(&["k", "x"], &skewed_rows(n, n / 100, 1));
        let b = relation(&["k", "y"], &skewed_rows(n, n / 100, 2));

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::from_parameter(n), &b, |bench, b| {
            bench.iter(|| black_box(and(&a, b).unwrap()));
        });
    }
    group.finish();
}

/// Two joins in a row. `a ◄AND► b` comes out laid out with `y` first. Joining it with a
/// relation on `y` again reuses that order; joining it on `z` has to re-sort it. The gap
/// between the two is what choosing layouts ahead of time could save.
fn join_chains(c: &mut Criterion) {
    let mut group = c.benchmark_group("and_chain");
    for n in SIZES {
        let a = relation(&["y", "x"], &keyed_rows(n, |k| k * 3));
        let b = relation(&["y", "z"], &keyed_rows(n, |k| n as i64 - k));
        let c_on_y = relation(&["y", "w"], &keyed_rows(n, |k| k * 5));
        let c_on_z = relation(&["z", "w"], &keyed_rows(n, |k| k * 5));

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("same_key", n), &c_on_y, |bench, c| {
            bench.iter(|| black_box(and(&and(&a, &b).unwrap(), c).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("new_key", n), &c_on_z, |bench, c| {
            bench.iter(|| black_box(and(&and(&a, &b).unwrap(), c).unwrap()));
        });
    }
    group.finish();
}

/// Union of two relations sharing half their tuples, with the second input laid out like the
/// first or the other way round.
fn unions(c: &mut Criterion) {
    let mut group = c.benchmark_group("or");
    for n in SIZES {
        let a = relation(&["a", "b"], &keyed_rows(n, |k| k));
        let b_rows = keyed_rows(n, |k| k)
            .into_iter()
            .map(|row| vec![row[0] + n as i64 / 2, row[1] + n as i64 / 2])
            .collect::<Vec<_>>();
        let b_same = relation(&["a", "b"], &b_rows);
        let b_other = relation(
            &["b", "a"],
            &b_rows
                .iter()
                .map(|row| vec![row[1], row[0]])
                .collect::<Vec<_>>(),
        );

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("same_layout", n), &b_same, |bench, b| {
            bench.iter(|| black_box(or(&a, b).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("other_layout", n), &b_other, |bench, b| {
            bench.iter(|| black_box(or(&a, b).unwrap()));
        });
    }
    group.finish();
}

/// The tuples of a keyed relation whose key isn't among half the keys.
fn semidifferences(c: &mut Criterion) {
    let mut group = c.benchmark_group("and_not");
    for n in SIZES {
        let a = relation(&["k", "x"], &keyed_rows(n, |k| k * 7));
        let excluded = relation(
            &["k"],
            &(0..n as i64)
                .step_by(2)
                .map(|k| vec![k])
                .collect::<Vec<_>>(),
        );

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::from_parameter(n), &excluded, |bench, b| {
            bench.iter(|| black_box(and_not(&a, b).unwrap()));
        });
    }
    group.finish();
}

/// Transitive closure of a chain, whose closure has about n²/2 tuples, and of a sparse random
/// graph with as many edges as nodes.
fn closures(c: &mut Criterion) {
    let mut group = c.benchmark_group("tclose");
    for n in [100, 1_000] {
        let chain = relation(
            &["from", "to"],
            &(0..n as i64 - 1)
                .map(|i| vec![i, i + 1])
                .collect::<Vec<_>>(),
        );
        group.bench_with_input(BenchmarkId::new("chain", n), &chain, |bench, r| {
            bench.iter(|| black_box(tclose(r).unwrap()));
        });
    }

    let n = 500;
    let random = relation(&["from", "to"], &random_rows(n, 2, n));
    group.bench_with_input(BenchmarkId::new("random", n), &random, |bench, r| {
        bench.iter(|| black_box(tclose(r).unwrap()));
    });
    group.finish();
}

/// ◄AND► with relconsts: restricting by `=`, `<>`, and `<` when the relation supplies both
/// attributes, and extending by `=` when it supplies one. The values come from a domain of
/// n/10, so that about a tenth of the pairs are equal and about half are in order.
///
/// Arithmetic too: extending by `+` with the sum, running `+` backwards to find an operand from
/// the sum, and restricting to the tuples whose third value is the sum of the first two.
fn relconsts(c: &mut Criterion) {
    let mut group = c.benchmark_group("and_relconst");
    for n in SIZES {
        let r = relation(&["a", "b"], &random_rows(n, 2, n / 10));

        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("restrict_equal", n), &r, |bench, r| {
            bench.iter(|| black_box(and_relconst(r, &Relconst::equal("a", "b")).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("restrict_not_equal", n), &r, |bench, r| {
            bench.iter(|| black_box(and_relconst(r, &Relconst::not_equal("a", "b")).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("restrict_less", n), &r, |bench, r| {
            bench.iter(|| black_box(and_relconst(r, &Relconst::less("a", "b")).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("extend_equal", n), &r, |bench, r| {
            bench.iter(|| black_box(and_relconst(r, &Relconst::equal("a", "c")).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("extend_add", n), &r, |bench, r| {
            bench.iter(|| black_box(and_relconst(r, &Relconst::add("a", "b", "c")).unwrap()));
        });
        group.bench_with_input(BenchmarkId::new("backwards_add", n), &r, |bench, r| {
            bench.iter(|| black_box(and_relconst(r, &Relconst::add("x", "a", "b")).unwrap()));
        });

        let triples = relation(&["a", "b", "c"], &random_rows(n, 3, n / 10));
        group.bench_with_input(BenchmarkId::new("restrict_add", n), &triples, |bench, r| {
            bench.iter(|| black_box(and_relconst(r, &Relconst::add("a", "b", "c")).unwrap()));
        });
    }
    group.finish();
}

/// Short warm-up and measurement times keep an interactive run to a few minutes. Command-line
/// options override these, which is how compiler/bench-commits measures for longer overnight.
fn config() -> Criterion {
    Criterion::default()
        .warm_up_time(Duration::from_secs(1))
        .measurement_time(Duration::from_secs(2))
        .sample_size(20)
}

/// Relations whose attributes' values are relations: building one, which sorts and compares the
/// relation values, and making relations into values, which stores each relation once.
fn relation_values(c: &mut Criterion) {
    let mut group = c.benchmark_group("relation_values");
    let inner = |n: i64| {
        let tuples: Vec<Vec<Value>> = (0..3).map(|i| vec![Value::from(n * 3 + i)]).collect();
        Relation::new(vec![Attribute::new("x", Type::Integer)], tuples).unwrap()
    };
    let heading = Heading::new(vec![Attribute::new("x", Type::Integer)]).unwrap();
    let layout = vec![
        Attribute::new("a", Type::Integer),
        Attribute::new("r", Type::Relation(heading)),
    ];
    let pool: Vec<Value> = (0..100).map(|n| Value::from(inner(n))).collect();

    for n in SIZES {
        let rows = random_rows(n, 2, n);
        group.throughput(Throughput::Elements(n as u64));
        group.bench_with_input(BenchmarkId::new("new", n), &rows, |b, rows| {
            b.iter_batched(
                || {
                    rows.iter()
                        .map(|row| {
                            vec![
                                Value::from(row[0]),
                                pool[row[1] as usize % pool.len()].clone(),
                            ]
                        })
                        .collect::<Vec<_>>()
                },
                |tuples| Relation::new(layout.clone(), tuples).unwrap(),
                BatchSize::LargeInput,
            );
        });
        group.bench_with_input(BenchmarkId::new("intern", n), &n, |b, &n| {
            b.iter_batched(
                || (0..n as i64).map(|i| inner(i % 1_000)).collect::<Vec<_>>(),
                |relations| relations.into_iter().map(Value::from).collect::<Vec<_>>(),
                BatchSize::LargeInput,
            );
        });
    }
    group.finish();
}

/// GROUP of `{a, b}` by `a`, with about ten tuples to a group, and UNGROUP of the result.
fn groupings(c: &mut Criterion) {
    let mut group_bench = c.benchmark_group("group");
    for n in SIZES {
        let r = relation(&["a", "b"], &random_rows(n, 2, n / 10));
        let grouped = group(&r, &["b"], "bs").unwrap();

        group_bench.throughput(Throughput::Elements(n as u64));
        group_bench.bench_with_input(BenchmarkId::new("group", n), &r, |bench, r| {
            bench.iter(|| black_box(group(r, &["b"], "bs").unwrap()));
        });
        group_bench.bench_with_input(BenchmarkId::new("ungroup", n), &grouped, |bench, r| {
            bench.iter(|| black_box(ungroup(r, "bs").unwrap()));
        });
    }
    group_bench.finish();
}

criterion_group! {
    name = benches;
    config = config();
    targets = construction, layouts, removal, joins, skewed_joins, join_chains, unions,
        semidifferences, closures, relconsts, relation_values, groupings
}
criterion_main!(benches);
