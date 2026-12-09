//! Runs the `detour` command the way a programmer would, on real programs.
//!
//! Building runs Cargo on the generated crates, so these tests are slower than the others.

mod common;

use std::ffi::OsStr;
use std::fs;
use std::path::Path;
use std::process::Command;

use common::{
    detour, detour_with_environment, detour_with_input, program, scratch, stderr, stdout,
};

const HELLO: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/hello.detour");

/// Every example in the repository builds, so that none goes stale as the language changes,
/// whether or not a test of its own runs it. The executables go to the scratch directory, not
/// next to the examples, where `detour build` would put them.
#[test]
fn every_example_builds() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let executables = scratch().join("examples");
    fs::create_dir_all(&executables).unwrap();
    let mut built = 0;
    for entry in fs::read_dir(&examples).unwrap() {
        let path = entry.unwrap().path();
        if path
            .extension()
            .is_none_or(|extension| extension != "detour")
        {
            continue;
        }
        let executable = executables.join(path.file_stem().unwrap());
        let output = detour(&[
            "build",
            "-o",
            &executable.to_string_lossy(),
            &path.to_string_lossy(),
        ]);
        assert!(
            output.status.success(),
            "{}: {}",
            path.display(),
            stderr(&output)
        );
        built += 1;
    }
    assert!(built > 0, "no examples in {}", examples.display());
}

#[test]
fn hello_world_runs() {
    let output = detour(&["run", HELLO]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "Hello, world!\n");
}

#[test]
fn hello_world_runs_as_a_release_build() {
    let output = detour(&["run", "--release", HELLO]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "Hello, world!\n");
}

#[test]
fn build_writes_an_executable() {
    let executable = scratch().join("hello-built");
    let output = detour(&["build", "-o", executable.to_str().unwrap(), HELLO]);
    assert!(output.status.success(), "{}", stderr(&output));

    let run = Command::new(&executable).output().unwrap();
    assert!(run.status.success());
    assert_eq!(stdout(&run), "Hello, world!\n");
}

#[test]
fn procedures_parameters_and_overloads() {
    // `keep` and `give` are never called, since running them would never end, but they must
    // still build: they pass `var` and `out` parameters on.
    let file = program(
        "procedures.detour",
        r#"program {output} [
    call twice{stream: output, line: "hi"};
    call type{stream: output, t: "t"};
    call show{stream: output, t: "s"};
    call show{1};
];
procedure say{stream: WriteStream, line: Text} [ call write_line{stream, line}; ];
procedure twice{stream: WriteStream, line: Text} [
    call say{stream, line};
    call say{stream: stream, line: line};
];
procedure type{stream: WriteStream, t: Text} [ call write_line{stream, line: t}; ];
procedure show{n: Integer} [ ];
procedure show{stream: WriteStream, t: Text} [ call write_line{stream, line: t}; ];
procedure keep{stream: WriteStream, var v: Text} [
    call write_line{stream, line: v};
    call keep{stream, var v};
];
procedure give{stream: WriteStream, out y: Text} [
    call give{stream, out y};
    call write_line{stream, line: y};
];
"#,
    );

    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "hi\nhi\nt\ns\n");
}

#[test]
fn assignment_sets_the_exit_code() {
    // `copy` is never called, since nothing could receive its `out` parameter, but it must
    // still build: it assigns values that aren't cheap to copy.
    let file = program(
        "assignment.detour",
        r#"program {var exit_code, output} [
    call write_line{stream: output, line: "set"};
    exit_code := ExitCode{3};
];
procedure copy{line: Text, var v: Text, out t: Text} [
    t := line;
    v := t;
    t := v;
];
"#,
    );

    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
    assert_eq!(stdout(&output), "set\n");

    // An exit code is from 0 to 255, so one out of that range is an error where it is made,
    // not when the program ends; `.code` reads it.
    let file = program(
        "exit-code-range.detour",
        r#"program {var exit_code, output} [
    exit_code := ExitCode{exit_code.code + 255};
    call write_line{stream: output, line: to_text{exit_code.code}};
    exit_code := ExitCode{exit_code.code + 1};
    call write_line{stream: output, line: "after"};
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "255\n");
    assert_eq!(
        stderr(&output),
        "error: ExitCode{code: 256} doesn't meet a constraint of `ExitCode`\n"
    );
}

#[test]
fn local_variables_hold_values_moved_or_copied() {
    // Rust refuses a use of a variable after its value has been moved, so this builds only if
    // every move the checker allows is right.
    let file = program(
        "locals.detour",
        r#"program {output} [
    var greeting: Text;
    call make{out greeting};
    var copy := greeting;
    call write_line{stream: output, line: greeting};
    var last := copy;
    call write_line{stream: output, line: last};
    var code: Integer := 7;
    var shown := code;
    call write_line{stream: output, line: to_text{shown}};
];
procedure make{out text: Text} [
    var draft := "made";
    text := draft;
];
"#,
    );

    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "made\nmade\n7\n");
}

#[test]
fn integer_operations_round_down_and_never_overflow() {
    // -7 div 2 is -4, rounded down, and -7 mod 2 is 1, with the divisor's sign.
    let file = program(
        "arithmetic.detour",
        r#"program {output} [
    call write_line{stream: output, line: to_text{-7 div 2} || " " || to_text{-7 mod 2}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "-4 1\n");

    // Integers have no bound, so a sum past what a machine word holds is just a larger
    // Integer, in a release build too, and comes back down exactly, by way of a literal and a
    // product far too large for 64 bits.
    let file = program(
        "large.detour",
        r#"program {output} [
    var big := 9223372036854775807;
    const huge = 100000000000000000000000000000;
    call write_line{stream: output, line: to_text{big + 10}};
    call write_line{stream: output, line: to_text{huge * huge}};
    call write_line{stream: output, line: to_text{(big + 10) - big + huge * huge div huge - huge}};
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "9223372036854775817\n\
         10000000000000000000000000000000000000000000000000000000000\n\
         10\n"
    );
}

#[test]
fn approximates_are_floating_point_numbers() {
    // 0.1 + 0.2 isn't 0.3 in binary floating point, but just above it; negative zero is
    // zero; 7 / 2 is exact; and halving 1 ten times passes 1e-3.
    let file = program(
        "approximates.detour",
        r#"program {output} [
    var sum := 0.1e0 + 0.2e0;
    call write_line{stream: output, line: to_text{sum} || " " || to_text{sum = 3e-1}};
    call write_line{stream: output, line: to_text{-0e0} || " " || to_text{-0e0 = 0e0}};
    call write_line{stream: output, line: to_text{7e0 / 2e0}};
    var x := 1e0;
    var halvings := 0;
    while x >= 1e-3 loop [
        x := x / 2e0;
        halvings := halvings + 1;
    ];
    call write_line{stream: output, line: to_text{halvings}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "3.0000000000000004e-1 false\n0e0 true\n3.5e0\n10\n"
    );

    // A result too large, or a nonzero one too close to zero, halts the program, as does a
    // division by zero, as in PostgreSQL.
    for (name, expression, message) in [
        (
            "overflow",
            "1e308 * 10e0",
            "the result is too large for an Approximate",
        ),
        (
            "underflow",
            "1e-200 * 1e-200",
            "the result is too close to zero for an Approximate",
        ),
        ("division", "1e0 / 0e0", "division by zero"),
    ] {
        let file = program(
            &format!("approximate-{name}.detour"),
            &format!("program {{}} [ var a := {expression}; ];\n"),
        );
        let output = detour(&["run", "--release", &file]);
        assert_eq!(output.status.code(), Some(1), "{expression}");
        assert_eq!(stderr(&output), format!("error: {message}\n"));
    }
}

#[test]
fn the_prelude_has_square_roots_sines_cosines_and_angles() {
    // A quarter of the angle to (1, 1), times four, is the angle to (-1, 0), pi, since
    // multiplying by four is exact. `sqrt` is a relation too: joined with the relation of 4 and
    // 9, it gives their square roots, which add up to 5.
    let file = program(
        "mathematics.detour",
        r#"program {output} [
    call write_line{stream: output, line: to_text{sqrt{25e0}}};
    call write_line{stream: output, line: to_text{sin{0e0}} || " " || to_text{cos{0e0}}};
    call write_line{stream: output, line: to_text{atan2{y: 1e0, x: 1e0} * 4e0}};
    call write_line{stream: output, line: to_text{atan2{y: 0e0, x: -1e0}}};
    call write_line{stream: output, line: to_text{atan2{y: 0e0, x: 0e0}}};
    const roots = Relation{ {operand: 4e0}, {operand: 9e0} } and sqrt;
    call write_line{stream: output, line: to_text{sum{roots rename {sqrt as sum}}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "5e0\n0e0 1e0\n3.141592653589793e0\n3.141592653589793e0\n0e0\n5e0\n"
    );

    // A negative number has no square root, and an angle too close to zero is no angle.
    for (name, expression, message) in [
        ("negative", "sqrt{-1e0}", "square root of a negative number"),
        (
            "angle",
            "atan2{y: 1e-300, x: 1e300}",
            "the result is too close to zero for an Approximate",
        ),
    ] {
        let file = program(
            &format!("mathematics-{name}.detour"),
            &format!("program {{}} [ var a := {expression}; ];\n"),
        );
        let output = detour(&["run", "--release", &file]);
        assert_eq!(output.status.code(), Some(1), "{expression}");
        assert_eq!(stderr(&output), format!("error: {message}\n"));
    }
}

#[test]
fn constants_are_worked_out_when_first_read() {
    // Constants are declared in any order, read in functions and by other globals' values, and
    // hidden by locals. `unused` would fail, but nothing reads it.
    let file = program(
        "constants.detour",
        r#"const greeting: Text = "Hello, " || name;
const name = "world";
const limit = 3;
const tau = 2e0 * pi;
const squares = Relation{ {n: 1}, {n: 2}, {n: 3} } extend {square := n * n};
const unused = 1 div 0;
var left: Integer := limit * 10;

function area{radius: Approximate} -> Approximate [
    pi * radius * radius
];

program {output} [
    call write_line{stream: output, line: greeting};
    call write_line{stream: output, line: to_text{area{radius: 1e0} = pi and tau / 2e0 = pi}};
    call write_line{stream: output, line: to_text{count{squares where square > limit}}};
    var seen := 0;
    transaction [
        seen := left;
    ];
    call write_line{stream: output, line: to_text{seen}};
    const limit = 5;
    call write_line{stream: output, line: to_text{limit}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "Hello, world\ntrue\n2\n30\n5\n");

    // A constant whose value fails fails where it is first read, after what came before.
    let file = program(
        "constant-failing.detour",
        r#"const bad = 1 div 0;
program {output} [
    call write_line{stream: output, line: "before"};
    if bad = 0 then [ ];
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "before\n");
    assert_eq!(stderr(&output), "error: division by zero\n");
}

#[test]
fn a_type_with_a_definition_selects_its_values_by_their_components() {
    // The selector, with the component named or not, `>=` by the program's own function, the
    // language's `=` and `<>`, `.value`, and a relation of Lengths, in which two equal ones are
    // one tuple.
    let file = program(
        "length.detour",
        r#"type Length {
    {value: Approximate}
        constraint value >= 0e0,
};

function greater_or_equal{left: Length, right: Length} -> Boolean [
    left.value >= right.value
];

program {output} [
    const a = Length{3e0};
    const b = Length{value: 4e0};
    call write_line{stream: output, line: to_text{b >= a} || " " || to_text{a = Length{3e0}}};
    call write_line{stream: output, line: to_text{a <> b} || " " || to_text{b.value}};
    const lengths = Relation{ {l: a}, {l: b}, {l: Length{3e0}} };
    call write_line{stream: output, line: to_text{count{lengths}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true true\ntrue 4e0\n2\n");

    // Components that don't meet a constraint select no value, which halts the program.
    let file = program(
        "length-negative.detour",
        r#"type Length {
    {value: Approximate}
        constraint value >= 0e0,
};

program {output} [
    call write_line{stream: output, line: "before"};
    const negative = Length{-1e0};
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "before\n");
    assert_eq!(
        stderr(&output),
        "error: Length{value: -1e0} doesn't meet a constraint of `Length`\n"
    );
}

#[test]
fn a_point_is_selected_and_read_by_either_of_its_representations() {
    // A point selected by cartesian coordinates is 5 from the origin; one selected by polar
    // coordinates has the cartesian ones they work out to; and the two ways of selecting the
    // same point give equal points.
    let file = program(
        "point.detour",
        r#"type Point {
    {x: Approximate, y: Approximate},
    {r: Approximate, theta: Approximate}
        constraint r >= 0e0,
};

implementation for type Point {
    x = r * cos{theta},
    y = r * sin{theta},
    r = sqrt{x * x + y * y},
    theta = atan2{x, y},
}
canonical {x, y};

program {output} [
    const p = Point{x: 3e0, y: 4e0};
    const q = Point{r: 2e0, theta: 0e0};
    call write_line{stream: output, line: to_text{p.r}};
    call write_line{stream: output, line: to_text{q.x} || " " || to_text{q.y}};
    call write_line{stream: output, line: to_text{Point{x: 2e0, y: 0e0} = q}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "5e0\n2e0 0e0\ntrue\n");

    // Each selector checks its own representation's constraint, and the error shows what it
    // was given.
    let file = program(
        "point-negative.detour",
        r#"type Point {
    {x: Approximate, y: Approximate},
    {r: Approximate, theta: Approximate}
        constraint r >= 0e0,
};

implementation for type Point {
    x = r * cos{theta},
    y = r * sin{theta},
    r = sqrt{x * x + y * y},
    theta = atan2{x, y},
}
canonical {x, y};

program {} [
    const negative = Point{r: -1e0, theta: 0e0};
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: Point{r: -1e0, theta: 0e0} doesn't meet a constraint of `Point`\n"
    );
}

#[test]
fn a_range_works_out_its_canonical_components_backwards() {
    // The three ways of selecting a range give equal ranges, and each component reads as it
    // should, whichever way the range was selected.
    let file = program(
        "range.detour",
        r#"type Range {
    {low: Integer, high: Integer}
        constraint low <= high,
    {start: Integer, stop: Integer}
        constraint start < stop,
    {first: Integer, count: Integer}
        constraint count > 0,
};

implementation for type Range {
    start = low,
    stop = high + 1,
    first = low,
    count = high - low + 1,
}
canonical {low, high};

program {output} [
    const a = Range{low: 3, high: 5};
    const b = Range{start: 3, stop: 6};
    const c = Range{first: 3, count: 3};
    call write_line{stream: output, line: to_text{a = b and b = c}};
    call write_line{stream: output, line: to_text{c.high} || " " || to_text{a.count}};
    call write_line{stream: output, line: to_text{b.low} || " " || to_text{c.stop}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\n5 3\n3 6\n");
}

#[test]
fn an_ellipse_is_a_plane_figure() {
    // Ellipses held as plane figures compare as values, and a relation of plane figures and a
    // function of one take an ellipse.
    let file = program(
        "ellipse.detour",
        r#"type PlaneFigure;

type Ellipse is PlaneFigure {
    {a: Integer, b: Integer}
        constraint a >= b,
};

function sides{figure: PlaneFigure} -> Integer [ 0 ];

program {output} [
    const e = Ellipse{a: 2, b: 1};
    var figure: PlaneFigure := e;
    var same: PlaneFigure := Ellipse{a: 2, b: 1};
    call write_line{stream: output, line: to_text{figure = same} || " " || to_text{e.a}};
    const figures = Relation {figure: PlaneFigure} { {figure: e} };
    call write_line{stream: output, line: to_text{count{figures}} || " " || to_text{sides{figure: e}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true 2\n1 0\n");
}

/// Ellipses, circles, which are ellipses whose semiaxes are equal, held by their radius and
/// center, unit circles, and flat ellipses, followed by `body`.
fn circles(name: &str, body: &str) -> String {
    program(
        name,
        &format!(
            r#"type PlaneFigure;

type Ellipse is PlaneFigure {{
    {{a: Integer, b: Integer, center: Integer}}
        constraint a >= b,
}};

type Circle is Ellipse {{
    {{radius: Integer, center: Integer}},
    constraint a = b,
}};

implementation for type Circle {{
    a = radius,
    b = radius,
}}
canonical {{radius, center}};

type Unit is Circle {{ constraint radius = 1 }};
type Flat is Ellipse {{ constraint b = 0 }};

{body}
"#
        ),
    )
}

#[test]
fn a_circle_is_an_ellipse() {
    // A circle selected by its radius, by its semiaxes, and an ellipse whose semiaxes are equal
    // are the same value, as is a unit circle, two levels down; a circle's semiaxes and an
    // ellipse's radius, read through its most specific type, are what they were selected with;
    // and a flat ellipse is no circle.
    let file = circles(
        "circle.detour",
        r#"program {output} [
    const c = Circle{radius: 1, center: 5};
    var by_semiaxes: Ellipse := Circle{a: 1, b: 1, center: 5};
    var ellipse: Ellipse := Ellipse{a: 1, b: 1, center: 5};
    var unit: Ellipse := Unit{radius: 1, center: 5};
    var circle: Ellipse := c;
    call write_line{stream: output, line: to_text{circle = by_semiaxes and circle = ellipse}};
    call write_line{stream: output, line: to_text{circle = unit}};
    call write_line{stream: output, line: to_text{c.a} || " " || to_text{c.b} || " " || to_text{ellipse.a}};
    call write_line{stream: output, line: to_text{Unit{a: 1, b: 1, center: 5}.radius}};
    var flat: Ellipse := Ellipse{a: 3, b: 0, center: 0};
    call write_line{stream: output, line: to_text{flat.a} || " " || to_text{flat.b} || " " || to_text{flat = circle}};
];"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\n1 1 1\n1\n3 0 false\n");
}

#[test]
fn a_subtype_halts_on_values_it_doesnt_have() {
    // Circle's selector by its supertype's representation still checks that the value is a
    // circle, and a value of two sibling subtypes has no most specific type.
    let file = circles(
        "not-a-circle.detour",
        "program {} [ const c = Circle{a: 2, b: 1, center: 0}; ];",
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: Circle{a: 2, b: 1, center: 0} doesn't meet a constraint of `Circle`\n"
    );

    let file = circles(
        "point-ellipse.detour",
        "program {} [ const e = Ellipse{a: 0, b: 0, center: 0}; ];",
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: Ellipse{a: 0, b: 0, center: 0} is of the types `Circle` and `Flat`, and no type \
         is a subtype of both, so it has no most specific type\n"
    );
}

/// Rectangles, squares, rectangles of even width, and even squares, which are both, followed by
/// `body`.
fn boxes(name: &str, body: &str) -> String {
    program(
        name,
        &format!(
            r#"type Rectangle {{
    {{width: Integer, height: Integer}}
        constraint width > 0 and height > 0,
}};

type Square is Rectangle {{ constraint width = height }};
type Even is Rectangle {{ constraint width mod 2 = 0 }};
type EvenSquare is {{Square, Even}};

{body}
"#
        ),
    )
}

#[test]
fn a_type_with_several_supertypes_has_the_values_they_share() {
    // A rectangle that is a square and even is an even square, however it is selected; and
    // squares, even rectangles, and even squares that are only those are selected by their own
    // selectors and read.
    let file = boxes(
        "boxes.detour",
        r#"program {output} [
    var r: Rectangle := Rectangle{width: 2, height: 2};
    var s: Rectangle := Square{width: 2, height: 2};
    var e: Rectangle := Even{width: 2, height: 2};
    var es: Rectangle := EvenSquare{width: 2, height: 2};
    call write_line{stream: output, line: to_text{r = s and s = e and e = es}};
    const odd = Square{width: 3, height: 3};
    const wide = Even{width: 4, height: 1};
    call write_line{stream: output, line: to_text{odd.width} || " " || to_text{wide.height}};
    call write_line{stream: output, line: to_text{EvenSquare{width: 4, height: 4}.height}};
];"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\n3 1\n4\n");

    // A square of odd width is no even square.
    let file = boxes(
        "odd-square.detour",
        "program {} [ const s = EvenSquare{width: 3, height: 3}; ];",
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: EvenSquare{height: 3, width: 3} doesn't meet a constraint of `EvenSquare`\n"
    );
}

#[test]
fn a_built_in_value_prints_as_its_literal() {
    // A Boolean's, an Integer's, and an Approximate's text is its literal, the Approximate's
    // with its exponent, and a Text's is itself.
    let file = program(
        "to-text.detour",
        r#"program {output} [
    call write_line{stream: output, line: "the answer: " || to_text{42}};
    call write_line{stream: output, line: to_text{-7} || " " || to_text{5e-1} || " " || to_text{5.25e0}};
    call write_line{stream: output, line: to_text{1e0 / 3e0} || " " || to_text{2 < 3} || " " || to_text{false}};
    call write_line{stream: output, line: to_text{"itself"}};
    call write_line{stream: output, line: to_text{100000000000000000000 * 100000000000000000000}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "the answer: 42\n-7 5e-1 5.25e0\n3.333333333333333e-1 true false\nitself\n\
         10000000000000000000000000000000000000000\n"
    );
}

#[test]
fn insert_delete_and_update_change_relation_variables() {
    // Each is the assignment it stands for, to a global relvar in a transaction as to a local
    // relation variable; `matching` deletes and updates by the attributes it is given.
    let file = program(
        "shorthands.detour",
        r#"var names: Relation {name: Text};
var owners: Relation {name: Text, pet: Text};

program {output} [
    transaction [
        insert names Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Cy"} };
        d_insert names Relation{ {name: "Di"} };
        call write_line{stream: output, line: to_text{count{names}}};
        delete names matching Relation{ {name: "Bo"} };
        i_delete names matching Relation{ {name: "Cy"} };
        call write_line{stream: output, line: to_text{count{names}}};
        delete names where name = "Ann";
        call write_line{stream: output, line: value_from{names}};
        delete names;
        call write_line{stream: output, line: to_text{count{names}}};
        insert owners Relation{ {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"} };
        delete owners matching Relation{ {name: "Ann"} };
        call write_line{stream: output, line: to_text{count{owners}}};
        update owners where pet = "cat" replace {pet := "lion"};
        update owners matching Relation{ {name: "Bo"} } replace {name := "Bob"};
        call write_line{stream: output, line: value_from{owners project {name}} || " " || value_from{owners project {pet}}};
        update owners replace {name := name || "!"};
        call write_line{stream: output, line: value_from{owners project {name}}};
    ];
    var local := Relation{ {n: 1} };
    insert local Relation{ {n: 2} };
    delete local not matching Relation{ {n: 2} };
    call write_line{stream: output, line: to_text{value_from{local}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "4\n2\nDi\n0\n1\nBob lion\nBob!\n2\n");

    // `d_insert` can't insert what is there, nor `i_delete` delete what isn't.
    for (name, statement, message) in [
        (
            "d-insert",
            "d_insert names Relation{ {name: \"Ann\"} };",
            "`d_insert` can't insert what is there already, but a tuple it was given is",
        ),
        (
            "i-delete",
            "i_delete names matching Relation{ {name: \"Zed\"} };",
            "`i_delete` can't delete what isn't there, but a tuple it was given matches none",
        ),
    ] {
        let file = program(
            &format!("{name}.detour"),
            &format!(
                "var names: Relation {{name: Text}};\n\
                 program {{}} [ transaction [ insert names Relation{{ {{name: \"Ann\"}} }}; {statement} ]; ];\n"
            ),
        );
        let output = detour(&["run", "--release", &file]);
        assert_eq!(output.status.code(), Some(1), "{name}");
        assert_eq!(stderr(&output), format!("error: {message}\n"));
    }
}

#[test]
fn the_shorthands_change_relation_valued_attributes_in_replace() {
    // Each tuple's attribute is the target, in an `update`, and in a `replace` that changes no
    // variable, and `d_insert` and `i_delete` check each tuple's.
    let file = program(
        "attribute-shorthands.detour",
        r#"var owners: Relation {name: Text, pets: Relation {pet: Text}};

program {output} [
    transaction [
        owners := Relation{
            {name: "Ann", pets: Relation{ {pet: "cat"} }},
            {name: "Bo", pets: Relation{ {pet: "cat"}, {pet: "dog"} }},
        };
        update owners where name = "Ann" replace {insert pets Relation{ {pet: "fish"} }};
        update owners where name = "Bo" replace {delete pets where pet = "cat"};
        update owners replace {update pets where pet = "cat" replace {pet := "lion"}};
        call write_line{stream: output, line: to_text{count{owners ungroup pets}}};
        call write_line{stream: output, line: to_text{count{owners ungroup pets where pet = "lion"}}};
        const ann = owners where name = "Ann" replace {d_insert pets Relation{ {pet: "bird"} }};
        call write_line{stream: output, line: to_text{count{ann ungroup pets}}};
        call write_line{stream: output, line: to_text{count{owners ungroup pets}}};
        update owners replace {i_delete pets matching Relation{ {pet: "dog"} }};
    ];
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "3\n1\n3\n3\n");
    assert_eq!(
        stderr(&output),
        "error: `i_delete` can't delete what isn't there, but a tuple it was given matches none\n"
    );
}

#[test]
fn binaries_are_written_compared_and_joined() {
    // A Binary's literal, in any case and grouped, its text, `=`, `<>`, and `||`, in routines,
    // relations, and variables.
    let file = program(
        "binaries.detour",
        r#"const header = x"89504E47_0d0a1a0a";

function joined{a: Binary, b: Binary} -> Binary [
    a || b
];

program {output} [
    call write_line{stream: output, line: to_text{header}};
    call write_line{stream: output, line: to_text{x""}};
    call write_line{stream: output, line: to_text{joined{a: x"00", b: x"FF_01"}}};
    call write_line{stream: output, line: to_text{x"0001" = x"00" || x"01"}};
    call write_line{stream: output, line: to_text{x"00" <> x"0000"}};
    const files = Relation{ {name: "a.png", magic: header}, {name: "b.gif", magic: x"474946"} };
    call write_line{
        stream: output,
        line: value_from{files where magic = x"89504e470d0a1a0a" project {name}},
    };
    var b := x"ab";
    b := b || b;
    call write_line{stream: output, line: to_text{b}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "x\"89504e470d0a1a0a\"\nx\"\"\nx\"00ff01\"\ntrue\ntrue\na.png\nx\"abab\"\n"
    );
}

#[test]
fn decode_and_encode_leave_out_what_they_have_no_result_for() {
    // As relations, `decode` and `encode` have no tuple where the bytes aren't valid in the
    // encoding, or the Text has a character it hasn't, so a join leaves those out; a call of
    // either for them is a runtime error.
    let file = program(
        "encodings.detour",
        r#"program {output} [
    const vars = Relation{
        {name: "PLAIN", value: x"68656c6c6f"},
        {name: "CAFE", value: x"636166c3a9"},
        {name: "LATIN", value: x"636166e9"},
    };
    const texts = vars times encodings where encoding = utf8 compose decode
        rename {decode as value};
    call write_line{stream: output, line: to_text{count{texts}}};
    call write_line{stream: output, line: value_from{texts where name = "CAFE" project {value}}};
    call write_line{stream: output, line: to_text{count{vars times encodings join decode}}};
    call write_line{stream: output, line: to_text{encode{value: "café", encoding: utf8}}};
    call write_line{stream: output, line: to_text{encode{value: "café", encoding: latin1}}};
    call write_line{stream: output, line: decode{value: x"636166e9", encoding: latin1}};
    const sums = Relation{ {value: "€5"}, {value: "5"} } times Relation{ {encoding: latin1} };
    call write_line{stream: output, line: to_text{count{sums compose encode}}};
    call write_line{stream: output, line: to_text{encode{value: "€", encoding: latin1}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stdout(&output),
        "2\ncafé\n5\nx\"636166c3a9\"\nx\"636166e9\"\ncafé\n1\n"
    );
    assert_eq!(
        stderr(&output),
        "error: `encode` has no result for the arguments it was given\n"
    );
}

#[test]
fn a_parameters_keys_are_its_routines_contract() {
    // A `const` or `var` argument meets the parameter's keys when the call is made, a `var` or
    // `out` parameter's values as the routine gives them, and the program's parameters when it
    // starts.
    let src = r#"type alias Pairs = Relation {a: Integer, b: Integer};

function firsts{pairs: Pairs key {a}} -> Integer [
    count{pairs}
];

procedure fill{out pairs: Pairs key {a}, var more: Pairs key {b}} [
    pairs := Relation{ {a: 1, b: 1}, {a: 2, b: 1} };
    more := more union Relation{ {a: 9, b: 9} };
];

procedure spoil{var pairs: Pairs key {a}} [
    pairs := pairs union Relation{ {a: 1, b: 7} };
];

program {output, environment key {name}} [
    call write_line{stream: output, line: to_text{firsts{pairs: Relation{ {a: 1, b: 1}, {a: 2, b: 1} }}}};
    var p: Pairs;
    var m: Pairs := Relation{ {a: 5, b: 5} };
    call fill{out pairs: p, var more: m};
    call write_line{stream: output, line: to_text{count{p}} || " " || to_text{count{m}}};
    BROKEN
];
"#;
    let file = program("parameter-keys.detour", &src.replace("BROKEN", ""));
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n2 2\n");

    for broken in [
        "const n = firsts{pairs: Relation{ {a: 1, b: 1}, {a: 1, b: 2} }};",
        "var q: Pairs := Relation{ {a: 1, b: 1}, {a: 1, b: 2} }; call spoil{var pairs: q};",
        "var q: Pairs := Relation{ {a: 1, b: 1} }; call spoil{var pairs: q};",
    ] {
        let file = program(
            "broken-parameter-key.detour",
            &src.replace("BROKEN", broken),
        );
        let output = detour(&["run", &file]);
        assert_eq!(output.status.code(), Some(1), "{broken}");
        assert_eq!(stdout(&output), "2\n2 2\n", "{broken}");
        assert_eq!(
            stderr(&output),
            "error: `pairs` would have two tuples that agree on `key {a}`\n",
            "{broken}"
        );
    }
}

#[test]
fn keys_hold_of_every_value_given_and_a_broken_one_halts_the_program() {
    // Every value a variable or constant with keys is given is checked, by its declaration, an
    // assignment, a shorthand, or a call it is passed to as `var` or `out`, and every component
    // with keys a selector is given.
    let src = r#"type Polygon {
    {vertices: Relation {number: Integer, x: Integer} key {number} key {x}},
};

var names: Relation {name: Text, age: Integer} key {name} := Relation{ {name: "Ann", age: 3} };
const pairs: Relation {a: Integer, b: Integer} key {a} = Relation{ {a: 1, b: 2}, {a: 2, b: 2} };

procedure give{out t: Relation {a: Integer, b: Integer}} [
    t := Relation{ {a: 1, b: 1}, {a: 1, b: 2} };
];

program {output} [
    var t: Relation {a: Integer, b: Integer} key {a} key {b} := pairs replace {b := a};
    const p = Polygon{Relation{ {number: 1, x: 5}, {number: 2, x: 5 + 1} }};
    transaction [
        insert names {name: "Bo", age: 3};
        call write_line{stream: output, line: to_text{count{names}}};
    ];
    call write_line{stream: output, line: to_text{count{t}} || " " || to_text{count{p.vertices}}};
    BROKEN
];
"#;
    let file = program("keys.detour", &src.replace("BROKEN", ""));
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n2 2\n");

    for (broken, message) in [
        (
            r#"transaction [ insert names {name: "Ann", age: 4}; ];"#,
            "`names` would have two tuples that agree on `key {name}`",
        ),
        (
            "t := Relation{ {a: 1, b: 1}, {a: 2, b: 1} };",
            "`t` would have two tuples that agree on `key {b}`",
        ),
        (
            "call give{out t};",
            "`t` would have two tuples that agree on `key {a}`",
        ),
        (
            "var u: Relation {a: Integer} key {} := pairs project {a};",
            "`u` would have two tuples that agree on `key {}`",
        ),
        (
            "const q = Polygon{Relation{ {number: 1, x: 5}, {number: 1, x: 6} }};",
            "Polygon{vertices: Relation {number: Integer, x: Integer} { {number: 1, x: 5}, \
             {number: 1, x: 6} }} doesn't meet a constraint of `Polygon`",
        ),
    ] {
        let file = program("broken-key.detour", &src.replace("BROKEN", broken));
        let output = detour(&["run", &file]);
        assert_eq!(output.status.code(), Some(1), "{broken}");
        assert_eq!(stdout(&output), "2\n2 2\n", "{broken}");
        assert_eq!(stderr(&output), format!("error: {message}\n"), "{broken}");
    }

    // A global variable's value and a constant's are checked when they are worked out: the
    // variable's as the program starts, and the constant's the first time it is read.
    let broken = src
        .replace("BROKEN", "")
        .replace("{a: 2, b: 2}", "{a: 1, b: 3}");
    let file = program("broken-constant.detour", &broken);
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: `pairs` would have two tuples that agree on `key {a}`\n"
    );
    let broken = src.replace("BROKEN", "").replace(
        r#"Relation{ {name: "Ann", age: 3} }"#,
        r#"Relation{ {name: "Ann", age: 3}, {name: "Ann", age: 4} }"#,
    );
    let file = program("broken-global.detour", &broken);
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: `names` would have two tuples that agree on `key {name}`\n"
    );
}

#[test]
fn the_relational_chain_works_on_tuples() {
    // Each of the seven is the operation on the relation of the tuple, whose one tuple it gives;
    // `join`, `times`, and `compose` combine tuples, which can't disagree on an attribute they
    // share.
    let file = program(
        "tuple-operations.detour",
        r#"program {output} [
    const ann = {name: "Ann", legs: 4, owner: "Bo"};
    const kept = ann project {name, legs};
    call write_line{stream: output, line: to_text{kept = ann remove {owner}}};
    call write_line{stream: output, line: (ann rename {owner as keeper}).keeper};
    call write_line{stream: output, line: to_text{(ann extend {arms := legs - 4}).arms}};
    call write_line{stream: output, line: to_text{(ann replace {legs := legs - 1}).legs}};
    const wrapped = ann wrap {name, owner} as who;
    call write_line{stream: output, line: wrapped.who.owner || " " || to_text{wrapped unwrap who = ann}};
    const joined = ann join {legs: 4, color: "brown"};
    call write_line{stream: output, line: joined.color || " " || joined.name};
    call write_line{stream: output, line: to_text{(ann compose {owner: "Bo", age: 30}).age}};
    const both = {a: 1} times {b: 2};
    call write_line{stream: output, line: to_text{both.a + both.b}};
    const never = ann join {legs: 3};
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stdout(&output),
        "true\nBo\n0\n3\nBo true\nbrown Ann\n30\n3\n"
    );
    assert_eq!(
        stderr(&output),
        "error: `join` of tuples that disagree on an attribute they share has no tuple\n"
    );
}

#[test]
fn the_shorthands_take_tuples_and_update_changes_tuple_variables() {
    // A tuple where a shorthand takes a relation is the relation of it, a variable's as a
    // literal's, in `replace`'s braces too; and `update` without a restriction changes a tuple
    // variable.
    let file = program(
        "tuple-shorthands.detour",
        r#"var names: Relation {name: Text};
var owners: Relation {name: Text, pets: Relation {pet: Text}};

program {output} [
    transaction [
        insert names {name: "Ann"};
        const bo = {name: "Bo"};
        d_insert names bo;
        insert names Relation{ {name: "Cy"} };
        call write_line{stream: output, line: to_text{count{names}}};
        delete names matching {name: "Cy"};
        i_delete names matching bo;
        call write_line{stream: output, line: value_from{names}};
        owners := Relation{ {name: "Ann", pets: Relation{ {pet: "cat"} }} };
        update owners replace {insert pets {pet: "dog"}};
        call write_line{stream: output, line: to_text{count{owners ungroup pets}}};
    ];
    var t := {name: "Ann", legs: 4, pets: Relation{ {pet: "cat"} }};
    update t replace {legs := 3};
    update t replace {insert pets {pet: "fish"}};
    call write_line{stream: output, line: to_text{t.legs} || " " || to_text{count{t.pets}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "3\nAnn\n2\n3 2\n");
}

#[test]
fn a_const_argument_is_the_value_when_the_call_is_made() {
    // `a` and `b` are both `t`, but changing `b` doesn't change `a`, which keeps the value
    // `t` had when the call was made, for a Text as for an Integer, and also when `a` is an
    // `if` expression that gives `t`.
    let file = program(
        "const-and-var.detour",
        r#"procedure p{stream: WriteStream, a: Text, var b: Text} [
    b := "changed";
    call write_line{stream, line: a};
];
procedure q{stream: WriteStream, a: Integer, var b: Integer} [
    b := 2;
    if a = 1 then [ call write_line{stream, line: "one"}; ];
];
program {output} [
    var t := "original";
    call p{stream: output, a: t, var b: t};
    call write_line{stream: output, line: t};
    call p{stream: output, a: if true then t else "other", var b: t};
    var n := 1;
    call q{stream: output, a: n, var b: n};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    assert_eq!(stdout(&output), "original\nchanged\nchanged\none\n");
}

#[test]
fn arguments_are_evaluated_in_the_order_they_are_written() {
    // Named arguments can be written in any order, which is the order they are evaluated in,
    // whatever order the heading declares the parameters in.
    let file = program(
        "argument-order.detour",
        r#"procedure show{first: Text, second: Text, out joined: Text} [
    joined := first || second;
];
program {output} [
    var t := "!";
    var joined: Text;
    call show{second: "b" || t, first: t, out joined};
    call write_line{stream: output, line: joined};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(0), "{}", stderr(&output));
    assert_eq!(stdout(&output), "!b!\n");

    // So when two of them fail, the error is the first one's.
    let file = program(
        "argument-errors.detour",
        r#"procedure p{a: Approximate, b: Integer} [];
program {} [ call p{b: 1 div 0, a: 1e308 * 1e1}; ];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stderr(&output), "error: division by zero\n");
}

#[test]
fn and_and_or_evaluate_their_right_operand_only_when_needed() {
    // Neither division happens, since the left operands decide.
    let file = program(
        "short-circuit.detour",
        r#"program {output} [
    var skipped := false and 1 div 0 = 1;
    var also_skipped := true or 1 div 0 = 1;
    var vacuous := false implies 1 div 0 = 1;
    var ordered := "a" < "b" and not ("b" <= "a");
    call write_line{stream: output, line: to_text{skipped} || " " || to_text{also_skipped}};
    call write_line{stream: output, line: to_text{vacuous} || " " || to_text{ordered}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "false true\ntrue true\n");

    // Here the left operand doesn't decide, so the division happens.
    let file = program(
        "no-short-circuit.detour",
        "program {} [ var divided := true and 1 div 0 = 1; ];\n",
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stderr(&output), "error: division by zero\n");
}

#[test]
fn if_expressions_evaluate_one_branch() {
    // The temporaries and the moves through branches have to satisfy Rust's borrow checker,
    // and the division in the branch not taken must not happen.
    let file = program(
        "if-expression.detour",
        r#"program {output} [
    var name := "world";
    call write_line{stream: output, line: if name = "world" then "Hello, " || name else name};
    var other := if name < "a" then name else "someone";
    call write_line{
        stream: output,
        line: if other = name then "same" else if true then other else "never",
    };
    call write_line{stream: output, line: to_text{if 1 < 2 then 6 else 1 div 0}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "Hello, world\nsomeone\n6\n");
}

#[test]
fn if_statements_choose_a_branch() {
    // Rust's own checks of initialization and moves must agree with the checker's: `word` is
    // given a value by every branch, and `odd` is moved within one.
    let file = program(
        "if-statement.detour",
        r#"program {output} [
    var word: Text;
    const n = 7;
    if n mod 2 = 0 then [
        word := "even";
    ] else if n < 0 then [
        word := "negative";
    ] else [
        var odd := "odd";
        word := odd;
    ];
    call write_line{stream: output, line: word};
    call classify{n, out label: word};
    call write_line{stream: output, line: word};
    if word = "big" then [
        call write_line{stream: output, line: "so it is big"};
    ];
];
procedure classify{n: Integer, out label: Text} [
    if n > 5 then [ label := "big"; ] else [ label := "small"; ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "odd\nbig\nso it is big\n");
}

#[test]
fn loops_run_until_their_test_fails_or_they_break() {
    // The odd numbers up to 9 add up to 25; the second loop breaks at 3; and in the third,
    // `continue` still runs the test, which ends the loop at 3 rather than going on to 5.
    let file = program(
        "loops.detour",
        r#"program {output} [
    var i := 0;
    var total := 0;
    while i < 10 loop [
        i := i + 1;
        if i mod 2 = 0 then [ continue; ];
        total := total + i;
    ];
    var n := 0;
    loop [
        n := n + 1;
        if n = 3 then [ break; ];
    ] while true;
    var k := 0;
    loop [
        k := k + 1;
        if k < 5 then [ continue; ];
    ] while k < 3;
    var line := "";
    loop [ line := line || "ab"; ] while false;
    call write_line{stream: output, line: line};
    call write_line{stream: output, line: to_text{total} || " " || to_text{n} || " " || to_text{k}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "ab\n25 3 3\n");
}

#[test]
fn named_loops_break_and_continue_from_inner_loops() {
    // The search finds 4 * 3 = 12 as 43, leaving both loops at once. In the second part,
    // `continue outer` must run the outer loop's test, which ends it with `count` at 3; if it
    // skipped the test, `count` would reach 100 instead.
    let file = program(
        "named-loops.detour",
        r#"program {output} [
    var found := 0;
    var i := 0;
    while i < 10 loop as rows [
        i := i + 1;
        var j := 0;
        while j < 10 loop [
            j := j + 1;
            if j > i then [ continue rows; ];
            if i * j = 12 then [
                found := i * 10 + j;
                break rows;
            ];
        ];
    ];
    var count := 0;
    loop as outer [
        count := count + 1;
        loop [
            if count < 100 then [ continue outer; ];
            break;
        ] while true;
    ] while count < 3;
    call write_line{stream: output, line: to_text{found} || " " || to_text{count}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "43 3\n");
}

#[test]
fn problems_are_reported_with_their_positions() {
    let file = program(
        "mistake.detour",
        "program {output} [ call write_lime{stream: output, line: \"x\"}; ];\n",
    );

    for command in ["check", "build", "run"] {
        let output = detour(&[command, &file]);
        assert_eq!(output.status.code(), Some(1), "{command}");
        assert_eq!(
            stderr(&output),
            format!("{file}:1:25: error: there is no procedure named `write_lime`\n"),
            "{command}"
        );
        assert_eq!(stdout(&output), "", "{command}");
    }
    assert!(!scratch().join("mistake").exists());
}

#[test]
fn a_correct_program_checks_quietly() {
    let output = detour(&["check", HELLO]);
    assert!(output.status.success());
    assert_eq!(stderr(&output), "");
}

#[test]
fn misuse_is_reported() {
    for args in [
        &[][..],
        &["check"],
        &["frobnicate", HELLO],
        &["check", "--release", HELLO],
    ] {
        let output = detour(args);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert!(stderr(&output).starts_with("detour: usage:"), "{args:?}");
    }

    let output = detour(&["check", "no-such-file.detour"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(stderr(&output).starts_with("detour: couldn't read no-such-file.detour"));
}

#[test]
fn functions_compute_results() {
    // Recursion, overloads by type, a Text result, a call of a prelude function by name, and
    // arguments written out of order.
    let file = program(
        "functions.detour",
        r#"function factorial{n: Integer} -> Integer [
    if n <= 1 then 1 else n * factorial{n - 1}
];
function twice{n: Integer} -> Integer [ n * 2 ];
function twice{t: Text} -> Text [ t || t ];
function shout{line: Text, times: Integer} -> Text [
    var loud := line || "!";
    if times > 1 then shout{line: loud, times: times - 1} else loud
];
function minus{big: Integer, small: Integer} -> Integer [ big - small ];
program {output} [
    call write_line{stream: output, line: twice{"ab"}};
    call write_line{stream: output, line: shout{times: 3, line: "hey"}};
    call write_line{stream: output, line: to_text{factorial{5}} || " " || to_text{twice{n: 10}}};
    call write_line{
        stream: output,
        line: to_text{add{left: 1, right: 2}} || " " || to_text{minus{small: 1, big: 4}},
    };
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "abab\nhey!!!\n120 20\n3 3\n");
}

#[test]
fn a_runtime_error_in_a_function_ends_the_program() {
    let file = program(
        "function-error.detour",
        r#"function share{total: Integer, people: Integer} -> Integer [ total div people ];
program {output} [
    call write_line{stream: output, line: "before"};
    var each := share{total: 10, people: 0};
    call write_line{stream: output, line: "after"};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "before\n");
    assert_eq!(stderr(&output), "error: division by zero\n");
}

#[test]
fn functions_are_values() {
    // A function's name alone is the relation it defines, called for each tuple that gives it
    // its parameters, and for every value of a parameter's type that nothing gives, where there
    // are finitely many. Where the result is there already, the tuples kept are those that
    // agree with it, so the left operand of the last `and` has no tuples, and its right operand
    // is never evaluated.
    let file = program(
        "function-values.detour",
        r#"function area{width: Integer, height: Integer} -> Integer [ width * height ];
function xor{a: Boolean, b: Boolean} -> Boolean [ a <> b ];
function pick{flag: Boolean, n: Integer} -> Integer [ if flag then n else 0 - n ];
function size{r: Relation {a: Boolean}} -> Integer [ count{r} ];
program {output} [
    const sizes = Relation{ {width: 2, height: 3}, {width: 4, height: 5} };
    const areas = area and sizes;
    const sixes = sizes and (area and Relation{ {area: 6} });
    const picked = Relation{ {n: 5} } and pick;
    const wrong = Relation{ {width: 2, height: 3, area: 7} };
    const never = (wrong and area) and (1 div 0 = 1);
    call write_line{stream: output, line: to_text{count{areas}} || " " || to_text{count{sixes}}};
    call write_line{stream: output, line: to_text{count{sizes compose area}}};
    call write_line{stream: output, line: to_text{count{xor}} || " " || to_text{count{picked}}};
    call write_line{stream: output, line: to_text{count{size}} || " " || to_text{count{never}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2 1\n2\n4 2\n4 0\n");

    // Approximates are finitely many, but too many to go through.
    let file = program(
        "too-many.detour",
        r#"function half{x: Approximate} -> Approximate [ x / 2e0 ];
program {} [ var n := count{half}; ];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: there are more than 4294967296 values of Approximate, too many to go through\n"
    );
}

#[test]
fn tuples_are_values() {
    let file = program(
        "tuples.detour",
        r#"program {output} [
    const p = {y: "up", x: 1};
    var q: Tuple {y: Text, x: Integer} := {y: "up", x: 1};
    const r = Relation{ {at: p}, {at: {x: 2, y: "down"}}, {at: q} };
    call write_line{stream: output, line: to_text{p = q}};
    call write_line{stream: output, line: to_text{{} = {}}};
    call write_line{stream: output, line: to_text{count{r} = 2}};
    const pick = value_from{Relation{ {t: p} }};
    call write_line{stream: output, line: to_text{pick = p and pick <> {x: 2, y: "up"}}};
    call write_line{stream: output, line: to_text{{inner: {deep: Relation{ {n: 1} }}} = {inner: {deep: Relation{ {n: 1} }}}}};
    call write_line{stream: output, line: to_text{count{r where at = {x: 2, y: "down"}} = 1}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\ntrue\ntrue\n");

    // A function of a tuple type with finitely many values is a relation with a tuple for each.
    let file = program(
        "tuple_functions.detour",
        r#"function on{t: Tuple {b: Boolean}} -> Boolean [ t = {b: true} ];
function unit{t: Tuple {}} -> Boolean [ t = {} ];
function same{p: Tuple {a: Boolean, b: Boolean}} -> Tuple {a: Boolean, b: Boolean} [ p ];
program {output} [
    call write_line{stream: output, line: to_text{count{on} = 2}};
    call write_line{stream: output, line: to_text{count{on where on} = 1}};
    call write_line{stream: output, line: to_text{count{unit} = 1}};
    call write_line{stream: output, line: to_text{count{same} = 4}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\n");

    // A tuple's attributes are read with a point, in a routine and in each tuple of a relation.
    let file = program(
        "tuple_attributes.detour",
        r#"function legs_of{pet: Tuple {name: Text, legs: Integer}} -> Integer [ pet.legs ];
program {output} [
    const p = {name: "Rex", legs: 4, at: {x: 1, y: 2}, flag: true, pets: Relation{ {n: 1}, {n: 2} }};
    call write_line{stream: output, line: to_text{p.legs = 4}};
    call write_line{stream: output, line: to_text{p.at.y - p.at.x = 1}};
    call write_line{stream: output, line: to_text{p.flag and count{p.pets} = 2}};
    call write_line{stream: output, line: p.name || "!"};
    const pets = Relation{ {name: "Rex", legs: 4, owner: "Ann"}, {name: "Tweety", legs: 2, owner: "Bo"} };
    const owners = pets wrap {name, owner} as who extend {owner := who.owner} project {owner};
    call write_line{stream: output, line: to_text{count{owners} = 2}};
    call write_line{stream: output, line: to_text{legs_of{pet: {name: "Tweety", legs: 2}} = 2 and {a: 5}.a = 5}};
    call write_line{stream: output, line: to_text{count{pets wrap {name, owner} as who where who.owner = "Bo"} = 1}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "true\ntrue\ntrue\nRex!\ntrue\ntrue\ntrue\n"
    );

    // `in` asks whether a relation has a tuple, as `Relation{p} <= r` does.
    let file = program(
        "membership.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    const p = {legs: 4, name: "Rex"};
    call write_line{stream: output, line: to_text{p in pets}};
    call write_line{stream: output, line: to_text{not {name: "Rex", legs: 3} in pets}};
    call write_line{stream: output, line: to_text{{name: "Tweety", legs: 2} in pets where legs < 3}};
    call write_line{stream: output, line: to_text{{} in true and not ({} in false)}};
    const wrapped = pets wrap {name, legs} as pet;
    call write_line{stream: output, line: to_text{count{wrapped where pet in pets} = 2}};
    call write_line{stream: output, line: to_text{(p in pets) = (Relation{p} <= pets)}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\ntrue\ntrue\n");

    // A value is in a relation with one attribute when a tuple has it, a value of a subtype of
    // the attribute's type included.
    let file = program(
        "value_membership.detour",
        r#"program {output, input} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    call write_line{stream: output, line: to_text{4 in pets project {legs}}};
    call write_line{stream: output, line: to_text{not ("Cy" in pets project {name})}};
    const streams = Relation {s: Stream} { {s: output} };
    call write_line{stream: output, line: to_text{output in streams and not (input in streams)}};
    const at = Relation{ {t: {a: 1}} };
    call write_line{stream: output, line: to_text{{a: 1} in at and not ({a: 2} in at)}};
    call write_line{stream: output, line: to_text{count{pets where name in Relation{ {n: "Rex"} }} = 1}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\ntrue\n");

    // A relation literal's tuples can be any tuples, not only literals.
    let file = program(
        "tuples_in_relations.detour",
        r#"function pet{name: Text} -> Tuple {name: Text, legs: Integer} [ {name, legs: 4} ];
program {output} [
    const p = {a: 1, b: 2};
    const typed = Relation {a: Integer, b: Integer} {p, {a: 3, b: 4}};
    const pets = Relation{ {name: "Tweety", legs: 2}, pet{name: "Rex"} };
    call write_line{stream: output, line: to_text{count{Relation{p}} = 1 and Relation{p} <= typed}};
    call write_line{stream: output, line: to_text{count{pets where legs = 4} = 1}};
    call write_line{stream: output, line: to_text{not (Relation{ {a: 9, b: 9} } <= typed)}};
    call write_line{stream: output, line: to_text{count{Relation{p, p, {b: 2, a: 1}}} = 1}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\n");
}

#[test]
fn an_alias_is_the_type_it_stands_for() {
    let file = program(
        "aliases.detour",
        r#"type alias Pets = Relation {name: Text, legs: Integer};
type alias Legs = Integer;
type alias Owners = Relation {owner: Text, pets: Pets};
type alias Flag = Boolean;
type alias Animals = Pets;

function four{pets: Pets} -> Legs [ count{pets where legs = 4} ];
function both{f: Flag, g: Boolean} -> Flag [ f and g ];

program {output} [
    var pets: Pets := Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    var same: Animals := pets;
    var owners: Owners := Relation{ {owner: "Ann", pets: pets} };
    call write_line{stream: output, line: to_text{four{pets: same} = 1}};
    call write_line{stream: output, line: to_text{count{owners ungroup pets} = 2}};
    call write_line{stream: output, line: to_text{both{f: true, g: true}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\n");
}

#[test]
fn a_program_reads_its_environment() {
    // The example writes the home directory, or says there is none.
    let example = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/environment.detour"
    );
    let home = OsStr::new("/home/ann");
    let output = detour_with_environment(&["run", example], &[("HOME", home)], &[]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "/home/ann\n");
    let output = detour_with_environment(&["run", example], &[], &["HOME"]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "HOME isn't set\n");

    // Only on Unix can a variable's value be bytes that aren't UTF-8.
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let latin = OsStr::from_bytes(b"/home/caf\xe9");
        let output = detour_with_environment(&["run", example], &[("HOME", latin)], &[]);
        assert!(output.status.success(), "{}", stderr(&output));
        assert_eq!(stdout(&output), "HOME isn't UTF-8\n");
    }

    // Each name is there once, with the bytes of its value, which decoding as UTF-8 leaves out
    // where they aren't UTF-8. A program's routines can take the environment as the prelude's
    // `Environment`.
    let file = program(
        "environment.detour",
        r#"function detours{variables: Environment} -> Environment [
    variables where (name = "DETOUR_TEXT" or name = "DETOUR_BYTES")
];

program {output, environment} [
    const ours = detours{variables: environment};
    call write_line{stream: output, line: to_text{count{environment where name = "DETOUR_TEXT"}}};
    call write_line{stream: output, line: to_text{tuple_from{environment where name = "DETOUR_TEXT"}.value}};
    call write_line{stream: output, line: to_text{count{ours times encodings where encoding = utf8 compose decode}}};
    call write_line{stream: output, line: to_text{count{ours}}};
];
"#,
    );
    let mut set = vec![("DETOUR_TEXT", OsStr::new("yes"))];
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        set.push(("DETOUR_BYTES", OsStr::from_bytes(b"caf\xe9")));
    }
    #[cfg(unix)]
    let expected = "1\nx\"796573\"\n1\n2\n";
    #[cfg(not(unix))]
    let expected = "1\nx\"796573\"\n1\n1\n";
    let output = detour_with_environment(&["run", &file], &set, &[]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), expected);
}

#[test]
fn a_programs_heading_can_leave_types_to_the_prelude() {
    let file = program(
        "short_heading.detour",
        r#"program {var exit_code, output} [
    call write_line{stream: output, line: "short"};
    exit_code := ExitCode{3};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
    assert_eq!(stdout(&output), "short\n");
}

#[test]
fn exists_says_whether_a_relation_has_tuples() {
    let file = program(
        "exists.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    call write_line{stream: output, line: to_text{exists{pets where legs = 4}}};
    call write_line{stream: output, line: to_text{not exists{pets where legs = 3}}};
    call write_line{stream: output, line: to_text{exists{pets project {}}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\n");
}

#[test]
fn value_from_takes_the_value_out_of_a_relation() {
    let file = program(
        "value_from.detour",
        r#"program {output} [
    const t = value_from{Relation{ {line: "hi"} }};
    const n = value_from{Relation{ {n: 40} }} + 1;
    const r = value_from{Relation{ {inner: Relation{ {a: 1}, {a: 2} }} }};
    const same = value_from{Relation{ {x: 1} }} = value_from{Relation{ {y: 1} }};
    const flag = value_from{Relation{ {b: true} }};
    call write_line{stream: output, line: to_text{t = "hi"}};
    call write_line{stream: output, line: to_text{n = 41}};
    call write_line{stream: output, line: to_text{count{r} = 2}};
    call write_line{stream: output, line: to_text{same and flag}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\n");

    // A relation with more than one tuple, or none, has no single value.
    let file = program(
        "value_from_two.detour",
        r#"program {} [
    const pets = Relation{ {name: "Ann"}, {name: "Bo"} };
    var n := count{Relation{ {n: value_from{pets}} }};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: `value_from` of a relation with more than one tuple has no single value\n"
    );
    let file = program(
        "value_from_none.detour",
        r#"program {} [
    var n := value_from{Relation{ {n: 1} } where n = 2};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: `value_from` of a relation with no tuples has no value\n"
    );
}

#[test]
fn tuple_from_takes_the_only_tuple_out_of_a_relation() {
    let file = program(
        "tuple_from.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    const rex = tuple_from{pets where name = "Rex"};
    call write_line{stream: output, line: to_text{rex = {legs: 4, name: "Rex"}}};
    call write_line{stream: output, line: to_text{rex.legs = 4}};
    call write_line{stream: output, line: to_text{tuple_from{true} = {}}};
    call write_line{stream: output, line: to_text{rex in pets}};
    call write_line{stream: output, line: to_text{tuple_from{Relation{rex}} = rex}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\ntrue\n");

    // A relation with more than one tuple, or none, has no single tuple.
    for (name, relation, error) in [
        (
            "tuple_from_two",
            "pets",
            "more than one tuple has no single tuple",
        ),
        (
            "tuple_from_none",
            "pets where name = \"Cy\"",
            "no tuples has no tuple",
        ),
    ] {
        let file = program(
            &format!("{name}.detour"),
            &format!(
                "program {{}} [
    const pets = Relation{{ {{name: \"Ann\"}}, {{name: \"Bo\"}} }};
    var name := tuple_from{{{relation}}}.name;
];
"
            ),
        );
        let output = detour(&["run", &file]);
        assert_eq!(output.status.code(), Some(1), "{name}");
        assert_eq!(
            stderr(&output),
            format!("error: `tuple_from` of a relation with {error}\n")
        );
    }
}

#[test]
fn a_loop_with_no_condition_runs_until_a_break() {
    let file = program(
        "bare_loop.detour",
        r#"program {output} [
    var n := 0;
    loop [
        n := n + 1;
        if n mod 2 = 0 then [ continue; ];
        call write_line{stream: output, line: to_text{n}};
        if n >= 9 then [ break; ];
    ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "1\n3\n5\n7\n9\n");
}

#[test]
fn programs_read_and_write_the_standard_streams() {
    let file = program(
        "streams.detour",
        r#"program {input, output, error} [
    var lines := 0;
    loop [
        var line: Relation {line: Text};
        call read_line{stream: input, out line};
        if count{line} = 0 then [ break; ];
        call write_line{stream: output, line: value_from{line}};
        lines := lines + 1;
    ];
    call write{stream: output, text: "done"};
    call write_line{stream: error, line: "finished after " || to_text{lines} || " lines"};
];
"#,
    );
    // The last line needn't end with a line break, and a carriage return before a line feed is
    // part of the line break.
    let output = detour_with_input(&["run", &file], "one\ntwo\r\nthree");
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "one\ntwo\nthree\ndone");
    assert_eq!(stderr(&output), "finished after 3 lines\n");
}

#[test]
fn relations_hold_streams() {
    // Two streams are equal when they name the same stream, so the relation holds two tuples,
    // and a stream taken out of one is written to.
    let file = program(
        "stream_relations.detour",
        r#"program {output, error} [
    const streams = Relation{ {s: output}, {s: error}, {s: output} };
    call write_line{stream: value_from{streams where s = error}, line: "to standard error"};
    call write_line{stream: output, line: to_text{count{streams}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stderr(&output), "to standard error\n");
    assert_eq!(stdout(&output), "2\n");
}

#[test]
fn procedure_values_are_called_with_the_rest_of_their_arguments() {
    // `greet` has two of `say`'s arguments bound, and is passed to `twice`, which calls it
    // twice; `write_line` is a built-in made a value; a relation holds two handlers, of which
    // two bound alike are one value; and values bound alike in any order are equal.
    let file = program(
        "procedure-values.detour",
        r#"var handlers: Relation {name: Text, handler: Procedure {count: Integer}};
program {output} [
    const greet = say{stream: output, greeting: "Hello"};
    call greet{name: "Ann"};
    call twice{action: greet, name: "Bo"};
    const shout = write_line{stream: output};
    call shout{line: "LOUD"};
    transaction [
        handlers := Relation{
            {name: "a", handler: report{stream: output, label: "A"}},
            {name: "b", handler: report{stream: output, label: "B"}},
            {name: "c", handler: report{stream: output, label: "A"}},
        };
        const chosen = value_from{handlers where name = "b" project {handler}};
        call chosen{count: 2};
        call write_line{stream: output, line: to_text{count{handlers project {handler}}}};
    ];
    call write_line{stream: output, line: to_text{greet = say{greeting: "Hello", stream: output}}};
];
procedure say{stream: WriteStream, greeting: Text, name: Text} [
    call write_line{stream, line: greeting || ", " || name || "."};
];
procedure twice{action: Procedure {name: Text}, name: Text} [
    call action{name};
    call action{name: name || " again"};
];
procedure report{stream: WriteStream, label: Text, count: Integer} [
    call write_line{stream, line: label};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "Hello, Ann.\nHello, Bo.\nHello, Bo again.\nLOUD\nB\n2\ntrue\n"
    );
}

#[test]
fn global_variables_keep_their_values_between_transactions() {
    // `left` goes from 3 to 2, and `bump` adds 2 to it, making 4, there are two names, and
    // `show`'s own `left` hides the global one.
    let file = program(
        "globals.detour",
        r#"var left: Integer := 3;
var names: Relation {name: Text};
var done: Boolean;
var greeting := "hi " || "there";
program {output} [
    transaction [
        left := left - 1;
        names := names union Relation{ {name: "Ann"}, {name: "Bo"} };
        call bump{by: left};
        done := count{names} = 2;
    ];
    call show{stream: output};
    transaction [
        call write_line{
            stream: output,
            line: to_text{done} || " " || to_text{left} || " " || to_text{count{names}},
        };
    ];
];
procedure bump{by: Integer} [
    transaction [ left := left + by; ];
];
procedure show{stream: WriteStream} [
    transaction [
        call write_line{stream, line: greeting};
        var left := "hidden";
        call write_line{stream, line: left};
    ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "hi there\nhidden\ntrue 4 2\n");
}

#[test]
fn a_transaction_runs_its_block_until_its_end_or_a_commit() {
    let file = program(
        "transactions.detour",
        r#"program {output} [
    transaction [
        call write_line{stream: output, line: "inside"};
        var n := 0;
        loop [
            n := n + 1;
            if n = 3 then [ break; ];
        ];
        call write_line{stream: output, line: to_text{n}};
        if n = 3 then [ commit; ];
        call write_line{stream: output, line: "never"};
    ];
    call write_line{stream: output, line: "after"};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "inside\n3\nafter\n");
}

#[test]
fn relations_compare_as_sets_of_tuples() {
    let file = program(
        "comparisons.detour",
        r#"program {output} [
    const a = Relation{ {n: 1}, {n: 2} };
    const b = Relation{ {n: 2}, {n: 1} };
    const c = Relation{ {n: 1}, {n: 2}, {n: 3} };
    call write_line{stream: output, line: to_text{a = b}};
    call write_line{stream: output, line: to_text{not (a <> b)}};
    call write_line{stream: output, line: to_text{a <= c and a <= b}};
    call write_line{stream: output, line: to_text{a < c and not (a < b)}};
    call write_line{stream: output, line: to_text{c >= a and c > a and not (c > c)}};
    call write_line{stream: output, line: to_text{false < true and false <= false and not (true < false)}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\ntrue\ntrue\n");
}

#[test]
fn aggregates_work_on_an_attribute_named_after_them() {
    // Each tuple's value counts, so Ann's and Cy's 4 legs are both in the sum. Sums and averages
    // of Approximates are exact, rounded once. With `image`, they summarize each tuple's group.
    let file = program(
        "aggregates.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 4} };
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Zed"} };
    const owned = Relation{ {name: "Ann", qty: 2, price: 3}, {name: "Ann", qty: 1, price: 4}, {name: "Bo", qty: 5, price: 1} };
    const totals = owners extend {total := sum{image owned extend {sum := qty * price}}};
    const mean = avg{Relation{ {k: 1, avg: 1e16}, {k: 2, avg: 1e0}, {k: 3, avg: 1e0} }};
    call write_line{stream: output, line: to_text{sum{pets rename {legs as sum}}}};
    call write_line{stream: output, line: to_text{max{pets rename {legs as max}}}};
    call write_line{stream: output, line: to_text{value_from{totals where name = "Ann" project {total}}}};
    call write_line{stream: output, line: to_text{value_from{totals where name = "Zed" project {total}}}};
    call write_line{stream: output, line: min{pets rename {name as min}}};
    call write_line{stream: output, line: to_text{all{pets extend {all := legs > 0}}}};
    call write_line{stream: output, line: to_text{any{pets extend {any := legs = 2}}}};
    call write_line{stream: output, line: to_text{mean}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "10\n4\n10\n0\nAnn\ntrue\ntrue\n3.333333333333334e15\n"
    );

    // `per` says the same more briefly.
    let file = program(
        "per.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 4} };
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Zed"} };
    const owned = Relation{ {name: "Ann", qty: 2, price: 3}, {name: "Ann", qty: 1, price: 4}, {name: "Bo", qty: 5, price: 1} };
    const totals = owners extend {total := sum{qty * price per image owned}};
    call write_line{stream: output, line: to_text{sum{legs per pets}}};
    call write_line{stream: output, line: to_text{max{legs per pets where name <> "Ann"}}};
    call write_line{stream: output, line: to_text{value_from{totals where name = "Ann" project {total}}}};
    call write_line{stream: output, line: to_text{value_from{totals where name = "Zed" project {total}}}};
    call write_line{stream: output, line: min{name per pets}};
    call write_line{stream: output, line: to_text{all{legs > 0 per pets}}};
    call write_line{stream: output, line: to_text{any{legs = 2 per pets}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "10\n4\n10\n0\nAnn\ntrue\ntrue\n");

    // The greatest or least of no tuples has no value.
    let file = program(
        "no-max.detour",
        r#"program {} [ var greatest := max{Relation {max: Integer} {}}; ];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: `max` of a relation with no tuples has no value\n"
    );
}

#[test]
fn where_keeps_the_tuples_its_condition_holds_for() {
    // The condition takes the comparisons and the logical operators, and an operation on
    // relations after it applies to the result. `and` in a condition skips its right operand
    // where its left is false, so nothing is divided by zero.
    let file = program(
        "where.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 0}, {name: "Di", legs: 4} };
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Zed"} };
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"} };
    call write_line{stream: output, line: to_text{count{pets where legs = 4}}};
    call write_line{stream: output, line: to_text{count{pets where legs = 4 or legs = 0 project {name}}}};
    call write_line{stream: output, line: to_text{count{pets where legs > 0 where name <> "Ann"}}};
    call write_line{stream: output, line: to_text{count{owners where count{image owned} > 1}}};
    call write_line{stream: output, line: to_text{count{pets where legs <> 0 and 10 div legs > 1}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n3\n2\n1\n3\n");
}

#[test]
fn image_takes_the_image_in_the_tuple_in_scope() {
    let file = program(
        "image.detour",
        r#"program {output} [
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Cy"} };
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"} };
    const counted = owners extend {pets := count{image owned}};
    call write_line{stream: output, line: to_text{value_from{counted where name = "Ann" project {pets}}}};
    call write_line{stream: output, line: to_text{value_from{counted where name = "Cy" project {pets}}}};
    call write_line{stream: output, line: to_text{count{owners extend {pets := image owned} ungroup pets}}};
    call write_line{stream: output, line: to_text{count{owners extend {any := image (owned project {name})} project {any}}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n0\n3\n2\n");
}

#[test]
fn implies_takes_any_relations() {
    // `r implies s` keeps the tuples given it that don't match `r`, or match `s` too, and
    // evaluates `s` only where some match `r`, so the division never happens.
    let file = program(
        "implies.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "dog"}, {name: "Cy", pet: "fish"} };
    const ann = Relation{ {name: "Ann"} };
    call write_line{stream: output, line: to_text{count{pets and (Relation{ {pet: "cat"} } implies ann)}}};
    call write_line{stream: output, line: to_text{count{pets and (Relation{ {pet: "dog"} } implies ann)}}};
    call write_line{
        stream: output,
        line: to_text{count{Relation{ {name: "Zed", pet: "cat"} } and (Relation{ {pet: "dog"} } implies (1 div 0 = 1))}},
    };
    call write_line{stream: output, line: to_text{count{Relation{ {f: true} } implies Relation{ {f: false} }}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "3\n2\n1\n1\n");
}

#[test]
fn unions_and_xor() {
    let file = program(
        "unions.detour",
        r#"program {output} [
    const a = Relation{ {n: 1}, {n: 2} };
    const b = Relation{ {n: 2}, {n: 3} };
    const c = Relation{ {n: 3}, {n: 4} };
    const flags = Relation{ {f: true} };
    call write_line{stream: output, line: to_text{count{a union b}}};
    call write_line{stream: output, line: to_text{count{a d_union c}}};
    call write_line{stream: output, line: to_text{count{xunion{a, b, c}}}};
    call write_line{stream: output, line: to_text{value_from{a and (a xor b)}}};
    call write_line{stream: output, line: to_text{count{a and (flags xor Relation{ {f: false} })}}};
    call write_line{stream: output, line: to_text{true xor false} || " " || to_text{xor{true, true, true}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "3\n4\n2\n1\n4\ntrue true\n");

    // `d_union`'s operands may not have a tuple in common.
    let file = program(
        "d-union.detour",
        r#"program {} [
    var n := count{Relation{ {n: 1}, {n: 2} } d_union Relation{ {n: 2} }};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: `d_union` can't take a tuple that more than one of its operands has\n"
    );
}

#[test]
fn tclose_follows_chains_of_tuples() {
    let file = program(
        "tclose.detour",
        r#"program {output} [
    const parent = Relation{ {up: "Ann", down: "Bo"}, {up: "Bo", down: "Cy"}, {up: "Cy", down: "Di"} };
    call write_line{stream: output, line: to_text{count{parent tclose}}};
    call write_line{stream: output, line: to_text{count{parent tclose join Relation{ {up: "Ann"} }}}};
    call write_line{stream: output, line: to_text{count{parent join Relation{ {up: "Ann"} } tclose}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "6\n3\n1\n");
}

#[test]
fn not_and_or_take_any_relations() {
    // `not` keeps what the join around it gives it that its operand doesn't have, or goes
    // through every value of a type with finitely many, and `or` is the union of its operands,
    // with every value of each attribute an operand lacks.
    let file = program(
        "not-or.detour",
        r#"function area{width: Integer, height: Integer} -> Integer [ width * height ];
function xor{a: Boolean, b: Boolean} -> Boolean [ a <> b ];
program {output} [
    const nums = Relation{ {a: 1}, {a: 2}, {a: 3} };
    const one = Relation{ {a: 1} };
    const flags = Relation{ {f: true} };
    const sizes = Relation{ {width: 2, height: 3, area: 7}, {width: 2, height: 3, area: 6} };
    call write_line{stream: output, line: to_text{count{nums and not one}}};
    call write_line{stream: output, line: to_text{count{nums and (one or Relation{ {a: 3} })}}};
    call write_line{stream: output, line: to_text{count{not flags}}};
    call write_line{stream: output, line: to_text{count{nums and (one or flags)}}};
    call write_line{stream: output, line: to_text{value_from{(sizes and not area) project {area}}}};
    call write_line{stream: output, line: to_text{count{not xor}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n2\n1\n4\n7\n4\n");
}

#[test]
fn a_routine_can_share_its_name_with_a_variable() {
    // Functions and procedures have names of their own kind, apart from variables'.
    let file = program(
        "shared-names.detour",
        r#"function size{size: Integer} -> Integer [ size + 1 ];
procedure show{stream: WriteStream, show: Text} [ call write_line{stream, line: show}; ];
program {output} [
    var show := "x";
    var size := 2;
    call show{stream: output, show};
    call write_line{stream: output, line: to_text{size{size}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "x\n3\n");
}

#[test]
fn relations_are_values() {
    // Equal tuples are one, so `people` has two tuples and `numbers` two, and TABLE_DEE has one.
    let file = program(
        "relations.detour",
        r#"function twice{r: Relation {a: Integer}} -> Integer [ count{r} * 2 ];
program {output} [
    const people = Relation{ {name: "Ann", age: 3}, {name: "Bo", age: 5}, {name: "Ann", age: 3} };
    var none := Relation {name: Text} {};
    var numbers: Relation {a: Integer} := Relation{ {a: 1}, {a: 2}, {a: 1 + 1} };
    call write_line{stream: output, line: to_text{count{people}}};
    call write_line{stream: output, line: to_text{count{none}}};
    call write_line{stream: output, line: to_text{twice{numbers}}};
    call write_line{stream: output, line: to_text{count{Relation{ {} }}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n0\n4\n1\n");

    // The relations with no attributes are the Booleans: `true` has one tuple, and `false` none.
    let file = program(
        "booleans-are-relations.detour",
        r#"program {output} [
    var b: Boolean := Relation{ {} };
    var r: Relation {} := false;
    call write_line{stream: output, line: to_text{count{true}}};
    call write_line{stream: output, line: to_text{count{r}}};
    call write_line{stream: output, line: to_text{b and not r}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "1\n0\ntrue\n");

    // An attribute's values can be relations; equal ones are the same value, however they were
    // written, so Ann's two tuples are one.
    let file = program(
        "relation-valued.detour",
        r#"program {output} [
    const cats = Relation{ {pet: "cat"} };
    const owners = Relation{
        {name: "Ann", pets: cats},
        {name: "Ann", pets: Relation{ {pet: "cat"} }},
        {name: "Bo", pets: Relation {pet: Text} {}},
    };
    call write_line{stream: output, line: to_text{count{owners}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n");

    // Grouping gathers each owner's pets into one relation, and ungrouping spreads them out
    // again, which gives back the relation grouped.
    let file = program(
        "regrouped.detour",
        r#"function same{a: Relation {name: Text, pet: Text}, b: Relation {name: Text, pet: Text}} -> Integer [
    count{a} * 10 + count{b}
];
program {output} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"} };
    const owners = owned group {pet} as pets;
    call write_line{stream: output, line: to_text{count{owners}}};
    call write_line{stream: output, line: to_text{same{a: owned, b: owners ungroup pets}}};
    call write_line{stream: output, line: to_text{owners ungroup pets = owned}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n33\ntrue\n");

    // Wrapping gathers attributes into a tuple in each tuple, and unwrapping spreads it out
    // again, which gives back the relation wrapped.
    let file = program(
        "rewrapped.detour",
        r#"program {output} [
    const pets = Relation{ {name: "Rex", legs: 4, owner: "Ann"}, {name: "Tweety", legs: 2, owner: "Ann"} };
    const wrapped = pets wrap {name, owner} as who;
    call write_line{stream: output, line: to_text{count{wrapped} = 2}};
    call write_line{stream: output, line: to_text{count{wrapped where who = {name: "Rex", owner: "Ann"}} = 1}};
    call write_line{stream: output, line: to_text{wrapped unwrap who = pets}};
    call write_line{stream: output, line: to_text{pets wrap {name} as n wrap {n, legs} as m unwrap m unwrap n = pets}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "true\ntrue\ntrue\ntrue\n");

    // Projecting keeps attributes, removing drops them, and renaming swaps two names at once.
    // A relation with no attributes left is a Boolean: whether there were tuples.
    let file = program(
        "projected.detour",
        r#"function people{r: Relation {name: Text}} -> Integer [ count{r} ];
program {output} [
    const owned = Relation{
        {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"},
        {name: "Cy", pet: "cat"},
    };
    const kinds = owned project {pet as kind};
    const swapped = owned rename {name as pet, pet as name};
    call write_line{stream: output, line: to_text{count{kinds}}};
    call write_line{stream: output, line: to_text{people{owned remove {pet}}}};
    call write_line{stream: output, line: to_text{count{swapped project {name}}}};
    call write_line{stream: output, line: to_text{owned remove {name, pet} and not Relation {a: Integer} {} project {}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n3\n2\ntrue\n");

    // `extend` and `replace` compute values from each tuple's attributes, and from variables.
    // The data is chosen so that a wrong value changes a count: doubled legs are 8 and 4, two
    // values; only Ann has more than two legs; and the names made into Texts are three.
    let file = program(
        "extended.detour",
        r#"program {output} [
    const extra = 1;
    const owned = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 2} };
    const doubled = owned extend {twice := legs * 2 * extra} project {twice};
    const many = owned replace {name := if legs > 2 then "many" else "few"} project {name};
    const marked = owned replace {legs := name || "!"} project {legs};
    call write_line{stream: output, line: to_text{count{doubled}}};
    call write_line{stream: output, line: to_text{count{many}}};
    call write_line{stream: output, line: to_text{count{marked}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n2\n3\n");

    // A Boolean extends into a relation, values can be relations, and a value can need
    // temporaries of its own, as a relation chosen by `if` and passed to `count` does.
    let file = program(
        "extended-relations.detour",
        r#"program {output} [
    const owned = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2} };
    const booleans = count{true extend {a := 1}} * 10 + count{false extend {a := 1}};
    const pets = owned
        extend {pets := Relation{ {pet: name}, {pet: "cat"} }}
        replace {pets := count{pets}}
        project {pets};
    const chosen = owned
        extend {n := count{if legs > 2 then owned else Relation {legs: Integer, name: Text} {}}}
        project {n};
    call write_line{stream: output, line: to_text{booleans}};
    call write_line{stream: output, line: to_text{count{pets}}};
    call write_line{stream: output, line: to_text{count{chosen}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "10\n1\n2\n");

    // An error computing a value ends the program, like any other.
    let file = program(
        "extend-errors.detour",
        "program {} [ const r = Relation{ {a: 0} } extend {b := 1 div a}; ];\n",
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stderr(&output), "error: division by zero\n");

    // Joins match tuples on the attributes their operands share: the fish has no owner, and
    // only Ann has an age. `compose` drops what it joins on, so both owners' cats have 4 legs.
    let file = program(
        "joined.detour",
        r#"program {output} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "cat"} };
    const legs = Relation{ {pet: "cat", legs: 4}, {pet: "fish", legs: 0} };
    const ages = Relation{ {name: "Ann", age: 30} };
    call write_line{stream: output, line: to_text{count{owned join legs}}};
    call write_line{stream: output, line: to_text{count{join{legs, owned, ages}}}};
    call write_line{stream: output, line: to_text{count{owned compose legs}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n1\n2\n");

    // `times` pairs every tuple with every other, `intersect` keeps the tuples in both, and
    // Booleans combine as the relations they are.
    let file = program(
        "multiplied.detour",
        r#"program {output} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "cat"} };
    const product = owned times Relation{ {x: 1}, {x: 2} };
    const both = owned intersect Relation{ {name: "Bo", pet: "cat"}, {name: "Cy", pet: "cat"} };
    const booleans = not true times false and true intersect true;
    call write_line{stream: output, line: to_text{count{product}}};
    call write_line{stream: output, line: to_text{count{both}}};
    call write_line{stream: output, line: to_text{booleans}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "4\n1\ntrue\n");

    // `and` is ◄AND► on any relations: it joins, multiplies, and restricts a relation by a
    // Boolean. An empty left operand decides the result, so the division is never made.
    let file = program(
        "and.detour",
        r#"program {output} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "dog"} };
    const legs = Relation{ {pet: "cat", legs: 4} };
    const skipped = Relation {a: Integer} {} and Relation{ {b: 1 div 0} };
    call write_line{stream: output, line: to_text{count{owned and legs}}};
    call write_line{stream: output, line: to_text{count{owned and Relation{ {x: 1}, {x: 2} }}}};
    call write_line{stream: output, line: to_text{count{owned and 1 < 2}}};
    call write_line{stream: output, line: to_text{count{owned and 2 < 1}}};
    call write_line{stream: output, line: to_text{count{and{owned, legs, true}}}};
    call write_line{stream: output, line: to_text{count{skipped}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "1\n4\n2\n0\n1\n0\n");

    // Restrictions keep the left operand's tuples by how they match the right operand's: Ann's
    // and Bo's pets have legs and Cy's fish doesn't, and Bo's dog is the one to take away.
    let file = program(
        "restricted.detour",
        r#"program {output} [
    const owned = Relation{
        {name: "Ann", pet: "cat"}, {name: "Bo", pet: "dog"}, {name: "Cy", pet: "fish"},
    };
    const legs = Relation{ {pet: "cat", legs: 4}, {pet: "dog", legs: 4} };
    const gone = Relation{ {name: "Bo", pet: "dog"} };
    call write_line{stream: output, line: to_text{count{owned matching legs}}};
    call write_line{stream: output, line: to_text{count{owned not matching legs}}};
    call write_line{stream: output, line: to_text{count{owned minus gone}}};
    call write_line{stream: output, line: to_text{count{owned i_minus gone}}};
    call write_line{stream: output, line: to_text{true minus false}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(stdout(&output), "2\n1\n2\n2\ntrue\n");

    // `i_minus` can only take away tuples that are there.
    let file = program(
        "i-minus.detour",
        "program {} [ const r = Relation{ {a: 1} } i_minus Relation{ {a: 2} }; ];\n",
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "error: `i_minus` can't take away a tuple its left operand doesn't have\n"
    );

    // `and`, `or`, `+`, and `*` apply to lists of operands, and `||` to an ordered list. A sum
    // or product of Approximates is exact, and rounded once.
    let file = program(
        "lists.detour",
        r#"program {output} [
    call write_line{stream: output, line: ||["a", "b", "c"]};
    call write_line{stream: output, line: to_text{and{true, 1 < 2, not false}}};
    call write_line{stream: output, line: to_text{or{false, false}}};
    call write_line{stream: output, line: to_text{+{1, 2, 3}}};
    call write_line{stream: output, line: to_text{*{2, 3, 7}}};
    call write_line{stream: output, line: to_text{+{1e16, 1e0, 1e0}}};
    call write_line{stream: output, line: to_text{+{1e308, 1e308, -1e308}}};
    call write_line{stream: output, line: to_text{*{1e-200, 1e-200, 1e200}}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "abc\ntrue\nfalse\n6\n42\n1.0000000000000002e16\n1e308\n1e-200\n"
    );

    // Only the final sum or product of Approximates can be too large, or too close to zero.
    for (list, message) in [
        (
            "+{1.7976931348623157e308, 1e292}",
            "the result is too large for an Approximate",
        ),
        (
            "*{1e-300, 1e-300}",
            "the result is too close to zero for an Approximate",
        ),
    ] {
        let file = program(
            "list-limits.detour",
            &format!("program {{}} [ const r = {list}; ];\n"),
        );
        let output = detour(&["run", &file]);
        assert_eq!(output.status.code(), Some(1), "{list}");
        assert_eq!(stderr(&output), format!("error: {message}\n"));
    }

    // Unlike `and` between two operands, `and` on a list evaluates every operand, whatever the
    // others' values.
    let file = program(
        "list-errors.detour",
        "program {} [ const b = and{false, 1 div 0 = 0}; ];\n",
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stderr(&output), "error: division by zero\n");

    // A tuple's values are evaluated in the order they are written, so when two of them fail,
    // the error is the first one's.
    let file = program(
        "tuple-errors.detour",
        "program {} [ const r = Relation{ {b: 1 div 0, a: 1e308 * 1e1} }; ];\n",
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stderr(&output), "error: division by zero\n");
}
