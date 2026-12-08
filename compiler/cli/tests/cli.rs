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
    exit_code := 3;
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
}

#[test]
fn local_variables_hold_values_moved_or_copied() {
    // Rust refuses a use of a variable after its value has been moved, so this builds only if
    // every move the checker allows is right.
    let file = program(
        "locals.detour",
        r#"program {var exit_code, output} [
    var greeting: Text;
    call make{out greeting};
    var copy := greeting;
    call write_line{stream: output, line: greeting};
    var last := copy;
    call write_line{stream: output, line: last};
    var code: Integer := 7;
    exit_code := code;
];
procedure make{out text: Text} [
    var draft := "made";
    text := draft;
];
"#,
    );

    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(7), "{}", stderr(&output));
    assert_eq!(stdout(&output), "made\nmade\n");
}

#[test]
fn integer_operations_round_down_and_never_overflow() {
    // (-7 div 2) * 10 + (-7 mod 2) is -40 + 1, and its negation is a valid exit status.
    let file = program(
        "arithmetic.detour",
        "program {var exit_code} [ exit_code := -((-7 div 2) * 10 + -7 mod 2); ];\n",
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(39), "{}", stderr(&output));

    // Integers have no bound, so a sum past what a machine word holds is just a larger
    // Integer, in a release build too, and comes back down exactly: here to 9, by way of a
    // literal and a product far too large for 64 bits.
    let file = program(
        "large.detour",
        r#"program {var exit_code} [
    var big := 9223372036854775807;
    const huge = 100000000000000000000000000000;
    exit_code := (big + 10) - big + huge * huge div huge - huge - 1;
];
"#,
    );
    let output = detour(&["run", "--release", &file]);
    assert_eq!(output.status.code(), Some(9), "{}", stderr(&output));
}

#[test]
fn approximates_are_floating_point_numbers() {
    // Each comparison that holds adds its bit: 0.1 + 0.2 isn't 0.3 in binary floating point,
    // but just above it; negative zero is zero; and halving 1 ten times passes 1e-3.
    let file = program(
        "approximates.detour",
        r#"program {var exit_code} [
    var sum := 0.1e0 + 0.2e0;
    if sum = 3e-1 then [ exit_code := exit_code + 1; ];
    if sum > 3e-1 then [ exit_code := exit_code + 2; ];
    if -0e0 = 0e0 then [ exit_code := exit_code + 4; ];
    if 7e0 / 2e0 = 3.5e0 then [ exit_code := exit_code + 8; ];
    var x := 1e0;
    var halvings := 0;
    while x >= 1e-3 loop [
        x := x / 2e0;
        halvings := halvings + 1;
    ];
    exit_code := exit_code + halvings * 16;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(
        output.status.code(),
        Some(14 + 10 * 16),
        "{}",
        stderr(&output)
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
    // Each comparison that holds adds its bit. A quarter of the angle to (1, 1), times four, is
    // the angle to (-1, 0), since multiplying by four is exact. `sqrt` is a relation too: joined
    // with the relation of 4 and 9, it gives their square roots, which add up to 5.
    let file = program(
        "mathematics.detour",
        r#"program {var exit_code} [
    if sqrt{25e0} = 5e0 then [ exit_code := exit_code + 1; ];
    if sin{0e0} = 0e0 and cos{0e0} = 1e0 then [ exit_code := exit_code + 2; ];
    if atan2{y: 1e0, x: 1e0} * 4e0 = atan2{y: 0e0, x: -1e0} then [ exit_code := exit_code + 4; ];
    if atan2{y: 0e0, x: 0e0} = 0e0 then [ exit_code := exit_code + 8; ];
    const roots = Relation{ {operand: 4e0}, {operand: 9e0} } and sqrt;
    if sum{roots rename {sqrt as sum}} = 5e0 then [ exit_code := exit_code + 16; ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(31), "{}", stderr(&output));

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
    // hidden by locals. `unused` would fail, but nothing reads it. Each check that holds adds
    // its bit.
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

program {var exit_code, output} [
    call write_line{stream: output, line: greeting};
    if area{radius: 1e0} = pi and tau / 2e0 = pi then [ exit_code := exit_code + 1; ];
    if count{squares where square > limit} = 2 then [ exit_code := exit_code + 2; ];
    transaction [
        if left = 30 then [ exit_code := exit_code + 4; ];
    ];
    const limit = 5;
    if limit = 5 then [ exit_code := exit_code + 8; ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(15), "{}", stderr(&output));
    assert_eq!(stdout(&output), "Hello, world\n");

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
    // Each check that holds adds its bit: the selector, with the component named or not, `>=`
    // by the program's own function, the language's `=` and `<>`, `.value`, and a relation of
    // Lengths, in which two equal ones are one tuple.
    let file = program(
        "length.detour",
        r#"type Length {
    {value: Approximate}
        constraint value >= 0e0,
};

function greater_or_equal{left: Length, right: Length} -> Boolean [
    left.value >= right.value
];

program {var exit_code} [
    const a = Length{3e0};
    const b = Length{value: 4e0};
    if b >= a and a = Length{3e0} and a <> b and b.value = 4e0 then [ exit_code := 1; ];
    const lengths = Relation{ {l: a}, {l: b}, {l: Length{3e0}} };
    if count{lengths} = 2 then [ exit_code := exit_code + 2; ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));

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
    // Each check that holds adds its bit: a point selected by cartesian coordinates is 5 from
    // the origin; one selected by polar coordinates has the cartesian ones they work out to; and
    // the two ways of selecting the same point give equal points.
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

program {var exit_code} [
    const p = Point{x: 3e0, y: 4e0};
    const q = Point{r: 2e0, theta: 0e0};
    if p.r = 5e0 then [ exit_code := 1; ];
    if q.x = 2e0 and q.y = 0e0 then [ exit_code := exit_code + 2; ];
    if Point{x: 2e0, y: 0e0} = q then [ exit_code := exit_code + 4; ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(7), "{}", stderr(&output));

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
    // Each check that holds adds its bit: the three ways of selecting a range give equal
    // ranges, and each component reads as it should, whichever way the range was selected.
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

program {var exit_code} [
    const a = Range{low: 3, high: 5};
    const b = Range{start: 3, stop: 6};
    const c = Range{first: 3, count: 3};
    if a = b and b = c then [ exit_code := 1; ];
    if c.high = 5 and a.count = 3 and b.low = 3 and c.stop = 6 then [
        exit_code := exit_code + 2;
    ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
}

#[test]
fn an_ellipse_is_a_plane_figure() {
    // Each check that holds adds its bit: ellipses held as plane figures compare as values, and a
    // relation of plane figures and a function of one take an ellipse.
    let file = program(
        "ellipse.detour",
        r#"type PlaneFigure;

type Ellipse is PlaneFigure {
    {a: Integer, b: Integer}
        constraint a >= b,
};

function sides{figure: PlaneFigure} -> Integer [ 0 ];

program {var exit_code} [
    const e = Ellipse{a: 2, b: 1};
    var figure: PlaneFigure := e;
    var same: PlaneFigure := Ellipse{a: 2, b: 1};
    if figure = same and e.a = 2 then [ exit_code := 1; ];
    const figures = Relation {figure: PlaneFigure} { {figure: e} };
    if count{figures} = 1 and sides{figure: e} = 0 then [ exit_code := exit_code + 2; ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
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
    // Each check that holds adds its bit: a circle selected by its radius, by its semiaxes, and
    // an ellipse whose semiaxes are equal are the same value, as is a unit circle, two levels
    // down; a circle's semiaxes and an ellipse's radius, read through its most specific type,
    // are what they were selected with; and a flat ellipse is no circle.
    let file = circles(
        "circle.detour",
        r#"program {var exit_code} [
    const c = Circle{radius: 1, center: 5};
    var by_semiaxes: Ellipse := Circle{a: 1, b: 1, center: 5};
    var ellipse: Ellipse := Ellipse{a: 1, b: 1, center: 5};
    var unit: Ellipse := Unit{radius: 1, center: 5};
    var circle: Ellipse := c;
    if circle = by_semiaxes and circle = ellipse and circle = unit then [ exit_code := 1; ];
    if c.a = 1 and c.b = 1 and ellipse.a = 1 and Unit{a: 1, b: 1, center: 5}.radius = 1 then [
        exit_code := exit_code + 2;
    ];
    var flat: Ellipse := Ellipse{a: 3, b: 0, center: 0};
    if flat.a = 3 and flat.b = 0 and not (flat = circle) then [ exit_code := exit_code + 4; ];
];"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(7), "{}", stderr(&output));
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
    // Each check that holds adds its bit: a rectangle that is a square and even is an even
    // square, however it is selected; and squares, even rectangles, and even squares that are
    // only those are selected by their own selectors and read.
    let file = boxes(
        "boxes.detour",
        r#"program {var exit_code} [
    var r: Rectangle := Rectangle{width: 2, height: 2};
    var s: Rectangle := Square{width: 2, height: 2};
    var e: Rectangle := Even{width: 2, height: 2};
    var es: Rectangle := EvenSquare{width: 2, height: 2};
    if r = s and s = e and e = es then [ exit_code := 1; ];
    const odd = Square{width: 3, height: 3};
    const wide = Even{width: 4, height: 1};
    if odd.width = 3 and wide.height = 1 and EvenSquare{width: 4, height: 4}.height = 4 then [
        exit_code := exit_code + 2;
    ];
];"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));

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
        r#"program {var exit_code} [
    var skipped := false and 1 div 0 = 1;
    var also_skipped := true or 1 div 0 = 1;
    var vacuous := false implies 1 div 0 = 1;
    var ordered := "a" < "b" and not ("b" <= "a");
    exit_code := 5;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(5), "{}", stderr(&output));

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
        r#"program {var exit_code, output} [
    var name := "world";
    call write_line{stream: output, line: if name = "world" then "Hello, " || name else name};
    var other := if name < "a" then name else "someone";
    call write_line{
        stream: output,
        line: if other = name then "same" else if true then other else "never",
    };
    exit_code := if 1 < 2 then 6 else 1 div 0;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(6), "{}", stderr(&output));
    assert_eq!(stdout(&output), "Hello, world\nsomeone\n");
}

#[test]
fn if_statements_choose_a_branch() {
    // Rust's own checks of initialization and moves must agree with the checker's: `word` is
    // given a value by every branch, and `odd` is moved within one.
    let file = program(
        "if-statement.detour",
        r#"program {var exit_code, output} [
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
        exit_code := 3;
    ];
];
procedure classify{n: Integer, out label: Text} [
    if n > 5 then [ label := "big"; ] else [ label := "small"; ];
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
    assert_eq!(stdout(&output), "odd\nbig\n");
}

#[test]
fn loops_run_until_their_test_fails_or_they_break() {
    // The odd numbers up to 9 add up to 25; the second loop breaks at 3; and in the third,
    // `continue` still runs the test, which ends the loop at 3 rather than going on to 5.
    let file = program(
        "loops.detour",
        r#"program {var exit_code, output} [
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
    exit_code := total + n + k;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(31), "{}", stderr(&output));
    assert_eq!(stdout(&output), "ab\n");
}

#[test]
fn named_loops_break_and_continue_from_inner_loops() {
    // The search finds 4 * 3 = 12 as 43, leaving both loops at once. In the second part,
    // `continue outer` must run the outer loop's test, which ends it with `count` at 3; if it
    // skipped the test, `count` would reach 100 instead.
    let file = program(
        "named-loops.detour",
        r#"program {var exit_code} [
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
    exit_code := found + count;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(46), "{}", stderr(&output));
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
program {var exit_code, output} [
    call write_line{stream: output, line: twice{"ab"}};
    call write_line{stream: output, line: shout{times: 3, line: "hey"}};
    exit_code := factorial{5} - twice{n: 10} + add{left: 1, right: 2} + minus{small: 1, big: 4};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(106), "{}", stderr(&output));
    assert_eq!(stdout(&output), "abab\nhey!!!\n");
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
program {var exit_code} [
    const sizes = Relation{ {width: 2, height: 3}, {width: 4, height: 5} };
    const areas = area and sizes;
    const sixes = sizes and (area and Relation{ {area: 6} });
    const picked = Relation{ {n: 5} } and pick;
    const wrong = Relation{ {width: 2, height: 3, area: 7} };
    const never = (wrong and area) and (1 div 0 = 1);
    exit_code := count{areas} + count{sizes compose area} * 10 + count{sixes} * 100
        + count{xor} + count{picked} * 10 + count{size} + count{never};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(150), "{}", stderr(&output));

    // Approximates are finitely many, but too many to go through.
    let file = program(
        "too-many.detour",
        r#"function half{x: Approximate} -> Approximate [ x / 2e0 ];
program {var exit_code} [ exit_code := count{half}; ];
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
        r#"program {var exit_code} [
    const p = {y: "up", x: 1};
    var q: Tuple {y: Text, x: Integer} := {y: "up", x: 1};
    const r = Relation{ {at: p}, {at: {x: 2, y: "down"}}, {at: q} };
    var bits := 0;
    if p = q then [ bits := bits + 1; ];
    if {} = {} then [ bits := bits + 2; ];
    if count{r} = 2 then [ bits := bits + 4; ];
    const pick = value_from{Relation{ {t: p} }};
    if pick = p and pick <> {x: 2, y: "up"} then [ bits := bits + 8; ];
    if {inner: {deep: Relation{ {n: 1} }}} = {inner: {deep: Relation{ {n: 1} }}} then [
        bits := bits + 16;
    ];
    if count{r where at = {x: 2, y: "down"}} = 1 then [ bits := bits + 32; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(63), "{}", stderr(&output));

    // A function of a tuple type with finitely many values is a relation with a tuple for each.
    let file = program(
        "tuple_functions.detour",
        r#"function on{t: Tuple {b: Boolean}} -> Boolean [ t = {b: true} ];
function unit{t: Tuple {}} -> Boolean [ t = {} ];
function same{p: Tuple {a: Boolean, b: Boolean}} -> Tuple {a: Boolean, b: Boolean} [ p ];
program {var exit_code} [
    var bits := 0;
    if count{on} = 2 then [ bits := bits + 1; ];
    if count{on where on} = 1 then [ bits := bits + 2; ];
    if count{unit} = 1 then [ bits := bits + 4; ];
    if count{same} = 4 then [ bits := bits + 8; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(15), "{}", stderr(&output));

    // A tuple's attributes are read with a point, in a routine and in each tuple of a relation.
    let file = program(
        "tuple_attributes.detour",
        r#"function legs_of{pet: Tuple {name: Text, legs: Integer}} -> Integer [ pet.legs ];
program {var exit_code, output} [
    const p = {name: "Rex", legs: 4, at: {x: 1, y: 2}, flag: true, pets: Relation{ {n: 1}, {n: 2} }};
    var bits := 0;
    if p.legs = 4 then [ bits := bits + 1; ];
    if p.at.y - p.at.x = 1 then [ bits := bits + 2; ];
    if p.flag and count{p.pets} = 2 then [ bits := bits + 4; ];
    call write_line{stream: output, line: p.name || "!"};
    const pets = Relation{ {name: "Rex", legs: 4, owner: "Ann"}, {name: "Tweety", legs: 2, owner: "Bo"} };
    const owners = pets wrap {name, owner} as who extend {owner := who.owner} project {owner};
    if count{owners} = 2 then [ bits := bits + 8; ];
    if legs_of{pet: {name: "Tweety", legs: 2}} = 2 and {a: 5}.a = 5 then [ bits := bits + 16; ];
    if count{pets wrap {name, owner} as who where who.owner = "Bo"} = 1 then [ bits := bits + 32; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(63), "{}", stderr(&output));
    assert_eq!(stdout(&output), "Rex!\n");

    // `in` asks whether a relation has a tuple, as `Relation{p} <= r` does.
    let file = program(
        "membership.detour",
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    const p = {legs: 4, name: "Rex"};
    var bits := 0;
    if p in pets then [ bits := bits + 1; ];
    if not {name: "Rex", legs: 3} in pets then [ bits := bits + 2; ];
    if {name: "Tweety", legs: 2} in pets where legs < 3 then [ bits := bits + 4; ];
    if {} in true and not ({} in false) then [ bits := bits + 8; ];
    const wrapped = pets wrap {name, legs} as pet;
    if count{wrapped where pet in pets} = 2 then [ bits := bits + 16; ];
    if (p in pets) = (Relation{p} <= pets) then [ bits := bits + 32; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(63), "{}", stderr(&output));

    // A value is in a relation with one attribute when a tuple has it, a value of a subtype of
    // the attribute's type included.
    let file = program(
        "value_membership.detour",
        r#"program {var exit_code, output, input} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    var bits := 0;
    if 4 in pets project {legs} then [ bits := bits + 1; ];
    if not ("Cy" in pets project {name}) then [ bits := bits + 2; ];
    const streams = Relation {s: Stream} { {s: output} };
    if output in streams and not (input in streams) then [ bits := bits + 4; ];
    const at = Relation{ {t: {a: 1}} };
    if {a: 1} in at and not ({a: 2} in at) then [ bits := bits + 8; ];
    if count{pets where name in Relation{ {n: "Rex"} }} = 1 then [ bits := bits + 16; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(31), "{}", stderr(&output));

    // A relation literal's tuples can be any tuples, not only literals.
    let file = program(
        "tuples_in_relations.detour",
        r#"function pet{name: Text} -> Tuple {name: Text, legs: Integer} [ {name, legs: 4} ];
program {var exit_code} [
    const p = {a: 1, b: 2};
    const typed = Relation {a: Integer, b: Integer} {p, {a: 3, b: 4}};
    const pets = Relation{ {name: "Tweety", legs: 2}, pet{name: "Rex"} };
    var bits := 0;
    if count{Relation{p}} = 1 and Relation{p} <= typed then [ bits := bits + 1; ];
    if count{pets where legs = 4} = 1 then [ bits := bits + 2; ];
    if not (Relation{ {a: 9, b: 9} } <= typed) then [ bits := bits + 4; ];
    if count{Relation{p, p, {b: 2, a: 1}}} = 1 then [ bits := bits + 8; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(15), "{}", stderr(&output));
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

program {var exit_code} [
    var pets: Pets := Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    var same: Animals := pets;
    var owners: Owners := Relation{ {owner: "Ann", pets: pets} };
    var bits := 0;
    if four{pets: same} = 1 then [ bits := bits + 1; ];
    if count{owners ungroup pets} = 2 then [ bits := bits + 2; ];
    if both{f: true, g: true} then [ bits := bits + 4; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(7), "{}", stderr(&output));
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

    // Each name is there once, and one whose value isn't text is left out.
    let file = program(
        "environment.detour",
        r#"program {var exit_code, environment} [
    var bits := 0;
    if "DETOUR_TEXT" in environment project {name} then [ bits := bits + 1; ];
    if not ("DETOUR_BYTES" in environment project {name}) then [ bits := bits + 2; ];
    if count{environment where name = "DETOUR_TEXT"} = 1 then [ bits := bits + 4; ];
    exit_code := bits;
];
"#,
    );
    // Only on Unix can a variable's value be bytes that aren't UTF-8.
    let mut set = vec![("DETOUR_TEXT", OsStr::new("yes"))];
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        set.push(("DETOUR_BYTES", OsStr::from_bytes(b"caf\xe9")));
    }
    let output = detour_with_environment(&["run", &file], &set, &[]);
    assert_eq!(output.status.code(), Some(7), "{}", stderr(&output));
}

#[test]
fn a_programs_heading_can_leave_types_to_the_prelude() {
    let file = program(
        "short_heading.detour",
        r#"program {var exit_code, output} [
    call write_line{stream: output, line: "short"};
    exit_code := 3;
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
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    var bits := 0;
    if exists{pets where legs = 4} then [ bits := bits + 1; ];
    if not exists{pets where legs = 3} then [ bits := bits + 2; ];
    if exists{pets project {}} then [ bits := bits + 4; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(7), "{}", stderr(&output));
}

#[test]
fn value_from_takes_the_value_out_of_a_relation() {
    let file = program(
        "value_from.detour",
        r#"program {var exit_code} [
    const t = value_from{Relation{ {line: "hi"} }};
    const n = value_from{Relation{ {n: 40} }} + 1;
    const r = value_from{Relation{ {inner: Relation{ {a: 1}, {a: 2} }} }};
    const same = value_from{Relation{ {x: 1} }} = value_from{Relation{ {y: 1} }};
    const flag = value_from{Relation{ {b: true} }};
    var bits := 0;
    if t = "hi" then [ bits := bits + 1; ];
    if n = 41 then [ bits := bits + 2; ];
    if count{r} = 2 then [ bits := bits + 4; ];
    if same and flag then [ bits := bits + 8; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(15), "{}", stderr(&output));

    // A relation with more than one tuple, or none, has no single value.
    let file = program(
        "value_from_two.detour",
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Ann"}, {name: "Bo"} };
    exit_code := count{Relation{ {n: value_from{pets}} }};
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
        r#"program {var exit_code} [
    exit_code := value_from{Relation{ {n: 1} } where n = 2};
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
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Rex", legs: 4}, {name: "Tweety", legs: 2} };
    const rex = tuple_from{pets where name = "Rex"};
    var bits := 0;
    if rex = {legs: 4, name: "Rex"} then [ bits := bits + 1; ];
    if rex.legs = 4 then [ bits := bits + 2; ];
    if tuple_from{true} = {} then [ bits := bits + 4; ];
    if rex in pets then [ bits := bits + 8; ];
    if tuple_from{Relation{rex}} = rex then [ bits := bits + 16; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(31), "{}", stderr(&output));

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
                "program {{var exit_code: Integer}} [
    const pets = Relation{{ {{name: \"Ann\"}}, {{name: \"Bo\"}} }};
    if tuple_from{{{relation}}}.name = \"Ann\" then [ exit_code := 3; ];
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
        r#"program {var exit_code} [
    var n := 0;
    loop [
        n := n + 1;
        if n mod 2 = 0 then [ continue; ];
        exit_code := exit_code + n;
        if n >= 9 then [ break; ];
    ];
];
"#,
    );
    let output = detour(&["run", &file]);
    // 1 + 3 + 5 + 7 + 9.
    assert_eq!(output.status.code(), Some(25), "{}", stderr(&output));
}

#[test]
fn programs_read_and_write_the_standard_streams() {
    let file = program(
        "streams.detour",
        r#"program {
    input, output, error,
    var exit_code,
} [
    loop [
        var line: Relation {line: Text};
        call read_line{stream: input, out line};
        if count{line} = 0 then [ break; ];
        call write_line{stream: output, line: value_from{line}};
        exit_code := exit_code + 1;
    ];
    call write{stream: output, text: "done"};
    call write_line{stream: error, line: "finished"};
];
"#,
    );
    // The last line needn't end with a line break, and a carriage return before a line feed is
    // part of the line break.
    let output = detour_with_input(&["run", &file], "one\ntwo\r\nthree");
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
    assert_eq!(stdout(&output), "one\ntwo\nthree\ndone");
    assert_eq!(stderr(&output), "finished\n");
}

#[test]
fn relations_hold_streams() {
    // Two streams are equal when they name the same stream, so the relation holds two tuples,
    // and a stream taken out of one is written to.
    let file = program(
        "stream_relations.detour",
        r#"program {output, error, var exit_code} [
    const streams = Relation{ {s: output}, {s: error}, {s: output} };
    call write_line{stream: value_from{streams where s = error}, line: "to standard error"};
    exit_code := count{streams};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(2), "{}", stderr(&output));
    assert_eq!(stderr(&output), "to standard error\n");
    assert_eq!(stdout(&output), "");
}

#[test]
fn procedure_values_are_called_with_the_rest_of_their_arguments() {
    // `greet` has two of `say`'s arguments bound, and is passed to `twice`, which calls it
    // twice; `write_line` is a built-in made a value; a relation holds two handlers, of which
    // two bound alike are one value; and values bound alike in any order are equal.
    let file = program(
        "procedure-values.detour",
        r#"var handlers: Relation {name: Text, handler: Procedure {count: Integer}};
program {var exit_code, output} [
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
        exit_code := count{handlers project {handler}};
    ];
    if greet = say{greeting: "Hello", stream: output} then [ exit_code := exit_code + 10; ];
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
    assert_eq!(output.status.code(), Some(12), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "Hello, Ann.\nHello, Bo.\nHello, Bo again.\nLOUD\nB\n"
    );
}

#[test]
fn global_variables_keep_their_values_between_transactions() {
    // `left` goes from 3 to 2, and `bump` adds 2 to it, there are two names, and `show`'s own
    // `left` hides the global one.
    let file = program(
        "globals.detour",
        r#"var left: Integer := 3;
var names: Relation {name: Text};
var done: Boolean;
var greeting := "hi " || "there";
program {var exit_code, output} [
    transaction [
        left := left - 1;
        names := names union Relation{ {name: "Ann"}, {name: "Bo"} };
        call bump{by: left};
        done := count{names} = 2;
    ];
    call show{stream: output};
    transaction [
        if done then [ exit_code := left * 10 + count{names}; ];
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
    assert_eq!(output.status.code(), Some(42), "{}", stderr(&output));
    assert_eq!(stdout(&output), "hi there\nhidden\n");
}

#[test]
fn a_transaction_runs_its_block_until_its_end_or_a_commit() {
    let file = program(
        "transactions.detour",
        r#"program {var exit_code, output} [
    transaction [
        call write_line{stream: output, line: "inside"};
        var n := 0;
        loop [
            n := n + 1;
            if n = 3 then [ break; ];
        ];
        exit_code := n;
        if n = 3 then [ commit; ];
        exit_code := 99;
    ];
    call write_line{stream: output, line: "after"};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
    assert_eq!(stdout(&output), "inside\nafter\n");
}

#[test]
fn relations_compare_as_sets_of_tuples() {
    let file = program(
        "comparisons.detour",
        r#"program {var exit_code} [
    const a = Relation{ {n: 1}, {n: 2} };
    const b = Relation{ {n: 2}, {n: 1} };
    const c = Relation{ {n: 1}, {n: 2}, {n: 3} };
    var bits := 0;
    if a = b then [ bits := bits + 1; ];
    if not (a <> b) then [ bits := bits + 2; ];
    if a <= c and a <= b then [ bits := bits + 4; ];
    if a < c and not (a < b) then [ bits := bits + 8; ];
    if c >= a and c > a and not (c > c) then [ bits := bits + 16; ];
    if false < true and false <= false and not (true < false) then [ bits := bits + 32; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(63), "{}", stderr(&output));
}

#[test]
fn aggregates_work_on_an_attribute_named_after_them() {
    // Each tuple's value counts, so Ann's and Cy's 4 legs are both in the sum. Sums and averages
    // of Approximates are exact, rounded once. With `image`, they summarize each tuple's group.
    let file = program(
        "aggregates.detour",
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 4} };
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Zed"} };
    const owned = Relation{ {name: "Ann", qty: 2, price: 3}, {name: "Ann", qty: 1, price: 4}, {name: "Bo", qty: 5, price: 1} };
    const totals = owners extend {total := sum{image owned extend {sum := qty * price}}};
    const mean = avg{Relation{ {k: 1, avg: 1e16}, {k: 2, avg: 1e0}, {k: 3, avg: 1e0} }};
    exit_code := sum{pets rename {legs as sum}}                          -- 10
        + max{pets rename {legs as max}} * 10                            -- 4
        + count{totals where total = 10} * 100                           -- Ann
        + count{totals where total = 0}                                  -- Zed
        + (if min{pets rename {name as min}} = "Ann" and all{pets extend {all := legs > 0}}
              and any{pets extend {any := legs = 2}} and mean = 3333333333333334e0
           then 50 else 0);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(201), "{}", stderr(&output));

    // `per` says the same more briefly.
    let file = program(
        "per.detour",
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 4} };
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Zed"} };
    const owned = Relation{ {name: "Ann", qty: 2, price: 3}, {name: "Ann", qty: 1, price: 4}, {name: "Bo", qty: 5, price: 1} };
    const totals = owners extend {total := sum{qty * price per image owned}};
    exit_code := sum{legs per pets}
        + max{legs per pets where name <> "Ann"} * 10
        + count{totals where total = 10} * 100
        + count{totals where total = 0}
        + (if all{legs > 0 per pets} and any{legs = 2 per pets} and min{name per pets} = "Ann"
           then 50 else 0);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(201), "{}", stderr(&output));

    // The greatest or least of no tuples has no value.
    let file = program(
        "no-max.detour",
        r#"program {var exit_code} [ exit_code := max{Relation {max: Integer} {}}; ];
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
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 0}, {name: "Di", legs: 4} };
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Zed"} };
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"} };
    exit_code := count{pets where legs = 4}                         -- 2
        + count{pets where legs = 4 or legs = 0 project {name}} * 10 -- 3
        + count{pets where legs > 0 where name <> "Ann"} * 50        -- 2
        + count{owners where count{image owned} > 1} * 5             -- 1
        + count{pets where legs <> 0 and 10 div legs > 1};           -- 3
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(140), "{}", stderr(&output));
}

#[test]
fn image_takes_the_image_in_the_tuple_in_scope() {
    let file = program(
        "image.detour",
        r#"program {var exit_code} [
    const owners = Relation{ {name: "Ann"}, {name: "Bo"}, {name: "Cy"} };
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"} };
    const counted = owners extend {pets := count{image owned}};
    exit_code := count{counted project {pets}} * 50                       -- 2, 1, and 0
        + count{owners extend {pets := image owned} ungroup pets} * 10    -- 3
        + count{owners extend {any := image (owned project {name})} project {any}};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(182), "{}", stderr(&output));
}

#[test]
fn implies_takes_any_relations() {
    // `r implies s` keeps the tuples given it that don't match `r`, or match `s` too, and
    // evaluates `s` only where some match `r`, so the division never happens.
    let file = program(
        "implies.detour",
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "dog"}, {name: "Cy", pet: "fish"} };
    const ann = Relation{ {name: "Ann"} };
    exit_code := count{pets and (Relation{ {pet: "cat"} } implies ann)}
        + count{pets and (Relation{ {pet: "dog"} } implies ann)} * 10
        + count{Relation{ {name: "Zed", pet: "cat"} } and (Relation{ {pet: "dog"} } implies (1 div 0 = 1))} * 100
        + count{Relation{ {f: true} } implies Relation{ {f: false} }} * 50;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(173), "{}", stderr(&output));
}

#[test]
fn unions_and_xor() {
    let file = program(
        "unions.detour",
        r#"program {var exit_code} [
    const a = Relation{ {n: 1}, {n: 2} };
    const b = Relation{ {n: 2}, {n: 3} };
    const c = Relation{ {n: 3}, {n: 4} };
    const flags = Relation{ {f: true} };
    exit_code := count{a union b}                       -- 1, 2, and 3
        + count{a d_union c} * 10                       -- 1, 2, 3, and 4
        + count{xunion{a, b, c}} * 50                   -- 1 and 4
        + count{a and (a xor b)}                        -- 1
        + count{a and (flags xor Relation{ {f: false} })} * 10   -- each n with both flags
        + (if true xor false and xor{true, true, true} then 50 else 0);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(234), "{}", stderr(&output));

    // `d_union`'s operands may not have a tuple in common.
    let file = program(
        "d-union.detour",
        r#"program {var exit_code} [
    exit_code := count{Relation{ {n: 1}, {n: 2} } d_union Relation{ {n: 2} }};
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
        r#"program {var exit_code} [
    const parent = Relation{ {up: "Ann", down: "Bo"}, {up: "Bo", down: "Cy"}, {up: "Cy", down: "Di"} };
    exit_code := count{parent tclose} * 10
        + count{parent tclose join Relation{ {up: "Ann"} }}
        + count{parent join Relation{ {up: "Ann"} } tclose} * 100;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(163), "{}", stderr(&output));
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
program {var exit_code} [
    const nums = Relation{ {a: 1}, {a: 2}, {a: 3} };
    const one = Relation{ {a: 1} };
    const flags = Relation{ {f: true} };
    const sizes = Relation{ {width: 2, height: 3, area: 7}, {width: 2, height: 3, area: 6} };
    exit_code := count{nums and not one}
        + count{nums and (one or Relation{ {a: 3} })} * 10
        + count{not flags} * 100
        + count{nums and (one or flags)}
        + count{sizes and not area} * 10
        + count{not xor} * 20;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(216), "{}", stderr(&output));
}

#[test]
fn a_routine_can_share_its_name_with_a_variable() {
    // Functions and procedures have names of their own kind, apart from variables'.
    let file = program(
        "shared-names.detour",
        r#"function size{size: Integer} -> Integer [ size + 1 ];
procedure show{stream: WriteStream, show: Text} [ call write_line{stream, line: show}; ];
program {var exit_code, output} [
    var show := "x";
    var size := 2;
    call show{stream: output, show};
    exit_code := size{size};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(3), "{}", stderr(&output));
    assert_eq!(stdout(&output), "x\n");
}

#[test]
fn relations_are_values() {
    // Equal tuples are one, so `people` has two tuples and `numbers` two, and TABLE_DEE has one.
    let file = program(
        "relations.detour",
        r#"function twice{r: Relation {a: Integer}} -> Integer [ count{r} * 2 ];
program {var exit_code} [
    const people = Relation{ {name: "Ann", age: 3}, {name: "Bo", age: 5}, {name: "Ann", age: 3} };
    var none := Relation {name: Text} {};
    var numbers: Relation {a: Integer} := Relation{ {a: 1}, {a: 2}, {a: 1 + 1} };
    exit_code := count{people} * 100 + count{none} * 10 + twice{numbers} + count{Relation{ {} }};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(205), "{}", stderr(&output));

    // The relations with no attributes are the Booleans: `true` has one tuple, and `false` none.
    let file = program(
        "booleans-are-relations.detour",
        r#"program {var exit_code} [
    var b: Boolean := Relation{ {} };
    var r: Relation {} := false;
    exit_code := count{true} * 10 + count{r} + (if b and not r then 5 else 0);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(15), "{}", stderr(&output));

    // An attribute's values can be relations; equal ones are the same value, however they were
    // written, so Ann's two tuples are one.
    let file = program(
        "relation-valued.detour",
        r#"program {var exit_code} [
    const cats = Relation{ {pet: "cat"} };
    const owners = Relation{
        {name: "Ann", pets: cats},
        {name: "Ann", pets: Relation{ {pet: "cat"} }},
        {name: "Bo", pets: Relation {pet: Text} {}},
    };
    exit_code := count{owners};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(2), "{}", stderr(&output));

    // Grouping gathers each owner's pets into one relation, and ungrouping spreads them out
    // again, which gives back the relation grouped.
    let file = program(
        "regrouped.detour",
        r#"function same{a: Relation {name: Text, pet: Text}, b: Relation {name: Text, pet: Text}} -> Integer [
    count{a} * 10 + count{b}
];
program {var exit_code} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"} };
    const owners = owned group {pet} as pets;
    exit_code := count{owners} * 100 + same{a: owned, b: owners ungroup pets};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(233), "{}", stderr(&output));

    // Wrapping gathers attributes into a tuple in each tuple, and unwrapping spreads it out
    // again, which gives back the relation wrapped.
    let file = program(
        "rewrapped.detour",
        r#"program {var exit_code} [
    const pets = Relation{ {name: "Rex", legs: 4, owner: "Ann"}, {name: "Tweety", legs: 2, owner: "Ann"} };
    const wrapped = pets wrap {name, owner} as who;
    var bits := 0;
    if count{wrapped} = 2 then [ bits := bits + 1; ];
    if count{wrapped where who = {name: "Rex", owner: "Ann"}} = 1 then [ bits := bits + 2; ];
    if wrapped unwrap who = pets then [ bits := bits + 4; ];
    if pets wrap {name} as n wrap {n, legs} as m unwrap m unwrap n = pets then [ bits := bits + 8; ];
    exit_code := bits;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(15), "{}", stderr(&output));

    // Projecting keeps attributes, removing drops them, and renaming swaps two names at once.
    // A relation with no attributes left is a Boolean: whether there were tuples.
    let file = program(
        "projected.detour",
        r#"function people{r: Relation {name: Text}} -> Integer [ count{r} ];
program {var exit_code} [
    const owned = Relation{
        {name: "Ann", pet: "cat"}, {name: "Ann", pet: "dog"}, {name: "Bo", pet: "cat"},
        {name: "Cy", pet: "cat"},
    };
    const kinds = owned project {pet as kind};
    const swapped = owned rename {name as pet, pet as name};
    exit_code := count{kinds} * 100 + people{owned remove {pet}} * 10
        + count{swapped project {name}}
        + (if owned remove {name, pet} and not Relation {a: Integer} {} project {} then 5 else 0);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(237), "{}", stderr(&output));

    // `extend` and `replace` compute values from each tuple's attributes, and from variables.
    // The data is chosen so that a wrong value changes a count: doubled legs are 8 and 4, two
    // values; only Ann has more than two legs; and the names made into Texts are three.
    let file = program(
        "extended.detour",
        r#"program {var exit_code} [
    const extra = 1;
    const owned = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2}, {name: "Cy", legs: 2} };
    const doubled = owned extend {twice := legs * 2 * extra} project {twice};
    const many = owned replace {name := if legs > 2 then "many" else "few"} project {name};
    const marked = owned replace {legs := name || "!"} project {legs};
    exit_code := count{doubled} * 100 + count{many} * 10 + count{marked};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(223), "{}", stderr(&output));

    // A Boolean extends into a relation, values can be relations, and a value can need
    // temporaries of its own, as a relation chosen by `if` and passed to `count` does.
    let file = program(
        "extended-relations.detour",
        r#"program {var exit_code} [
    const owned = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2} };
    const booleans = count{true extend {a := 1}} * 10 + count{false extend {a := 1}};
    const pets = owned
        extend {pets := Relation{ {pet: name}, {pet: "cat"} }}
        replace {pets := count{pets}}
        project {pets};
    const chosen = owned
        extend {n := count{if legs > 2 then owned else Relation {legs: Integer, name: Text} {}}}
        project {n};
    exit_code := booleans * 10 + count{pets} * 10 + count{chosen};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(112), "{}", stderr(&output));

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
        r#"program {var exit_code} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "cat"} };
    const legs = Relation{ {pet: "cat", legs: 4}, {pet: "fish", legs: 0} };
    const ages = Relation{ {name: "Ann", age: 30} };
    exit_code := count{owned join legs} * 100 + count{join{legs, owned, ages}} * 10
        + count{owned compose legs};
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(212), "{}", stderr(&output));

    // `times` pairs every tuple with every other, `intersect` keeps the tuples in both, and
    // Booleans combine as the relations they are.
    let file = program(
        "multiplied.detour",
        r#"program {var exit_code} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "cat"} };
    const product = owned times Relation{ {x: 1}, {x: 2} };
    const both = owned intersect Relation{ {name: "Bo", pet: "cat"}, {name: "Cy", pet: "cat"} };
    const booleans = not true times false and true intersect true;
    exit_code := count{product} * 10 + count{both} + (if booleans then 100 else 0);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(141), "{}", stderr(&output));

    // `and` is ◄AND► on any relations: it joins, multiplies, and restricts a relation by a
    // Boolean. An empty left operand decides the result, so the division is never made.
    let file = program(
        "and.detour",
        r#"program {var exit_code} [
    const owned = Relation{ {name: "Ann", pet: "cat"}, {name: "Bo", pet: "dog"} };
    const legs = Relation{ {pet: "cat", legs: 4} };
    const skipped = Relation {a: Integer} {} and Relation{ {b: 1 div 0} };
    exit_code := count{owned and legs} * 100 + count{owned and Relation{ {x: 1}, {x: 2} }} * 10
        + count{owned and 1 < 2} + count{owned and 2 < 1} * 50 + count{and{owned, legs, true}} * 3
        + count{skipped} * 7;
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(145), "{}", stderr(&output));

    // Restrictions keep the left operand's tuples by how they match the right operand's: Ann's
    // and Bo's pets have legs and Cy's fish doesn't, and Bo's dog is the one to take away.
    let file = program(
        "restricted.detour",
        r#"program {var exit_code} [
    const owned = Relation{
        {name: "Ann", pet: "cat"}, {name: "Bo", pet: "dog"}, {name: "Cy", pet: "fish"},
    };
    const legs = Relation{ {pet: "cat", legs: 4}, {pet: "dog", legs: 4} };
    const gone = Relation{ {name: "Bo", pet: "dog"} };
    exit_code := count{owned matching legs} * 100 + count{owned not matching legs} * 10
        + count{owned minus gone} + count{owned i_minus gone} * 3
        + (if true minus false then 30 else 0);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(248), "{}", stderr(&output));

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

    // `and`, `or`, `+`, and `*` apply to lists of operands, and `||` to an ordered list. Equal
    // tuples are one, so a relation of the list's result and the Text it should be has one
    // tuple. A sum or product of Approximates is exact, and rounded once.
    let file = program(
        "lists.detour",
        r#"program {var exit_code} [
    const joined = count{Relation{ {t: ||["a", "b", "c"]}, {t: "abc"} }};
    exit_code := joined * 100
        + (if and{true, 1 < 2, not false} then 10 else 0)
        + (if or{false, false} then 0 else 1)
        + +{1, 2, 3} * *{2, 3, 7} - 252
        + (if and{
            +{1e16, 1e0, 1e0} = 1.0000000000000002e16,
            +{1e308, 1e308, -1e308} = 1e308,
            *{1e-200, 1e-200, 1e200} = 1e-200,
        } then 0 else 100);
];
"#,
    );
    let output = detour(&["run", &file]);
    assert_eq!(output.status.code(), Some(111), "{}", stderr(&output));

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
