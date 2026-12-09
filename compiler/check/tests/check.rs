//! Each rule of the checker, on small programs. Every expected problem is given as its message
//! and the text it points at.
//!
//! Only a prelude can declare built-ins, so the built-ins these tests need are declared in a test
//! prelude, the real prelude followed by [`TEST_BUILTINS`]. Many tests need a procedure to pass
//! a Text to, and use the program's own `print` (see [`PROGRAM`]).

use detour_check::{Checked, Declaration, PRELUDE, Source, check, check_prelude, check_with};

const HELLO: &str = include_str!("../../../examples/hello.detour");

/// A program needs a `program` declaration; tests about other rules add this one, and `print`,
/// a procedure with one Text parameter, which they pass Texts to.
const PROGRAM: &str = "program {} [ ];\nprocedure print{line: Text} [ ];\n";

/// Stand-in built-ins: overloads to resolve, `out` parameters to give values with, a function
/// to call by mistake, and one that takes relations of any heading with a `qty`.
const TEST_BUILTINS: &str = "
function total{r: Relation {qty: Integer, ...}} -> Integer;
function total{r: Relation {qty: Text, ...}} -> Text;
procedure show{n: Integer};
procedure show{t: Text};
procedure set{out x: Text};
procedure two{out a: Text, out b: Text};
procedure both{out a: Text, b: Text};
function f{x: Integer} -> Integer;
";

fn test_prelude() -> String {
    format!("{PRELUDE}{TEST_BUILTINS}")
}

fn problems(src: &str) -> Vec<(String, &str)> {
    found(check(src), src)
}

/// The problems in `src`, checked as a prelude on its own.
fn prelude_problems(src: &str) -> Vec<(String, &str)> {
    found(check_prelude(src), src)
}

/// The problems in `src`, checked against the test prelude.
fn problems_with_builtins(src: &str) -> Vec<(String, &str)> {
    found(check_with(&test_prelude(), src), src)
}

fn found(checked: Checked, src: &str) -> Vec<(String, &str)> {
    checked
        .diagnostics
        .into_iter()
        .map(|d| (d.message, &src[d.span]))
        .collect()
}

fn problem(message: &str, at: &'static str) -> (String, &'static str) {
    (message.to_owned(), at)
}

/// `body` as the body of the program's `program` declaration.
fn in_program(body: &str) -> String {
    format!("program {{}} [ {body} ];\nprocedure print{{line: Text}} [ ];")
}

/// Where `needle` first appears in `haystack`, plus `skip` bytes: the position of a name in a
/// declaration or call.
fn position(haystack: &str, needle: &str, skip: usize) -> usize {
    haystack.find(needle).unwrap() + skip
}

/// Functions to give values of the prelude's stream types and take them, for the tests of
/// subtypes.
const STREAMS: &str = "
function console{} -> ReadWriteStream;
function keyboard{} -> ReadStream;
function anything{} -> Stream;
function pulls{s: ReadStream} -> Integer;
function feeds{s: WriteStream} -> Integer;
function any{s: Stream} -> Integer;
procedure reopen{var s: ReadStream};
";

/// The problems in `src`, checked against the real prelude and [`STREAMS`].
fn problems_with_streams(src: &str) -> Vec<(String, &str)> {
    found(check_with(&format!("{PRELUDE}{STREAMS}"), src), src)
}

#[test]
fn hello_world_is_correct() {
    assert_eq!(problems(HELLO), []);
}

#[test]
fn the_preludes_parse_cleanly() {
    for prelude in [PRELUDE.to_owned(), test_prelude()] {
        assert!(
            detour_syntax::parser::parse(&prelude)
                .diagnostics
                .is_empty()
        );
    }
}

#[test]
fn the_prelude_checked_on_its_own_is_correct() {
    assert_eq!(found(check_prelude(PRELUDE), PRELUDE), []);
}

#[test]
fn a_prelude_is_checked_as_a_prelude() {
    // Built-ins are what a prelude declares, and its `program` has no body.
    assert_eq!(
        prelude_problems("type Text;\nprocedure say{line: Text};\nprogram {var line: Text};"),
        []
    );
    assert_eq!(
        prelude_problems("program {} [ ];"),
        [problem(
            "the prelude's `program` has no body; its heading says what the runtime supplies",
            "program"
        )]
    );

    // The rules for every file hold as well, and syntax errors are reported with them.
    assert_eq!(
        prelude_problems("program {};\nprogram {};"),
        [
            problem("there is more than one `program`", "program"),
            problem("there is more than one `program`", "program"),
        ]
    );
    assert_eq!(
        prelude_problems("type Text;\ntype Text;\nprocedure say{line: Txt};\ntype"),
        [
            problem("there is more than one type named `Text`", "Text"),
            problem("there is more than one type named `Text`", "Text"),
            problem("there is no type named `Txt`", "Txt"),
            problem("expected a type name, found the end of the file", ""),
        ]
    );
}

#[test]
fn only_the_prelude_declares_builtins() {
    let src = format!("{PROGRAM}procedure fill{{out x: Text}};");
    assert_eq!(
        problems(&src),
        [problem(
            "`fill` has no body; only the prelude declares built-in operators",
            "fill"
        )]
    );

    let src = format!("{PROGRAM}type Colour;");
    assert_eq!(
        problems(&src),
        [problem(
            "`Colour` has no definition and no subtypes, so it has no values",
            "Colour"
        )]
    );
}

#[test]
fn types_must_exist_and_be_declared_once() {
    let src = format!("{PROGRAM}procedure p{{x: Foo}} [ ];");
    assert_eq!(
        problems(&src),
        [problem("there is no type named `Foo`", "Foo")]
    );

    // A type declared again in a program is also built in, which only the prelude may declare.
    let src = format!("{PROGRAM}type Text;");
    assert_eq!(
        problems(&src),
        [
            problem(
                "`Text` has no definition and no subtypes, so it has no values",
                "Text"
            ),
            problem("there is more than one type named `Text`", "Text"),
        ]
    );
}

#[test]
fn a_heading_names_each_parameter_once() {
    let src = format!("{PROGRAM}procedure p{{a: Text, a: Integer}} [ ];");
    assert_eq!(
        problems(&src),
        [
            problem("this heading already has a parameter named `a`", "a"),
            problem("this heading already has a parameter named `a`", "a"),
        ]
    );
}

#[test]
fn function_parameters_are_const() {
    // A function in a program can't have a body yet, so it is also a built-in in the wrong
    // place; its parameters are reported all the same.
    let src = format!("{PROGRAM}function g{{out x: Text, var y: Text, z: Text}} -> Integer;");
    assert_eq!(
        problems(&src),
        [
            problem(
                "`g` has no body; only the prelude declares built-in operators",
                "g"
            ),
            problem(
                "a function's parameters can't be `out`; only procedures change their arguments",
                "x"
            ),
            problem(
                "a function's parameters can't be `var`; only procedures change their arguments",
                "y"
            ),
        ]
    );
}

#[test]
fn a_program_has_one_program_declaration_with_a_body() {
    assert_eq!(
        problems("procedure p{} [ ];"),
        [problem(
            "a program needs a `program` declaration, which is where it starts",
            ""
        )]
    );
    assert_eq!(
        problems("program {} [ ];\nprogram {} [ ];"),
        [
            problem("there is more than one `program`", "program"),
            problem("there is more than one `program`", "program"),
        ]
    );
    assert_eq!(
        problems("program {};"),
        [problem(
            "this `program` has no body; only the prelude declares `program` without one",
            "program"
        )]
    );

    // The program has no name, so it can't be called.
    assert_eq!(
        problems(&in_program("call program{};")),
        [problem("there is no procedure named `program`", "program")]
    );
}

#[test]
fn a_program_asks_only_for_what_the_runtime_supplies() {
    assert_eq!(problems("program {var exit_code: ExitCode} [ ];"), []);
    assert_eq!(
        problems("program {var arguments: Text} [ ];"),
        [problem(
            "the runtime doesn't supply `arguments`",
            "arguments"
        )]
    );
    assert_eq!(
        problems("program {var exit_code: Text} [ ];"),
        [problem(
            "the runtime supplies `exit_code` as `ExitCode`, not `Text`",
            "exit_code"
        )]
    );
    assert_eq!(
        problems("program {exit_code: ExitCode} [ ];"),
        [problem(
            "`exit_code` must be `var`, as the runtime supplies it",
            "exit_code"
        )]
    );
}

#[test]
fn a_programs_parameter_can_leave_its_type_to_the_prelude() {
    // It then has the type the prelude's `program` gives it, though a constant can still be
    // asked for as a supertype.
    let src = r#"program {var exit_code, output, error: Stream} [
        call write_line{stream: output, line: "hi"};
        exit_code := ExitCode{count{Relation{ {s: error} }}};
    ];"#;
    assert_eq!(problems(src), []);
    assert_eq!(
        problems(r#"program {output} [ var n: Integer := output; ];"#),
        [problem(
            "`n` takes `Integer`, but this value is `WriteStream`",
            "output"
        )]
    );

    // One the runtime doesn't supply has no type to leave out.
    assert_eq!(
        problems("program {arguments} [ ];"),
        [problem(
            "the runtime doesn't supply `arguments`",
            "arguments"
        )]
    );

    // The prelude's `program` is what says how each is supplied.
    assert_eq!(
        prelude_problems("type Integer; program {var exit_code};"),
        [problem(
            "`exit_code` needs a type here, since this says what the runtime supplies",
            "exit_code"
        )]
    );
}

#[test]
fn what_the_program_asks_for_is_in_scope_in_its_body() {
    let src = "program {var exit_code} [ call show{exit_code.code}; call keep{var exit_code}; ];
               procedure keep{var code: ExitCode} [ ];";
    assert_eq!(problems_with_builtins(src), []);

    // An `out` parameter of the program must be given a value, like a procedure's.
    let prelude = "type Text;\nprocedure set{out x: Text};\nprogram {out result: Text};\n";
    let src = "program {out result: Text} [ ];";
    assert_eq!(
        found(check_with(prelude, src), src),
        [problem(
            "`result` must be given a value before the program ends",
            "result"
        )]
    );
    let src = "program {out result: Text} [ call set{out x: result}; ];";
    assert_eq!(found(check_with(prelude, src), src), []);
}

#[test]
fn calls_must_name_a_procedure() {
    assert_eq!(
        problems(&in_program(r#"call writelm{"x"};"#)),
        [problem("there is no procedure named `writelm`", "writelm")]
    );
    assert_eq!(
        problems_with_builtins(&in_program("call f{1};")),
        [problem(
            "`f` is a function; `call` only works with procedures",
            "f"
        )]
    );
}

#[test]
fn functions_are_called_in_expressions() {
    let area = "function area{width: Integer, height: Integer} -> Integer [ width * height ];\n";

    // A call is an expression whose type is its function's result, and it resolves to the
    // function, as a `call` statement resolves to a procedure. The same rules give arguments
    // to parameters, by name, by shorthand, or to the only parameter.
    let src = format!(
        "{area}program {{}} [
             var a := area{{width: 3, height: 4}};
             const width = 3;
             const height = 4;
             var b := area{{width, height}};
             var c := add{{left: 1, right: 2}};
             var d := twice{{2}} + twice{{n: 3}};
             var e := twice{{\"x\"}};
         ];
         function twice{{n: Integer}} -> Integer [ n * 2 ];
         function twice{{t: Text}} -> Text [ t || t ];"
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("a :=", "Integer"),
        ("b :=", "Integer"),
        ("c :=", "Integer"),
        ("d :=", "Integer"),
        ("e :=", "Text"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
    assert_eq!(
        checked.resolution(position(&src, "area{width: 3", 0)),
        Some(Declaration {
            source: Source::Program,
            position: position(&src, "area{width: Integer", 0),
        })
    );
    assert_eq!(
        checked.resolution(position(&src, "add{left", 0)),
        Some(Declaration {
            source: Source::Prelude,
            position: position(PRELUDE, "add{left: Integer", 0),
        })
    );

    // A function can call itself.
    let src = format!(
        "{PROGRAM}function factorial{{n: Integer}} -> Integer [
             if n <= 1 then 1 else n * factorial{{n - 1}}
         ];"
    );
    assert_eq!(problems(&src), []);

    // A call expression calls a function, and a `call` statement a procedure. A call
    // expression that names a procedure makes a procedure value of it instead.
    let src = format!("{area}{}", in_program(r#"var x := print{line: "x"};"#));
    assert_eq!(problems(&src), []);
    assert_eq!(
        check(&src).local_type(position(&src, "x :=", 0)).as_deref(),
        Some("Procedure {}")
    );
    assert_eq!(
        problems(&in_program("var x := nothing{};")),
        [problem("there is no function named `nothing`", "nothing")]
    );
    let src = format!("{area}{}", in_program("call area{width: 1, height: 2};"));
    assert_eq!(
        problems(&src),
        [problem(
            "`area` is a function; `call` only works with procedures",
            "area"
        )]
    );

    // Its arguments must fit, and a function's parameters are all `const`.
    let src = format!(
        "{area}{}",
        in_program(
            r#"var w := 1; var x := area{width: "x", height: 2}; var y := area{width: 1}; var z := area{var width: w, height: 2};"#
        )
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`width` takes `Integer`, but this argument is `Text`",
                "width: \"x\""
            ),
            problem("`area` needs an argument for `height`", "area"),
            problem(
                "`area` doesn't change `width`, so pass it without `var`",
                "var width: w"
            ),
        ]
    );
}

#[test]
fn a_functions_body_ends_with_its_result() {
    let src = format!("{PROGRAM}function f{{}} -> Integer [ var x := 1; ];");
    assert_eq!(
        problems(&src),
        [problem(
            "`f` must end with its result, a value of type `Integer`",
            "f"
        )]
    );
    let src = format!("{PROGRAM}function f{{}} -> Integer [ \"x\" ];");
    assert_eq!(
        problems(&src),
        [problem("`f` gives `Integer`, but this is `Text`", "\"x\"")]
    );

    // The result is read after the statements, so a variable must have a value by then, and
    // the locals declared before it are in scope.
    let src = format!("{PROGRAM}function f{{}} -> Integer [ var x: Integer; x ];");
    assert_eq!(problems(&src), [problem("`x` has no value yet here", "x")]);

    // Nothing needs a local after the result reads it, so its value can be moved.
    let src = format!("{PROGRAM}function f{{}} -> Text [ var t := \"x\"; t ];");
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert!(checked.moves(position(&src, "t ]", 0)));

    // A function changes nothing, so it calls no procedures.
    let src = format!("{PROGRAM}function f{{}} -> Integer [ call print{{\"x\"}}; 1 ];");
    assert_eq!(
        problems(&src),
        [problem(
            "a function changes nothing, so it can't call a procedure",
            "print"
        )]
    );

    // A `call` of a function is wrong for another reason, which is the only one reported.
    let src = format!(
        "{PROGRAM}function f{{}} -> Integer [ call g{{}}; 1 ];\nfunction g{{}} -> Integer [ 1 ];"
    );
    assert_eq!(
        problems(&src),
        [problem(
            "`g` is a function; `call` only works with procedures",
            "g"
        )]
    );
}

#[test]
fn a_program_overloads_an_operators_function_only_for_its_own_types() {
    // `+` calls `add`, so an overload of it that a program declares must take a type the program
    // declares, which none can yet. One that doesn't is left out, so `+` still doesn't take
    // Texts, and still means the prelude's `add` on Integers.
    let src = format!(
        "{}function add{{left: Text, right: Text}} -> Text [ left || right ];
         function add{{left: Integer, right: Integer}} -> Integer [ left ];",
        in_program(r#"var s := "a" + "b"; var n := 1 + 2;"#)
    );
    let message = "`+` calls `add`, so an overload of it must take a type the program declares";
    assert_eq!(
        problems(&src),
        [
            problem("`+` doesn't take `Text` and `Text`", "\"a\" + \"b\""),
            problem(message, "add"),
            problem(message, "add"),
        ]
    );

    // A function of that name whose parameters aren't the operator's operands is no overload
    // of the operator's, just a function.
    let src = format!(
        "{}function add{{x: Text, y: Text}} -> Text [ x || y ];",
        in_program(r#"var s := add{x: "a", y: "b"};"#)
    );
    assert_eq!(problems(&src), []);
}

#[test]
fn relations_are_values() {
    // A relation type's text puts its attributes in the order of their names, so a literal's
    // inferred type is the same type as a heading written in another order.
    let src = in_program(
        r#"const people = Relation{ {name: "Ann", age: 3}, {name: "Bo", age: 5} };
           var same: Relation {age: Integer, name: Text} := people;
           var none := Relation {name: Text} {};
           var dee := Relation{ {} };
           var dum := Relation {} {};
           var n := count{people} + count{none} + count{dee} + count{dum};"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("people =", "Relation {age: Integer, name: Text}"),
        ("none :=", "Relation {name: Text}"),
        ("dee :=", "Boolean"),
        ("dum :=", "Boolean"),
        ("n :=", "Integer"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // The relations with no attributes are the Booleans: `Relation {}` is Boolean, so its
    // literals are conditions, and `count` takes a Boolean like any relation.
    let src = in_program(
        "var b: Boolean := Relation{ {} };
         var r: Relation {} := false;
         var n := count{true} + count{b};
         if Relation {} {} or r then [ n := 0; ];",
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    assert_eq!(
        checked.local_type(position(&src, "r:", 0)).as_deref(),
        Some("Boolean")
    );

    // Relations pass to parameters and come back as results like any other value.
    let src = format!(
        "{PROGRAM}function same{{r: Relation {{a: Integer}}}} -> Relation {{a: Integer}} [ r ];"
    );
    assert_eq!(problems(&src), []);
    assert_eq!(
        problems(&in_program("var n := count{1};")),
        [problem(
            "`relation` takes `Relation {...}`, but this argument is `Integer`",
            "1"
        )]
    );
}

#[test]
fn a_relation_literals_tuples_agree() {
    // Every tuple has the literal's attributes: its heading's, or all its tuples' together.
    assert_eq!(
        problems(&in_program("const r = Relation{ {a: 1, b: 2}, {a: 3} };")),
        [problem("this tuple has no `b`", "{a: 3}")]
    );
    assert_eq!(
        problems(&in_program(
            "const r = Relation {a: Integer} { {a: 1, b: 2} };"
        )),
        [problem("the heading has no `b`", "b")]
    );
    assert_eq!(
        problems(&in_program(
            "const r = Relation {a: Integer, b: Text} { {a: 1} };"
        )),
        [problem("this tuple has no `b`", "{a: 1}")]
    );

    // An attribute's values have the heading's type, or else agree on one.
    assert_eq!(
        problems(&in_program(
            r#"const r = Relation {a: Integer} { {a: "x"} };"#
        )),
        [problem(
            "`a` takes `Integer`, but this value is `Text`",
            "\"x\""
        )]
    );
    let src = in_program(r#"const r = Relation{ {a: 1}, {a: "x"} };"#);
    assert_eq!(
        problems(&src),
        [problem(
            "`a` is `Integer` in some tuples and `Text` in others",
            r#"Relation{ {a: 1}, {a: "x"} }"#
        )]
    );

    // A value can be a relation, which a heading types like any other value.
    let src = in_program(
        r#"const pets = Relation{ {pet: "cat"} };
           const owners = Relation{ {name: "Ann", pets}, {name: "Bo", pets: Relation {pet: Text} {}} };"#,
    );
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert_eq!(
        checked.local_type(position(&src, "owners =", 0)).as_deref(),
        Some("Relation {name: Text, pets: Relation {pet: Text}}")
    );
    let src = in_program(
        "const r = Relation {pets: Relation {pet: Text}} { {pets: Relation{ {pet: 1} }} };",
    );
    assert_eq!(
        problems(&src),
        [problem(
            "`pets` takes `Relation {pet: Text}`, but this value is `Relation {pet: Integer}`",
            "Relation{ {pet: 1} }"
        )]
    );
}

#[test]
fn group_and_ungroup_regroup_relations() {
    let src = in_program(
        r#"const owned = Relation{ {name: "Ann", pet: "cat", legs: 4}, {name: "Bo", pet: "cat", legs: 4} };
           const owners = owned group {pet, legs} as pets;
           const flat = owners ungroup pets;
           const named = owned group {name} as name;
           const counted = count{owned group {pet} as pets};"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        (
            "owners =",
            "Relation {name: Text, pets: Relation {legs: Integer, pet: Text}}",
        ),
        ("flat =", "Relation {legs: Integer, name: Text, pet: Text}"),
        // The new attribute can take the name of one it gathers.
        (
            "named =",
            "Relation {legs: Integer, name: Relation {name: Text}, pet: Text}",
        ),
        ("counted =", "Integer"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // What each one takes.
    let owned = r#"const owned = Relation{ {name: "Ann", pet: "cat"} };"#;
    let in_owned = |line: &str| in_program(&format!("{owned} {line}"));
    assert_eq!(
        problems(&in_program("const r = 1 group {a} as b;")),
        [problem(
            "`group` takes a relation, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_program("const r = true ungroup b;")),
        [problem("there is no `b` to ungroup", "b")]
    );
    assert_eq!(
        problems(&in_owned("const r = owned group {age} as ages;")),
        [problem("there is no `age` to group", "age")]
    );
    assert_eq!(
        problems(&in_owned("const r = owned group {pet} as name;")),
        [problem(
            "the result already has an attribute `name`",
            "name"
        )]
    );
    assert_eq!(
        problems(&in_owned("const r = owned ungroup pet;")),
        [problem(
            "`pet` is `Text`, not a relation with attributes",
            "pet"
        )]
    );
    assert_eq!(
        problems(&in_program("const r = Relation{ {b: true} } ungroup b;")),
        [problem(
            "`b` is `Boolean`, not a relation with attributes",
            "b"
        )]
    );
    assert_eq!(
        problems(&in_owned(
            r#"const r = Relation{ {name: "Ann", pets: owned} } ungroup pets;"#
        )),
        [problem(
            "ungrouping `pets` would give two attributes named `name`",
            "pets"
        )]
    );
}

#[test]
fn wrap_and_unwrap_rewrap_relations() {
    let src = in_program(
        r#"const pets = Relation{ {name: "Rex", legs: 4, owner: "Ann"} };
           const wrapped = pets wrap {name, owner} as who;
           const flat = wrapped unwrap who;
           const named = pets wrap {name} as name;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        (
            "wrapped =",
            "Relation {legs: Integer, who: Tuple {name: Text, owner: Text}}",
        ),
        (
            "flat =",
            "Relation {legs: Integer, name: Text, owner: Text}",
        ),
        // The new attribute can take the name of one it wraps.
        (
            "named =",
            "Relation {legs: Integer, name: Tuple {name: Text}, owner: Text}",
        ),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // What each one takes.
    let pets = r#"const pets = Relation{ {name: "Rex", legs: 4} };"#;
    let in_pets = |line: &str| in_program(&format!("{pets} {line}"));
    assert_eq!(
        problems(&in_program("const r = 1 wrap {a} as b;")),
        [problem(
            "`wrap` takes a relation, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_pets("const r = pets wrap {nose} as w;")),
        [problem("there is no `nose` to wrap", "nose")]
    );
    assert_eq!(
        problems(&in_pets("const r = pets wrap {name} as legs;")),
        [problem(
            "the result already has an attribute `legs`",
            "legs"
        )]
    );
    assert_eq!(
        problems(&in_pets("const r = pets unwrap name;")),
        [problem(
            "`name` is `Text`, not a tuple with attributes",
            "name"
        )]
    );
    assert_eq!(
        problems(&in_program("const r = Relation{ {t: {}} } unwrap t;")),
        [problem(
            "`t` is `Tuple {}`, not a tuple with attributes",
            "t"
        )]
    );
    assert_eq!(
        problems(&in_program(
            "const r = Relation{{a: 1, b: {a: 2}}} unwrap b;"
        )),
        [problem(
            "unwrapping `b` would give two attributes named `a`",
            "b"
        )]
    );
    // `ungroup` takes relations, and `unwrap` tuples.
    assert_eq!(
        problems(&in_pets("const r = pets wrap {name} as w ungroup w;")),
        [problem(
            "`w` is `Tuple {name: Text}`, not a relation with attributes",
            "w"
        )]
    );
}

#[test]
fn project_remove_and_rename_keep_attributes() {
    let src = in_program(
        r#"const owned = Relation{ {name: "Ann", pet: "cat", legs: 4} };
           const pets = owned project {pet, legs as feet};
           const people = owned remove {pet, legs};
           const swapped = owned rename {name as pet, pet as name};
           const any = owned project {};
           const all = owned remove {name, pet, legs};
           const pairs = owned group {pet} as pets project {pets};"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("pets =", "Relation {feet: Integer, pet: Text}"),
        ("people =", "Relation {name: Text}"),
        (
            "swapped =",
            "Relation {legs: Integer, name: Text, pet: Text}",
        ),
        ("any =", "Boolean"),
        ("all =", "Boolean"),
        ("pairs =", "Relation {pets: Relation {pet: Text}}"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    let owned = r#"const owned = Relation{ {name: "Ann", pet: "cat"} };"#;
    let in_owned = |line: &str| in_program(&format!("{owned} {line}"));
    assert_eq!(
        problems(&in_program("const r = 1 project {};")),
        [problem(
            "`project` takes a relation, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_owned("const r = owned remove {age};")),
        [problem("there is no `age` to remove", "age")]
    );
    assert_eq!(
        problems(&in_owned("const r = owned rename {age as years};")),
        [problem("there is no `age` to rename", "age")]
    );
    // A projection drops what it doesn't name, so a new name can be one it drops, but not one
    // it keeps.
    assert_eq!(
        problems(&in_owned("const r = owned project {pet as name};")),
        []
    );
    assert_eq!(
        problems(&in_owned("const r = owned project {pet as name, name};")),
        [problem(
            "the result would have two attributes named `name`",
            "name"
        )]
    );
    assert_eq!(
        problems(&in_owned("const r = owned rename {pet as name};")),
        [problem(
            "the result would have two attributes named `name`",
            "name"
        )]
    );
    let src = in_owned("const r = owned project {pet as x, name as x};");
    assert_eq!(
        found(check(&src), &src),
        [
            problem("the result would have two attributes named `x`", "x"),
            problem("the result would have two attributes named `x`", "x"),
        ]
    );
}

#[test]
fn extend_and_replace_compute_attributes_from_each_tuple() {
    let src = in_program(
        r#"const owned = Relation{ {name: "Ann", legs: 4}, {name: "Bo", legs: 2} };
           const more = owned extend {arms := legs - 2, label := name || "!"};
           const halved = owned replace {legs := legs div 2};
           const named = owned replace {legs := name} rename {legs as other};
           const pets = owned extend {pets := Relation{ {pet: name} }};
           const nested = owned extend {n := count{Relation{ {x: 1} } extend {y := legs}}};
           const at_once = owned replace {legs := 0} extend {old := legs};"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        (
            "more =",
            "Relation {arms: Integer, label: Text, legs: Integer, name: Text}",
        ),
        ("halved =", "Relation {legs: Integer, name: Text}"),
        // `replace` can change an attribute's type.
        ("named =", "Relation {name: Text, other: Text}"),
        (
            "pets =",
            "Relation {legs: Integer, name: Text, pets: Relation {pet: Text}}",
        ),
        // An inner value sees the tuples of every `extend` around it.
        (
            "nested =",
            "Relation {legs: Integer, n: Integer, name: Text}",
        ),
        (
            "at_once =",
            "Relation {legs: Integer, name: Text, old: Integer}",
        ),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    let owned = r#"const owned = Relation{ {name: "Ann", legs: 4} };"#;
    let in_owned = |line: &str| in_program(&format!("{owned} {line}"));
    assert_eq!(
        problems(&in_program("const r = 1 extend {a := 1};")),
        [problem(
            "`extend` takes a relation, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_owned("const r = owned extend {legs := 1};")),
        [problem(
            "the relation already has an attribute `legs`",
            "legs"
        )]
    );
    assert_eq!(
        problems(&in_owned("const r = owned replace {age := 1};")),
        [problem("there is no `age` to replace", "age")]
    );
    assert_eq!(
        problems(&in_owned("const r = owned extend {x := nope};")),
        [problem("there is no `nope` here", "nope")]
    );

    // A name in a value can't be both an attribute and a variable, nor an attribute of two
    // tuples in scope.
    assert_eq!(
        problems(&in_owned(
            "const legs = 1; const r = owned extend {x := legs};"
        )),
        [problem(
            "`legs` is both an attribute and a variable here",
            "legs"
        )]
    );
    assert_eq!(
        problems(&in_owned(
            "const r = owned extend {x := count{owned extend {y := legs}}};"
        )),
        [problem(
            "`legs` is an attribute of more than one relation here",
            "legs"
        )]
    );
}

#[test]
fn combinations_of_relations_keep_their_heading_rules() {
    let src = in_program(
        r#"const owned = Relation{ {name: "Ann", pet: "cat"} };
           const legs = Relation{ {pet: "cat", legs: 4} };
           const ages = Relation{ {name: "Ann", age: 3} };
           const colours = Relation{ {colour: "red"} };
           const joined = owned join legs;
           const all = join{legs, owned, ages};
           const composed = owned compose legs;
           const product = owned times colours;
           const both = owned intersect Relation{ {pet: "dog", name: "Bo"} };
           const flags = true times false;
           const chained = owned join legs project {name, legs} join ages;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        (
            "joined =",
            "Relation {legs: Integer, name: Text, pet: Text}",
        ),
        (
            "all =",
            "Relation {age: Integer, legs: Integer, name: Text, pet: Text}",
        ),
        ("composed =", "Relation {legs: Integer, name: Text}"),
        (
            "product =",
            "Relation {colour: Text, name: Text, pet: Text}",
        ),
        ("both =", "Relation {name: Text, pet: Text}"),
        ("flags =", "Boolean"),
        (
            "chained =",
            "Relation {age: Integer, legs: Integer, name: Text}",
        ),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    let given = r#"const owned = Relation{ {name: "Ann", pet: "cat"} };
                   const colours = Relation{ {colour: "red"} };"#;
    let in_given = |line: &str| in_program(&format!("{given} {line}"));
    assert_eq!(
        problems(&in_given("const r = owned join 1;")),
        [problem(
            "`join` takes relations, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_given("const r = owned join colours;")),
        [problem(
            "`join` needs its operands connected by shared attributes; `times` is for \
             relations that share none",
            "join"
        )]
    );
    // In braces, each operand must connect to the others through shared attributes.
    assert_eq!(
        problems(&in_given(
            r#"const r = join{owned, Relation{ {pet: "cat", legs: 4} }, colours};"#
        )),
        [problem(
            "`join` needs its operands connected by shared attributes; `times` is for \
             relations that share none",
            "join"
        )]
    );
    assert_eq!(
        problems(&in_given("const r = owned compose colours;")),
        [problem(
            "`compose` needs its operands to share an attribute",
            "compose"
        )]
    );
    assert_eq!(
        problems(&in_given("const r = owned times owned;")),
        [
            problem(
                "`times` takes relations that share no attributes, but these share `name`",
                "times"
            ),
            problem(
                "`times` takes relations that share no attributes, but these share `pet`",
                "times"
            ),
        ]
    );
    assert_eq!(
        problems(&in_given("const r = owned intersect colours;")),
        [
            problem(
                "`intersect` takes relations with the same attributes, but `colour` isn't in \
                 every one",
                "intersect"
            ),
            problem(
                "`intersect` takes relations with the same attributes, but `name` isn't in \
                 every one",
                "intersect"
            ),
            problem(
                "`intersect` takes relations with the same attributes, but `pet` isn't in \
                 every one",
                "intersect"
            ),
        ]
    );
    assert_eq!(
        problems(&in_given("const r = owned join Relation{ {pet: 1} };")),
        [problem(
            "`pet` is `Integer` in one operand and `Text` in another",
            "join"
        )]
    );
}

#[test]
fn associative_operators_take_lists_of_operands() {
    let src = in_program(
        r#"const all = and{true, 1 < 2, not false};
           const any = or{false, false};
           const text = ||["a", "b", "c"];
           const sum = +{1, 2, 3};
           const product = *{2, 3, 7};
           const exact_sum = +{1e16, 1e0, 1e0};
           const exact_product = *{1e-200, 1e-200, 1e200};"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("all =", "Boolean"),
        ("any =", "Boolean"),
        ("text =", "Text"),
        ("sum =", "Integer"),
        ("product =", "Integer"),
        ("exact_sum =", "Approximate"),
        ("exact_product =", "Approximate"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    assert_eq!(
        problems(&in_program("const r = and{true, 1};")),
        [problem("`and` takes relations, but this is `Integer`", "1")]
    );
    assert_eq!(
        problems(&in_program(r#"const r = ||["a", 1, "b"];"#)),
        [problem("`||` doesn't take `Integer`", "1")]
    );

    // A program's own overload of the function an operator calls is one of its signatures, so
    // the list's operands must all be of one type that some signature takes. `+` takes a list
    // of a type only where its result is exact, which only the prelude's types have, so it
    // takes no list of Words. (Programs can't define types yet, so `Word` is reported too.)
    let src = format!(
        "{PROGRAM}type Word;
         function concatenate{{left: Word, right: Word}} -> Word [ left ];
         function add{{left: Word, right: Word}} -> Word [ left ];
         procedure p{{w: Word}} [
             const same = ||[w, w, w]; const r = ||[w, \"a\"]; const sum = +{{w, w}};
         ];"
    );
    let checked = check(&src);
    assert_eq!(
        found(check(&src), &src),
        [
            problem(
                "`Word` has no definition and no subtypes, so it has no values",
                "Word"
            ),
            problem(
                "`||` takes operands of one type, but these are `Text` and `Word`",
                "||"
            ),
            problem(
                "`+` can't take a list of `Word`, since no law makes it associative on it",
                "+"
            ),
        ]
    );
    assert_eq!(
        checked.local_type(position(&src, "same =", 0)).as_deref(),
        Some("Word")
    );
}

#[test]
fn and_joins_any_relations() {
    // `and` is ◄AND►, which requires nothing of its operands' headings but that they agree on
    // the types of the attributes they share, so it can multiply and join alike, and restrict
    // a relation by a Boolean.
    let src = in_program(
        r#"const owned = Relation{ {name: "Ann", pet: "cat"} };
           const colours = Relation{ {colour: "red"} };
           const both = owned and colours;
           const joined = owned and Relation{ {pet: "cat", legs: 4} };
           const kept = owned and 1 < 2;
           const all = and{owned, colours, true};
           const flag = true and false;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("both =", "Relation {colour: Text, name: Text, pet: Text}"),
        (
            "joined =",
            "Relation {legs: Integer, name: Text, pet: Text}",
        ),
        ("kept =", "Relation {name: Text, pet: Text}"),
        ("all =", "Relation {colour: Text, name: Text, pet: Text}"),
        ("flag =", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
    assert_eq!(
        problems(&in_program(
            r#"const r = Relation{ {pet: "cat"} } and Relation{ {pet: 1} };"#
        )),
        [problem(
            "`pet` is `Integer` in one operand and `Text` in another",
            r#"Relation{ {pet: "cat"} } and Relation{ {pet: 1} }"#
        )]
    );
}

#[test]
fn restrictions_keep_their_left_operands_heading() {
    let src = in_program(
        r#"const owned = Relation{ {name: "Ann", pet: "cat"} };
           const legs = Relation{ {pet: "cat", legs: 4} };
           const some = owned matching legs;
           const others = owned not matching legs;
           const fewer = owned minus Relation{ {pet: "dog", name: "Bo"} };
           const taken = owned i_minus owned;
           const flag = true minus false;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("some =", "Relation {name: Text, pet: Text}"),
        ("others =", "Relation {name: Text, pet: Text}"),
        ("fewer =", "Relation {name: Text, pet: Text}"),
        ("taken =", "Relation {name: Text, pet: Text}"),
        ("flag =", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    let given = r#"const owned = Relation{ {name: "Ann", pet: "cat"} };
                   const colours = Relation{ {colour: "red"} };"#;
    let in_given = |line: &str| in_program(&format!("{given} {line}"));
    assert_eq!(
        problems(&in_given("const r = owned minus 1;")),
        [problem(
            "`minus` takes relations, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_given("const r = owned not matching colours;")),
        [problem(
            "`not matching` needs its operands to share an attribute",
            "not matching"
        )]
    );
    assert_eq!(
        problems(&in_given(
            r#"const r = owned i_minus Relation{ {pet: "cat"} };"#
        )),
        [problem(
            "`i_minus` takes relations with the same attributes, but `name` isn't in both",
            "i_minus"
        )]
    );
    assert_eq!(
        problems(&in_given("const r = owned matching Relation{ {pet: 1} };")),
        [problem(
            "`pet` is `Text` in the left operand and `Integer` in the right",
            "matching"
        )]
    );
}

#[test]
fn functions_are_values() {
    // A function's name alone is the relation it defines: its parameters, and its result named
    // after it. Each tuple of `sizes` gives `area` its parameters, in any join, however the
    // operands are grouped, and `xor` and `half` need none given, since Booleans and
    // Approximates are finitely many. A local variable named like a function hides it.
    let src = format!(
        "function area{{width: Integer, height: Integer}} -> Integer [ width * height ];
         function xor{{a: Boolean, b: Boolean}} -> Boolean [ a <> b ];
         function half{{x: Approximate}} -> Approximate [ x / 2e0 ];
         {}",
        in_program(
            "const sizes = Relation{ {width: 2, height: 3} };
             const extended = sizes and area;
             const reversed = area join sizes;
             const composed = sizes compose area;
             const grouped = sizes and (area and Relation{ {area: 6} });
             const listed = and{area, sizes};
             const flags = xor;
             const halves = count{half};
             const computed = sizes extend {flags := count{xor}};
             const area = 5;
             const hidden = area + 1;"
        )
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    let areas = "Relation {area: Integer, height: Integer, width: Integer}";
    for (local, ty) in [
        ("extended =", areas),
        ("reversed =", areas),
        ("composed =", "Relation {area: Integer}"),
        ("grouped =", areas),
        ("listed =", areas),
        ("flags =", "Relation {a: Boolean, b: Boolean, xor: Boolean}"),
        ("halves =", "Integer"),
        (
            "computed =",
            "Relation {flags: Integer, height: Integer, width: Integer}",
        ),
        ("hidden =", "Integer"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // Nothing else gives a function the parameters whose types have infinitely many values,
    // and no join has finitely many tuples while one of its functions may have infinitely many.
    // Knowing a function's result doesn't give its parameters.
    let src = format!(
        "function area{{width: Integer, height: Integer}} -> Integer [ width * height ];
         function twice{{n: Integer}} -> Integer [ n * 2 ];
         {}",
        in_program(
            "const alone = area;
             const half_given = Relation{ {width: 2} } and twice and area;
             const by_result = Relation{ {area: 6} } and area;
             const counted = count{area};
             const restricted = Relation{ {width: 2, height: 3} } matching area;
             const projected = (Relation{ {width: 2, height: 3} } and area) project {area};"
        )
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "nothing gives `area` its `height` and `width`, so it may have infinitely many \
                 tuples",
                "area"
            ),
            problem(
                "nothing gives `twice` its `n`, so it may have infinitely many tuples",
                "twice"
            ),
            problem(
                "nothing gives `area` its `height`, so it may have infinitely many tuples",
                "area"
            ),
            problem(
                "nothing gives `area` its `height` and `width`, so it may have infinitely many \
                 tuples",
                "area"
            ),
            problem(
                "nothing gives `area` its `height` and `width`, so it may have infinitely many \
                 tuples",
                "area"
            ),
            problem(
                "nothing gives `area` its `height` and `width`, so it may have infinitely many \
                 tuples",
                "area"
            ),
        ]
    );

    // A name stands for one function, which must be a relation of one heading.
    let src = format!(
        "function x{{x: Integer}} -> Integer [ x ];
         {}",
        in_program("const overloaded = add; const any = count; const clashing = x;")
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "there is more than one function named `add`, so it can't stand for one",
                "add"
            ),
            problem(
                "`count` can't be a relation, since it works on relations of any type",
                "count"
            ),
            problem(
                "`x` can't be a relation, since its result and a parameter would both be `x`",
                "x"
            ),
        ]
    );
}

#[test]
fn where_keeps_the_tuples_its_condition_holds_for() {
    // The tuple's attributes are in scope in the condition, and the result has the operand's
    // type. An operation on relations after the condition applies to the result.
    let src = in_program(
        r#"const pets = Relation{ {name: "Ann", legs: 4} };
           const owners = Relation{ {name: "Ann"} };
           const four = pets where legs = 4 or legs = 0;
           const named = pets where legs > 0 project {name};
           const many = owners where count{image pets} > 1;
           const flag = true where 1 < 2;
           var where := 1;
           where := where + 1;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("four =", "Relation {legs: Integer, name: Text}"),
        ("named =", "Relation {name: Text}"),
        ("many =", "Relation {name: Text}"),
        ("flag =", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // The attributes are in scope only in the condition.
    let src = in_program(
        r#"const pets = Relation{ {name: "Ann", legs: 4} };
           const counted = pets where legs;
           const number = 5 where true;
           const outside = (pets where legs = 4) and legs = 2;"#,
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "a condition must be a `Boolean`, but this is `Integer`",
                "legs"
            ),
            problem("`where` takes a relation, but this is `Integer`", "5"),
            problem("there is no `legs` here", "legs"),
        ]
    );
}

#[test]
fn image_takes_the_image_in_the_tuple_in_scope() {
    // The image of a relation in the tuple in scope keeps the attributes it doesn't share with
    // it, and is a Boolean where it shares them all.
    let src = in_program(
        r#"const owners = Relation{ {name: "Ann"} };
           const owned = Relation{ {name: "Ann", pet: "cat"} };
           const counted = owners extend {pets := count{image owned}};
           const grouped = owners extend {pets := image owned};
           const owning = owners extend {any := image (owned project {name})};
           var image := 1;
           image := image - 1;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("counted =", "Relation {name: Text, pets: Integer}"),
        (
            "grouped =",
            "Relation {name: Text, pets: Relation {pet: Text}}",
        ),
        ("owning =", "Relation {any: Boolean, name: Text}"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    let src = in_program(
        r#"const owners = Relation{ {name: "Ann"} };
           const owned = Relation{ {name: "Ann", pet: "cat"} };
           const n = 5;
           const unscoped = image owned;
           const apart = owners extend {x := image Relation{ {legs: 4} }};
           const number = owners extend {x := image n};
           const clash = owners extend {x := image Relation{ {name: 1} }};
           const twice = owners extend {inner := owners extend {y := image owned}};"#,
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`image` needs a tuple in scope, as the values that `extend` and `replace` \
                 compute have",
                "image"
            ),
            problem(
                "`image` needs its operand to share an attribute with the tuple in scope",
                "image"
            ),
            problem("`image` takes a relation, but this is `Integer`", "n"),
            problem(
                "`name` is `Integer` in the operand of `image`, but `Text` in the tuple in scope",
                "image"
            ),
            problem(
                "`name` is an attribute of more than one tuple in scope here",
                "image"
            ),
        ]
    );
}

#[test]
fn implies_takes_any_relations() {
    // `r implies s` is `not r or s`, with both operands' attributes, which the join around it
    // must give it, as `not` needs.
    let src = in_program(
        r#"const pets = Relation{ {name: "Ann", pet: "cat"} };
           const ruled = pets and (Relation{ {pet: "cat"} } implies Relation{ {name: "Ann"} });
           const flags = Relation{ {f: true} } implies Relation{ {f: false} };
           const plain = true implies false;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("ruled =", "Relation {name: Text, pet: Text}"),
        ("flags =", "Relation {f: Boolean}"),
        ("plain =", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    assert_eq!(
        problems(&in_program(
            "const loose = Relation{ {n: 1} } implies Relation{ {n: 2} };"
        )),
        [problem(
            "nothing gives `implies` its `n`, so it may have infinitely many tuples",
            "Relation{ {n: 1} } implies Relation{ {n: 2} }"
        )]
    );
}

#[test]
fn unions_take_relations_with_the_same_attributes() {
    // The unions keep their operands' heading, and `xor`, like `or`, joins the headings. Each
    // of them gives its operands what the join around it gives it, as `or` does.
    let src = in_program(
        r#"const a = Relation{ {n: 1}, {n: 2} };
           const b = Relation{ {n: 2}, {n: 3} };
           const flags = Relation{ {f: true} };
           const either = a union b;
           const all = union{a, b, a};
           const apart = a d_union Relation{ {n: 5} };
           const odd = xunion{a, b, a};
           const different = a xor b;
           const kept = a and (a xor b);
           const paired = a and (flags xor Relation{ {f: false} });
           const neither = true xor false;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("either =", "Relation {n: Integer}"),
        ("all =", "Relation {n: Integer}"),
        ("apart =", "Relation {n: Integer}"),
        ("odd =", "Relation {n: Integer}"),
        ("different =", "Relation {n: Integer}"),
        ("kept =", "Relation {n: Integer}"),
        ("paired =", "Relation {f: Boolean, n: Integer}"),
        ("neither =", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    let src = in_program(
        r#"const lopsided = Relation{ {n: 1} } union Relation{ {m: 1} };
           const mixed = d_union{Relation{ {n: 1} }, Relation{ {n: "x"} }};
           const number = Relation{ {n: 1} } xunion 3;
           const loose = Relation{ {n: 1} } xor Relation{ {f: true} };"#,
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`union` takes relations with the same attributes, but `m` isn't in every one",
                "union"
            ),
            problem(
                "`union` takes relations with the same attributes, but `n` isn't in every one",
                "union"
            ),
            problem(
                "`n` is `Integer` in one operand and `Text` in another",
                "d_union"
            ),
            problem("`xunion` takes relations, but this is `Integer`", "3"),
            problem(
                "nothing gives `xor` its `n`, which not every operand has, so it may have \
                 infinitely many tuples",
                "Relation{ {n: 1} } xor Relation{ {f: true} }"
            ),
        ]
    );
}

#[test]
fn tclose_takes_two_attributes_of_one_type() {
    let src = in_program(
        r#"const parent = Relation{ {up: "Ann", down: "Bo"} };
           const ancestors = parent tclose;
           const from_ann = parent tclose join Relation{ {up: "Ann"} };
           const tclose = 1;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for local in ["ancestors =", "from_ann ="] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some("Relation {down: Text, up: Text}"),
            "{local}"
        );
    }

    let src = in_program(
        r#"const one = Relation{ {x: 1} } tclose;
           const mixed = Relation{ {x: 1, y: "a"} } tclose;
           const three = Relation{ {x: 1, y: 2, z: 3} } tclose;
           const flag = true tclose;
           const number = 5 tclose;"#,
    );
    let unclosable = |ty: &str| {
        format!(
            "`tclose` takes a relation with two attributes of the same type, but this is `{ty}`"
        )
    };
    assert_eq!(
        problems(&src),
        [
            (unclosable("Relation {x: Integer}"), "Relation{ {x: 1} }"),
            (
                unclosable("Relation {x: Integer, y: Text}"),
                "Relation{ {x: 1, y: \"a\"} }"
            ),
            (
                unclosable("Relation {x: Integer, y: Integer, z: Integer}"),
                "Relation{ {x: 1, y: 2, z: 3} }"
            ),
            (unclosable("Boolean"), "true"),
            problem("`tclose` takes a relation, but this is `Integer`", "5"),
        ]
    );
}

#[test]
fn not_and_or_take_any_relations() {
    // `not` and `or` keep their operands' heading, and `or` joins the headings, as `and` does.
    // Booleans and Approximates are finitely many, so `not` of a relation of them, and an `or`
    // whose operands lack some, have finitely many tuples, and so do those that the join around
    // them gives what they need, however it is grouped. The operand of a `not` is given all it
    // needs.
    let src = format!(
        "function area{{width: Integer, height: Integer}} -> Integer [ width * height ];
         {}",
        in_program(
            "const nums = Relation{ {a: 1}, {a: 2} };
             const flags = Relation{ {f: true} };
             const others = nums and not Relation{ {a: 1} };
             const before = not Relation{ {a: 1} } and nums;
             const unflagged = not flags;
             const more = nums or Relation{ {a: 3} };
             const some = nums and (Relation{ {a: 1} } or Relation{ {a: 5} });
             const wrong = Relation{ {width: 2, height: 3, area: 7} } and not area;
             const pairs = nums and (Relation{ {a: 1} } or flags);
             const twice = not not flags;
             const neither = not (1 < 2) or false;"
        )
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("others =", "Relation {a: Integer}"),
        ("before =", "Relation {a: Integer}"),
        ("unflagged =", "Relation {f: Boolean}"),
        ("more =", "Relation {a: Integer}"),
        ("some =", "Relation {a: Integer}"),
        (
            "wrong =",
            "Relation {area: Integer, height: Integer, width: Integer}",
        ),
        ("pairs =", "Relation {a: Integer, f: Boolean}"),
        ("twice =", "Relation {f: Boolean}"),
        ("neither =", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // Integers are infinitely many, so something must give a `not` the attributes of its
    // operand, and an `or` the ones that not every operand has. A `not` that lacks them is the
    // problem, not what it applies to.
    let src = format!(
        "function area{{width: Integer, height: Integer}} -> Integer [ width * height ];
         {}",
        in_program(
            "const all_but = not Relation{ {a: 1} };
             const either = Relation{ {a: 1} } or Relation{ {b: 1} };
             const half = Relation{ {width: 2} } and not area;
             const double = not not Relation{ {a: 1} };"
        )
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "nothing gives `not` its `a`, so it may have infinitely many tuples",
                "not Relation{ {a: 1} }"
            ),
            problem(
                "nothing gives `or` its `a` and `b`, which not every operand has, so it may \
                 have infinitely many tuples",
                "Relation{ {a: 1} } or Relation{ {b: 1} }"
            ),
            problem(
                "nothing gives `not` its `area` and `height`, so it may have infinitely many \
                 tuples",
                "not area"
            ),
            problem(
                "nothing gives `not` its `a`, so it may have infinitely many tuples",
                "not not Relation{ {a: 1} }"
            ),
        ]
    );
}

#[test]
fn aggregates_take_an_attribute_named_after_them() {
    // The attribute's type picks the overload, and so the result's type.
    let src = in_program(
        r#"const pets = Relation{ {name: "Ann", legs: 4} };
           const total = sum{pets rename {legs as sum}};
           const mean = avg{Relation{ {avg: 1e0} }};
           const first = min{pets rename {name as min}};
           const most = max{Relation{ {max: 2e0} }};
           const every = all{pets extend {all := legs > 0}};
           const some = any{pets extend {any := legs = 2}};"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("total =", "Integer"),
        ("mean =", "Approximate"),
        ("first =", "Text"),
        ("most =", "Approximate"),
        ("every =", "Boolean"),
        ("some =", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // Without the attribute, or with one of a type the aggregate doesn't take, none fits.
    let src = in_program(
        r#"const a = sum{Relation{ {qty: 1} }};
           const b = max{Relation{ {max: true} }};
           const c = avg{Relation{ {avg: 1} }};"#,
    );
    assert_eq!(
        problems(&src),
        [
            problem("none of the `sum` functions take these arguments", "sum"),
            problem("none of the `max` functions take these arguments", "max"),
            problem(
                "`relation` takes `Relation {avg: Approximate, ...}`, but this argument is \
                 `Relation {avg: Integer}`",
                "Relation{ {avg: 1} }"
            ),
        ]
    );
}

#[test]
fn per_gives_an_aggregate_its_values() {
    // `value per relation` extends the relation with an attribute named after what is called,
    // and the relation's attributes are in scope in the value.
    let src = in_program(
        r#"const pets = Relation{ {name: "Ann", legs: 4} };
           const total = sum{legs per pets};
           const named = sum{legs * 2 per pets where name <> "Bo"};
           const every = all{legs > 0 per pets};
           const per = 3;
           const plain = per + 1;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for (local, ty) in [
        ("total =", "Integer"),
        ("named =", "Integer"),
        ("every =", "Boolean"),
        ("plain =", "Integer"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // It is `extend`, so the attribute must be new. The call's own problem is only the
    // argument's: an argument whose type isn't known doesn't make the call ambiguous.
    let src = in_program(
        r#"const pets = Relation{ {name: "Ann", legs: 4, sum: 1} };
           const total = sum{legs per pets};"#,
    );
    assert_eq!(
        problems(&src),
        [problem(
            "the relation already has an attribute `sum`",
            "per"
        )]
    );
}

#[test]
fn a_parameter_with_others_takes_relations_with_its_attributes() {
    // Any relation with a `qty` that is an Integer fits, whatever else it has.
    // Which overload fits depends on the attribute's type, not on the argument alone.
    let src = in_program(
        r#"const orders = Relation{ {qty: 2, item: "pen"} };
           const n = total{orders} + total{Relation{ {qty: 1} }};
           const t = total{Relation{ {qty: "one"} }} || "!";"#,
    );
    assert_eq!(problems_with_builtins(&src), []);

    let src = in_program(
        r#"const a = total{Relation{ {price: 1} }};
           const b = total{Relation{ {qty: 2e0} }};
           const c = total{true};"#,
    );
    let none = "none of the `total` functions take these arguments";
    assert_eq!(
        problems_with_builtins(&src),
        [
            problem(none, "total"),
            problem(none, "total"),
            problem(none, "total"),
        ]
    );
}

#[test]
fn only_the_preludes_functions_take_relations_of_any_heading() {
    // `Relation` always has a heading, and `...` in one is for the prelude's functions'
    // parameters.
    assert_eq!(
        problems(&format!("{PROGRAM}procedure p{{r: Relation}} [ ];")),
        [problem(
            "a relation type needs its heading: `Relation {...}` for any relation type, or one \
             such as `Relation {name: Text}`",
            "Relation"
        )]
    );
    let only = "`...` is only for the parameters of the prelude's functions, for now";
    assert_eq!(
        problems(&format!(
            "{PROGRAM}function f{{r: Relation {{a: Integer, ...}}}} -> Integer [ 1 ];"
        )),
        [problem(only, "...")]
    );
    assert_eq!(
        prelude_problems(
            "type Integer; function f{r: Relation {...}} -> Relation {...};
             procedure p{r: Relation {...}}; program {};"
        ),
        [problem(only, "..."), problem(only, "...")]
    );

    // Nor can an attribute's type or a literal's heading have it, nor a heading two.
    assert_eq!(
        problems(&format!(
            "{PROGRAM}procedure p{{r: Relation {{a: Relation {{...}}}}}} [
                 const s = Relation {{a: Integer, ...}} {{}};
             ];
             function g{{r: Relation {{..., ...}}}} -> Integer [ 1 ];"
        )),
        [
            problem(
                "an attribute's relation type has every attribute, so it can't have `...`",
                "..."
            ),
            problem(
                "a relation literal's heading has every attribute, so it can't have `...`",
                "..."
            ),
            problem(only, "..."),
            problem(
                "this heading already has `...`; it can have only one",
                "..."
            ),
        ]
    );
    assert_eq!(
        problems(&format!(
            "{PROGRAM}procedure p{{r: Relation {{a: Nope}}}} [ ];"
        )),
        [problem("there is no type named `Nope`", "Nope")]
    );
}

#[test]
fn variables_must_be_in_scope() {
    assert_eq!(
        problems(&in_program("call print{x};")),
        [problem("there is no `x` here", "x")]
    );
}

#[test]
fn arguments_go_by_name_by_shorthand_or_to_the_only_parameter() {
    for src in [
        in_program(r#"call print{line: "x"};"#),
        in_program(r#"call print{"x"};"#),
        format!("{PROGRAM}procedure say{{line: Text}} [ call print{{line}}; ];"),
        format!("{PROGRAM}procedure say{{words: Text}} [ call print{{words}}; ];"),
    ] {
        assert_eq!(problems(&src), [], "{src}");
    }
}

#[test]
fn arguments_that_dont_fit() {
    assert_eq!(
        problems(&in_program("call print{1};")),
        [problem(
            "`line` takes `Text`, but this argument is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_program(r#"call print{text: "x"};"#)),
        [
            problem("`print` needs an argument for `line`", "print"),
            problem("`print` has no parameter named `text`", r#"text: "x""#),
        ]
    );
    assert_eq!(
        problems(&in_program(r#"call print{"a", "b"};"#)),
        [
            problem("`print` needs an argument for `line`", "print"),
            problem(
                "say which parameter this argument is for, as in `name: value`",
                r#""a""#
            ),
            problem(
                "say which parameter this argument is for, as in `name: value`",
                r#""b""#
            ),
        ]
    );
    assert_eq!(
        problems(&in_program(r#"call print{line: "a", line: "b"};"#)),
        [
            problem("`line` is given more than once", r#"line: "a""#),
            problem("`line` is given more than once", r#"line: "b""#),
        ]
    );
}

#[test]
fn modes_must_agree() {
    assert_eq!(
        problems_with_builtins(&in_program(r#"call set{x: "a"};"#)),
        [problem("`x` must be passed as `out`", r#"x: "a""#)]
    );
    assert_eq!(
        problems(&in_program(r#"call print{out "a"};"#)),
        [
            problem(
                "`print` doesn't change `line`, so pass it without `out`",
                r#"out "a""#
            ),
            problem("only a variable can be passed as `out`", r#"out "a""#),
        ]
    );
}

#[test]
fn only_changeable_variables_are_passed_to_be_changed_and_only_once() {
    let src = format!("{PROGRAM}procedure p{{y: Text}} [ call set{{out x: y}}; ];");
    assert_eq!(
        problems_with_builtins(&src),
        [problem(
            "`y` can't be changed here, so it can't be passed as `out`",
            "out x: y"
        )]
    );

    let src = format!("{PROGRAM}procedure p{{out y: Text}} [ call two{{out a: y, out b: y}}; ];");
    assert_eq!(
        problems_with_builtins(&src),
        [
            problem(
                "`y` is passed to be changed more than once in this call",
                "out a: y"
            ),
            problem(
                "`y` is passed to be changed more than once in this call",
                "out b: y"
            ),
        ]
    );
}

#[test]
fn overloads_are_told_apart_by_their_headings() {
    let src = in_program(r#"call show{1}; call show{"a"};"#);
    assert_eq!(problems_with_builtins(&src), []);

    let src = in_program("call show{x: 1};");
    assert_eq!(
        problems_with_builtins(&src),
        [problem(
            "none of the `show` procedures take these arguments",
            "show"
        )]
    );

    let alike = format!("{PRELUDE}procedure show{{n: Integer}};\nprocedure show{{m: Integer}};\n");
    let src = in_program("call show{1};");
    assert_eq!(
        found(check_with(&alike, &src), &src),
        [problem("this call could mean more than one `show`", "show")]
    );
}

#[test]
fn syntax_errors_come_back_with_the_checkers_problems() {
    let src = in_program(r#"call writelm{"x"}; call"#);
    assert_eq!(
        problems(&src),
        [
            problem("there is no procedure named `writelm`", "writelm"),
            problem("expected a procedure name, found `]`", "]"),
        ]
    );
}

#[test]
fn calls_resolve_to_the_operator_they_call() {
    let checked = check(HELLO);
    let call = position(HELLO, "call write_line", "call ".len());
    assert_eq!(
        checked.resolution(call),
        Some(Declaration {
            source: Source::Prelude,
            position: position(PRELUDE, "procedure write_line", "procedure ".len()),
        })
    );

    let src = format!(
        "{PROGRAM}procedure say{{line: Text}} [ ];\nprocedure hi{{}} [ call say{{line: \"hi\"}}; ];"
    );
    assert_eq!(
        check(&src).resolution(position(&src, "call say", "call ".len())),
        Some(Declaration {
            source: Source::Program,
            position: position(&src, "procedure say", "procedure ".len()),
        })
    );
}

#[test]
fn overloaded_calls_resolve_by_heading() {
    let prelude = test_prelude();
    let src = in_program(r#"call show{1}; call show{"a"};"#);
    let checked = check_with(&prelude, &src);

    assert_eq!(
        checked.resolution(position(&src, "show{1}", 0)),
        Some(Declaration {
            source: Source::Prelude,
            position: position(&prelude, "show{n", 0),
        })
    );
    assert_eq!(
        checked.resolution(position(&src, "show{\"a\"}", 0)),
        Some(Declaration {
            source: Source::Prelude,
            position: position(&prelude, "show{t", 0),
        })
    );
}

#[test]
fn calls_that_dont_resolve_have_no_resolution() {
    let unknown = in_program(r#"call writelm{"x"};"#);
    assert_eq!(
        check(&unknown).resolution(position(&unknown, "writelm", 0)),
        None
    );

    let alike = format!("{PRELUDE}procedure show{{n: Integer}};\nprocedure show{{m: Integer}};\n");
    let src = in_program("call show{1};");
    assert_eq!(
        check_with(&alike, &src).resolution(position(&src, "show{1}", 0)),
        None
    );
}

#[test]
fn names_that_look_alike_are_alike() {
    // The parameter is written with `é` as one character, the argument with `e` and a combining
    // accent; both are the same name.
    let src = format!("{PROGRAM}procedure say{{caf\u{e9}: Text}} [ call print{{cafe\u{301}}}; ];");
    assert_eq!(problems(&src), []);
}

#[test]
fn integer_literals_can_be_any_size() {
    // Integers have no bound, so no literal is too large for one.
    let src = in_program(
        "call show{9223372036854775808}; call show{-100000000000000000000000000000000};",
    );
    assert_eq!(problems_with_builtins(&src), []);
}

#[test]
fn out_parameters_must_be_given_a_value() {
    let src = format!("{PROGRAM}procedure give{{out y: Text}} [ ];");
    assert_eq!(
        problems(&src),
        [problem(
            "`y` must be given a value before `give` returns",
            "y"
        )]
    );

    // Passing it on as an `out` argument gives it a value.
    let src = format!("{PROGRAM}procedure give{{out y: Text}} [ call set{{out x: y}}; ];");
    assert_eq!(problems_with_builtins(&src), []);
}

#[test]
fn out_parameters_have_no_value_until_given_one() {
    let read_first = format!(
        "{PROGRAM}procedure give{{out y: Text}} [ call print{{y}}; call set{{out x: y}}; ];"
    );
    assert_eq!(
        problems_with_builtins(&read_first),
        [problem("`y` has no value yet here", "y")]
    );

    let read_after = format!(
        "{PROGRAM}procedure give{{out y: Text}} [ call set{{out x: y}}; call print{{y}}; ];"
    );
    assert_eq!(problems_with_builtins(&read_after), []);

    // The value arrives when the call returns, so the call's other arguments can't read it.
    let same_call =
        format!("{PROGRAM}procedure give{{out y: Text}} [ call both{{out a: y, b: y}}; ];");
    assert_eq!(
        problems_with_builtins(&same_call),
        [problem("`y` has no value yet here", "y")]
    );
}

#[test]
fn assignment_changes_only_what_may_change() {
    let src = format!(
        "{PROGRAM}procedure p{{var n: Integer, out t: Text, line: Text}} [ n := 3; t := line; n := n; ];"
    );
    assert_eq!(problems(&src), []);
    assert_eq!(
        problems("program {var exit_code} [ exit_code := ExitCode{3}; ];"),
        []
    );

    let src = format!(r#"{PROGRAM}procedure p{{line: Text}} [ line := "x"; ];"#);
    assert_eq!(
        problems(&src),
        [problem(
            "`line` can't be changed here, so it can't be assigned",
            "line"
        )]
    );
}

#[test]
fn assignment_takes_a_value_of_the_variables_type() {
    let src = format!(r#"{PROGRAM}procedure p{{var n: Integer, t: Text}} [ n := "x"; n := t; ];"#);
    assert_eq!(
        problems(&src),
        [
            problem("`n` takes `Integer`, but this value is `Text`", "\"x\""),
            problem("`n` takes `Integer`, but this value is `Text`", "t"),
        ]
    );
}

#[test]
fn assignment_uses_variables_in_scope() {
    assert_eq!(
        problems(&in_program("x := y;")),
        [
            problem("there is no `x` here", "x"),
            problem("there is no `y` here", "y"),
        ]
    );
}

#[test]
fn assigning_an_out_parameter_gives_it_a_value() {
    let src = format!(r#"{PROGRAM}procedure give{{out y: Text}} [ y := "x"; call print{{y}}; ];"#);
    assert_eq!(problems(&src), []);

    // Not before the assignment, and not in the value it assigns.
    let src = format!(r#"{PROGRAM}procedure give{{out y: Text}} [ call print{{y}}; y := "x"; ];"#);
    assert_eq!(problems(&src), [problem("`y` has no value yet here", "y")]);
    let src = format!("{PROGRAM}procedure give{{out y: Text}} [ y := y; ];");
    assert_eq!(problems(&src), [problem("`y` has no value yet here", "y")]);
}

#[test]
fn each_argument_of_a_resolved_call_knows_its_parameter() {
    let src = format!(
        "{PROGRAM}procedure two{{a: Text, b: Text}} [ ];\n\
         procedure p{{a: Text}} [ call two{{a, b: \"x\"}}; call print{{\"y\"}}; ];"
    );
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert_eq!(
        checked.parameter(position(&src, "a, b", 0)).as_deref(),
        Some("a")
    );
    assert_eq!(
        checked.parameter(position(&src, "b: \"x\"", 0)).as_deref(),
        Some("b")
    );
    assert_eq!(
        checked.parameter(position(&src, "\"y\"", 0)).as_deref(),
        Some("line")
    );

    // An argument of a call that didn't resolve has no parameter.
    let unknown = in_program(r#"call writelm{"x"};"#);
    assert_eq!(
        check(&unknown).parameter(position(&unknown, "\"x\"", 0)),
        None
    );
}

#[test]
fn a_local_variable_is_in_scope_after_its_declaration() {
    assert_eq!(
        problems(&in_program(r#"var a: Text := "x"; call print{a};"#)),
        []
    );
    assert_eq!(
        problems(&in_program(r#"call print{a}; var a: Text := "x";"#)),
        [problem("there is no `a` here", "a")]
    );
    assert_eq!(
        problems(&in_program(r#"a := "x"; var a: Text;"#)),
        [problem("there is no `a` here", "a")]
    );

    // Not even in the value it is declared with.
    let src = in_program("var a: Integer := a;");
    assert_eq!(
        found(check(&src), &src),
        [problem("there is no `a` here", "a")]
    );
    assert_eq!(
        check(&src).diagnostics[0].span.start,
        position(&src, ":= a", ":= ".len())
    );
}

#[test]
fn no_two_variables_in_a_routine_share_a_name() {
    assert_eq!(
        problems(&in_program(r#"var a: Text := "x"; var a: Text := "y";"#)),
        [problem("`a` is already declared here", "a")]
    );
    assert_eq!(
        problems("program {var exit_code} [ var exit_code: Integer := 1; ];"),
        [problem("`exit_code` is already declared here", "exit_code")]
    );
}

#[test]
fn a_local_variable_has_its_declared_type_or_that_of_its_value() {
    assert_eq!(
        problems(&in_program(r#"var a: Integer := "x";"#)),
        [problem(
            "`a` takes `Integer`, but this value is `Text`",
            "\"x\""
        )]
    );
    assert_eq!(
        problems(&in_program("var a: Txt;")),
        [problem("there is no type named `Txt`", "Txt")]
    );

    // A copy of a copy has the type of the original.
    let src = in_program(r#"var a := "x"; var b := a; var c := b; call print{c};"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert_eq!(
        checked.local_type(position(&src, "c :=", 0)).as_deref(),
        Some("Text")
    );

    let src = "program {var exit_code} [ var code := exit_code; exit_code := code; ];";
    let checked = check(src);
    assert_eq!(checked.diagnostics, []);
    assert_eq!(
        checked.local_type(position(src, "code :=", 0)).as_deref(),
        Some("ExitCode")
    );

    // An inferred type is held to like a declared one.
    assert_eq!(
        problems(&in_program("var a := 1; call print{a};")),
        [problem(
            "`line` takes `Text`, but this argument is `Integer`",
            "a"
        )]
    );
}

#[test]
fn a_local_variable_has_no_value_until_given_one() {
    assert_eq!(
        problems(&in_program("var a: Text; call print{a};")),
        [problem("`a` has no value yet here", "a")]
    );
    assert_eq!(
        problems_with_builtins(&in_program(
            "var a: Text; call set{out x: a}; call print{a};"
        )),
        []
    );
    assert_eq!(
        problems(&in_program(r#"var a: Text; a := "x"; call print{a};"#)),
        []
    );

    // A local variable can be changed, so it can be passed to be changed.
    let src = format!(
        r#"{PROGRAM}procedure keep{{var t: Text}} [ ];
procedure p{{}} [ var a: Text := "x"; call keep{{var a}}; ];"#
    );
    assert_eq!(problems(&src), []);
}

#[test]
fn values_are_moved_when_nothing_needs_them_afterwards() {
    let src = format!(
        r#"{PROGRAM}procedure p{{line: Text, var v: Text, out t: Text}} [
    var a: Text := line;
    var b := a;
    call print{{a}};
    var c := b;
    t := c;
    var d := t;
    t := d;
    var e := v;
    var f := t;
];"#
    );
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    let moved =
        |declaration: &str| checked.moves(position(&src, declaration, declaration.len() - 1));

    // A parameter that belongs to the caller is never moved from, and `a` is read again.
    assert!(!moved(":= line"));
    assert!(!moved("b := a"));
    assert!(!moved("e := v"));

    // `b` and `c` aren't read again, and nor is `d`.
    assert!(moved("c := b"));
    assert!(moved("t := c"));
    assert!(moved("t := d"));

    // An `out` parameter is returned at the end, so `t` is moved from only where it gets a new
    // value afterwards.
    assert!(moved("d := t"));
    assert!(!moved("f := t"));
}

#[test]
fn a_local_constant_has_its_values_type_and_is_declared_once() {
    let src = in_program(r#"const a = "x"; const b = a; call print{b};"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert_eq!(
        checked.local_type(position(&src, "b =", 0)).as_deref(),
        Some("Text")
    );

    assert_eq!(
        problems(&in_program(r#"call print{a}; const a = "x";"#)),
        [problem("there is no `a` here", "a")]
    );
    assert_eq!(
        problems(&in_program("const a = 1; const a = 2;")),
        [problem("`a` is already declared here", "a")]
    );
    assert_eq!(
        problems(&in_program("var a: Integer; const a = 2;")),
        [problem("`a` is already declared here", "a")]
    );
}

#[test]
fn a_local_constant_never_changes() {
    assert_eq!(
        problems(&in_program(r#"const a = "x"; a := "y";"#)),
        [problem(
            "`a` can't be changed here, so it can't be assigned",
            "a"
        )]
    );
    assert_eq!(
        problems_with_builtins(&in_program(r#"const a = "x"; call set{out x: a};"#)),
        [problem(
            "`a` can't be changed here, so it can't be passed as `out`",
            "out x: a"
        )]
    );

    // It belongs to the routine, so its value can be moved where nothing needs it afterwards.
    let src = in_program(r#"const a = "x"; var b := a; call print{b};"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert!(checked.moves(position(&src, ":= a", ":= ".len())));
}

#[test]
fn operators_take_operands_of_their_type() {
    let src = in_program(r#"var a := 1 + 2 * 3; var b := "x" || "y"; var c := -a mod +2;"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert_eq!(
        checked.local_type(position(&src, "a :=", 0)).as_deref(),
        Some("Integer")
    );
    assert_eq!(
        checked.local_type(position(&src, "b :=", 0)).as_deref(),
        Some("Text")
    );

    // `+` and `-` take Integers or Approximates, and `||` Texts or Binaries, so their operands
    // must fit one of those together, as for `=`.
    assert_eq!(
        problems(&in_program(r#"var a := 1 + "x";"#)),
        [problem(
            "`+` doesn't take `Integer` and `Text`",
            "1 + \"x\""
        )]
    );
    assert_eq!(
        problems(&in_program(r#"var b := "x" || 1;"#)),
        [problem(
            "`||` doesn't take `Text` and `Integer`",
            "\"x\" || 1"
        )]
    );
    assert_eq!(
        problems(&in_program(r#"var c := -"x";"#)),
        [problem("`-` doesn't take `Text`", "-\"x\"")]
    );

    // An operator with one signature gives its result's type even when an operand is wrong,
    // so that the mistake is reported once.
    assert_eq!(
        problems(&in_program(r#"var b := "x" div 1; var i: Integer := b;"#)),
        [problem(
            "`div` takes `Integer`, but this operand is `Text`",
            "\"x\""
        )]
    );

    // An operation's type is its operator's result, held to like any other value's.
    assert_eq!(
        problems(&in_program("var t: Text := 1 + 2;")),
        [problem(
            "`t` takes `Text`, but this value is `Integer`",
            "1 + 2"
        )]
    );
}

#[test]
fn operators_call_the_functions_the_prelude_declares() {
    // What an operator takes and gives is what its function's declarations say, so with `add`
    // declared to give a Text, so does `+`.
    let prelude = "type Integer;\ntype Text;\nfunction add{left: Integer, right: Integer} -> Text;\n\
                   program {};\n";
    let src = "program {} [ var t: Text := 1 + 2; var n: Integer := 1 + 2; ];";
    assert_eq!(
        found(check_with(prelude, src), src),
        [problem(
            "`n` takes `Integer`, but this value is `Text`",
            "1 + 2"
        )]
    );

    // Each operation calls the overload its operands fit. The language's own operators, such
    // as `and`, call none.
    let src = in_program("var a := 1 + 2; var b := 1e0 + 2e0; var c := true and false;");
    let checked = check(&src);
    let text = |needle: &str| {
        let start = position(&src, needle, 0);
        start..start + needle.len()
    };
    let declared = |needle: &str| {
        Some(Declaration {
            source: Source::Prelude,
            position: position(PRELUDE, needle, 0),
        })
    };
    assert_eq!(
        checked.function(&text("1 + 2")),
        declared("add{left: Integer")
    );
    assert_eq!(
        checked.function(&text("1e0 + 2e0")),
        declared("add{left: Approximate")
    );
    assert_eq!(checked.function(&text("true and false")), None);

    // An operator calls only an overload whose parameters are its operands, so an `add` or a
    // `negate` with other parameters doesn't do.
    let prelude = "type Integer;\nfunction add{x: Integer, y: Integer} -> Integer;\n\
                   function negate{operand: Integer, extra: Integer} -> Integer;\nprogram {};\n";
    let src = "program {} [ var n := 1 + 2; var m := -n; ];";
    assert_eq!(
        found(check_with(prelude, src), src),
        [
            problem(
                "`+` calls `add{left, right}`, which isn't declared",
                "1 + 2"
            ),
            problem("`-` calls `negate{operand}`, which isn't declared", "-n"),
        ]
    );
}

#[test]
fn operands_are_read_like_any_value() {
    assert_eq!(
        problems(&in_program("var a := b + 1;")),
        [problem("there is no `b` here", "b")]
    );
    assert_eq!(
        problems(&in_program("var a: Integer; var b := a + 1;")),
        [problem("`a` has no value yet here", "a")]
    );

    // Only a variable can be passed to be changed, not an operation on one.
    let src = format!(
        "{PROGRAM}procedure keep{{var n: Integer}} [ ];\n\
         procedure p{{var m: Integer}} [ call keep{{var m + 1}}; ];"
    );
    assert_eq!(
        problems(&src),
        [problem(
            "only a variable can be passed as `var`",
            "var m + 1"
        )]
    );
}

#[test]
fn comparisons_and_logical_operators_are_booleans() {
    let src =
        in_program(r#"var a := 1 < 2; var b := "x" = "y" or not a; var c: Boolean := true and b;"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    for local in ["a :=", "b :="] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some("Boolean"),
            "{local}"
        );
    }

    // Every expression's type is known by its text's range.
    let at = |text: &str| {
        let start = position(&src, text, 0);
        start..start + text.len()
    };
    assert_eq!(
        checked.expression_type(&at("1 < 2")).as_deref(),
        Some("Boolean")
    );
    assert_eq!(
        checked.expression_type(&at("1")).as_deref(),
        Some("Integer")
    );
}

#[test]
fn a_comparison_takes_two_operands_of_one_type() {
    assert_eq!(problems(&in_program("var a := true = false;")), []);
    assert_eq!(
        problems(&in_program(r#"var a := 1 = "x";"#)),
        [problem(
            "`=` doesn't take `Integer` and `Text`",
            "1 = \"x\""
        )]
    );
    // Booleans are relations, so they compare as sets of tuples: `false` is below `true`.
    assert_eq!(problems(&in_program("var a := true < false;")), []);
}

#[test]
fn relations_compare_as_sets_of_tuples() {
    let src = in_program(
        r#"const a = Relation{ {n: 1} };
           const b = Relation{ {n: 1}, {n: 2} };
           const same = a = b;
           const different = a <> b;
           const subset = a <= b;
           const proper = a < b;
           const superset = b >= a;
           const larger = b > a;"#,
    );
    let checked = check(&src);
    assert_eq!(found(check(&src), &src), []);
    for local in [
        "same =",
        "different =",
        "subset =",
        "proper =",
        "superset =",
        "larger =",
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some("Boolean"),
            "{local}"
        );
    }

    // They must have the same attributes, of the same types.
    let src = in_program(
        r#"const a = Relation{ {n: 1} };
           const names = a <= Relation{ {m: 1} };
           const types = Relation{ {n: "x"} } < a;
           const scalar = a = 1;"#,
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`<=` compares relations with the same attributes, but these are \
                 `Relation {n: Integer}` and `Relation {m: Integer}`",
                "a <= Relation{ {m: 1} }"
            ),
            problem(
                "`<` compares relations with the same attributes, but these are \
                 `Relation {n: Text}` and `Relation {n: Integer}`",
                "Relation{ {n: \"x\"} } < a"
            ),
            problem(
                "`=` doesn't take `Relation {n: Integer}` and `Integer`",
                "a = 1"
            ),
        ]
    );
}

#[test]
fn the_logical_operators_take_relations() {
    assert_eq!(
        problems(&in_program("var a := 1 and true;")),
        [problem("`and` takes relations, but this is `Integer`", "1")]
    );
    assert_eq!(
        problems(&in_program("var a := true or 1;")),
        [problem("`or` takes relations, but this is `Integer`", "1")]
    );
    assert_eq!(
        problems(&in_program("var a := not 1;")),
        [problem("`not` takes relations, but this is `Integer`", "1")]
    );
    assert_eq!(
        problems(&in_program(r#"var a := "x" implies true;"#)),
        [problem(
            "`implies` takes relations, but this is `Text`",
            "\"x\""
        )]
    );
    assert_eq!(
        problems(&in_program("var n: Integer := 1 < 2;")),
        [problem(
            "`n` takes `Integer`, but this value is `Boolean`",
            "1 < 2"
        )]
    );
}

#[test]
fn an_if_expression_has_the_type_of_its_branches() {
    let src = in_program(
        r#"var a := if 1 < 2 then "x" else "y";
           var b := if true then (if false then 1 else 2) else 3;
           var c := a;
           const d = if c = "x" then c else a;"#,
    );
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    for (local, ty) in [
        ("a :=", "Text"),
        ("b :=", "Integer"),
        ("c :=", "Text"),
        ("d =", "Text"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
}

#[test]
fn an_if_expression_needs_a_boolean_condition_and_branches_of_one_type() {
    assert_eq!(
        problems(&in_program("var a := if 1 then 2 else 3;")),
        [problem(
            "a condition must be a `Boolean`, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_program(r#"var a := if true then 1 else "x";"#)),
        [problem(
            "this branch is `Text`, but the other is `Integer`; both branches of `if` must have the same type",
            "\"x\""
        )]
    );
    assert_eq!(
        problems(&in_program("var t: Text := if true then 1 else 2;")),
        [problem(
            "`t` takes `Text`, but this value is `Integer`",
            "if true then 1 else 2"
        )]
    );
}

#[test]
fn a_branch_is_moved_from_when_nothing_needs_it_afterwards() {
    let src =
        in_program(r#"var a := "x"; var b := "y"; var c := if true then a else b; call print{c};"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert!(checked.moves(position(&src, "then a", "then ".len())));
    assert!(checked.moves(position(&src, "else b", "else ".len())));

    // Here `a` is read again afterwards, so its branch can't move it.
    let src =
        in_program(r#"var a := "x"; var b := "y"; var c := if true then a else b; call print{a};"#);
    let checked = check(&src);
    assert!(!checked.moves(position(&src, "then a", "then ".len())));
    assert!(checked.moves(position(&src, "else b", "else ".len())));
}

#[test]
fn an_if_statement_needs_boolean_conditions() {
    assert_eq!(
        problems(&in_program("if 1 then [ ];")),
        [problem(
            "a condition must be a `Boolean`, but this is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_program("if true then [ ] else if 2 then [ ];")),
        [problem(
            "a condition must be a `Boolean`, but this is `Integer`",
            "2"
        )]
    );
}

#[test]
fn a_local_in_a_branch_is_in_scope_only_there() {
    let src = in_program(r#"if true then [ var a := "x"; call print{a}; ]; call print{a};"#);
    let checked = check(&src);
    assert_eq!(found(checked, &src), [problem("there is no `a` here", "a")]);

    // Sibling branches can each declare their own, but not one already in scope.
    assert_eq!(
        problems(&in_program(
            r#"if true then [ var a := "x"; ] else [ var a := 1; ];"#
        )),
        []
    );
    assert_eq!(
        problems(&in_program(
            r#"var a := "x"; if true then [ var a := "y"; ];"#
        )),
        [problem("`a` is already declared here", "a")]
    );

    // A local declared before the `if` is in scope in its branches, however deep.
    assert_eq!(
        problems(&in_program(
            r#"var a := "x"; if true then [ if false then [ call print{a}; ]; ];"#
        )),
        []
    );
}

#[test]
fn a_variable_has_a_value_after_an_if_only_if_every_branch_gives_it_one() {
    assert_eq!(
        problems(&in_program(
            r#"var a: Text; if true then [ a := "x"; ] else [ a := "y"; ]; call print{a};"#
        )),
        []
    );
    for partly in [
        r#"var a: Text; if true then [ a := "x"; ]; call print{a};"#,
        r#"var a: Text; if true then [ a := "x"; ] else if false then [ a := "y"; ]; call print{a};"#,
    ] {
        let src = in_program(partly);
        let problems = found(check(&src), &src);
        assert_eq!(
            problems,
            [problem("`a` has no value yet here", "a")],
            "{partly}"
        );
    }

    let src = format!(r#"{PROGRAM}procedure give{{out y: Text}} [ if true then [ y := "x"; ]; ];"#);
    assert_eq!(
        problems(&src),
        [problem(
            "`y` must be given a value before `give` returns",
            "y"
        )]
    );
    let src = format!(
        r#"{PROGRAM}procedure give{{out y: Text}} [ if true then [ y := "x"; ] else [ y := "z"; ]; ];"#
    );
    assert_eq!(problems(&src), []);
}

#[test]
fn a_value_is_moved_only_where_no_path_needs_it_afterwards() {
    // `a` is read in a branch after the copy, so the copy can't move it.
    let src = in_program(r#"var a := "x"; var b := a; if true then [ call print{a}; ];"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert!(!checked.moves(position(&src, "b := a", "b := ".len())));

    // The other branch's read isn't after the copy, so here it can.
    let src = in_program(r#"var a := "x"; if true then [ var b := a; ] else [ call print{a}; ];"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert!(checked.moves(position(&src, "b := a", "b := ".len())));
}

#[test]
fn a_loops_condition_must_be_a_boolean() {
    assert_eq!(
        problems(&in_program("while 1 loop [ ];")),
        [problem(
            "a condition must be a `Boolean`, but this is `Integer`",
            "1"
        )]
    );
}

#[test]
fn what_has_a_value_after_a_loop() {
    let lacks = |body: &str| {
        let src = in_program(body);
        assert_eq!(
            found(check(&src), &src),
            [problem("`a` has no value yet here", "a")],
            "{body}"
        );
    };

    // A `while` loop's body may not run at all.
    lacks(r#"var a: Text; while true loop [ a := "x"; ]; call print{a};"#);

    // A `loop ... while` loop's body always runs once, unless something skips the rest of it.
    assert_eq!(
        problems(&in_program(
            r#"var a: Text; loop [ a := "x"; ] while false; call print{a};"#
        )),
        []
    );
    lacks(
        r#"var a: Text; loop [ if true then [ break; ]; a := "x"; ] while false; call print{a};"#,
    );
    lacks(
        r#"var a: Text; loop [ if true then [ continue; ]; a := "x"; ] while false; call print{a};"#,
    );
}

#[test]
fn a_loops_body_is_fresh_each_pass() {
    let src = in_program(r#"while true loop [ var x: Text; call print{x}; x := "a"; ];"#);
    assert_eq!(
        found(check(&src), &src),
        [problem("`x` has no value yet here", "x")]
    );

    // The body's locals aren't in scope in a test after it.
    let src = in_program(r#"loop [ var line := "quit"; ] while line <> "quit";"#);
    assert_eq!(
        found(check(&src), &src),
        [problem("there is no `line` here", "line")]
    );
}

#[test]
fn a_value_the_next_pass_needs_isnt_moved() {
    let src = in_program(r#"var a := "x"; while true loop [ var b := a; call print{b}; ];"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert!(!checked.moves(position(&src, "b := a", "b := ".len())));

    // Here each pass gives `a` a new value before the next reads it.
    let src = in_program(r#"var a := "x"; while true loop [ var b := a; a := b || "y"; ];"#);
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    assert!(checked.moves(position(&src, "b := a", "b := ".len())));
}

#[test]
fn a_named_break_leaves_the_loop_it_names() {
    // A plain `break` leaves only the inner loop, so the assignment after it still runs.
    assert_eq!(
        problems(&in_program(
            r#"var a: Text; loop as outer [ loop [ break; ] while true; a := "x"; ] while false; call print{a};"#
        )),
        []
    );

    // `break outer` leaves both, skipping the assignment.
    let src = in_program(
        r#"var a: Text; loop as outer [ loop [ break outer; ] while true; a := "x"; ] while false; call print{a};"#,
    );
    assert_eq!(
        found(check(&src), &src),
        [problem("`a` has no value yet here", "a")]
    );
}

#[test]
fn approximates_have_their_own_operators() {
    // An operation's type follows its operands', through variables typed by their values.
    let src = in_program(
        "var a := 1.5e0 * 2e0; var b := a / 3e-1 - -a; var c := a < b; var d := 7 div 2;",
    );
    let checked = check(&src);
    assert_eq!(checked.diagnostics, []);
    let local = |name: &str| checked.local_type(position(&src, name, 0));
    assert_eq!(local("a :=").as_deref(), Some("Approximate"));
    assert_eq!(local("b :=").as_deref(), Some("Approximate"));
    assert_eq!(local("c :=").as_deref(), Some("Boolean"));
    assert_eq!(local("d :=").as_deref(), Some("Integer"));

    // Integers and Approximates don't mix, and each has its own division.
    assert_eq!(
        problems(&in_program("var a := 1 + 2e0;")),
        [problem(
            "`+` doesn't take `Integer` and `Approximate`",
            "1 + 2e0"
        )]
    );
    assert_eq!(
        problems(&in_program("var a := 1 / 2;")),
        [
            problem(
                "`/` takes `Approximate`, but this operand is `Integer`",
                "1"
            ),
            problem(
                "`/` takes `Approximate`, but this operand is `Integer`",
                "2"
            ),
        ]
    );
    assert_eq!(
        problems(&in_program("var a := 1e0 mod 2;")),
        [problem(
            "`mod` takes `Integer`, but this operand is `Approximate`",
            "1e0"
        )]
    );
    assert_eq!(
        problems(&in_program("var a: Integer := 1e0;")),
        [problem(
            "`a` takes `Integer`, but this value is `Approximate`",
            "1e0"
        )]
    );
}

#[test]
fn approximate_literals_must_be_in_range() {
    // Zero, however it is written, and the smallest positive Approximate are in range.
    assert_eq!(problems(&in_program("var a := 0e-999 + 4.9e-324;")), []);
    assert_eq!(
        problems(&in_program("var a := 1e309;")),
        [problem(
            "`1e309` is too large for an Approximate, whose largest value is 1.7976931348623157e308",
            "1e309"
        )]
    );
    assert_eq!(
        problems(&in_program("var a := 1e-999;")),
        [problem(
            "`1e-999` is too close to zero for an Approximate, whose smallest positive value is 5e-324",
            "1e-999"
        )]
    );
}

#[test]
fn a_value_of_a_subtype_is_a_value_of_its_supertypes() {
    // An argument for a `const` parameter, through one supertype or two, and either of two.
    let src = in_program(
        "var a := pulls{s: console{}};
         var b := feeds{s: console{}};
         var c := any{s: keyboard{}};
         var d := any{s: console{}};",
    );
    assert_eq!(problems_with_streams(&src), []);

    // An operand, a variable's value, an attribute's, and a function's result.
    let src = format!(
        "{}\nfunction first{{}} -> Stream [ keyboard{{}} ];",
        in_program(
            "var same := keyboard{} = console{};
             var s: Stream := keyboard{};
             s := console{};
             const r = Relation {s: Stream} { {s: keyboard{}}, {s: anything{}} };",
        )
    );
    assert_eq!(problems_with_streams(&src), []);
    let checked = check_with(&format!("{PRELUDE}{STREAMS}"), &src);
    assert_eq!(
        checked.local_type(position(&src, "same", 0)).as_deref(),
        Some("Boolean")
    );
}

#[test]
fn a_value_of_a_supertype_is_not_a_value_of_its_subtypes() {
    let src = format!(
        "{}\nfunction second{{}} -> ReadStream [ anything{{}} ];",
        in_program(
            "var a := pulls{s: anything{}};
             var b := feeds{s: keyboard{}};
             var k: ReadStream := anything{};",
        )
    );
    assert_eq!(
        problems_with_streams(&src),
        [
            problem(
                "`s` takes `ReadStream`, but this argument is `Stream`",
                "s: anything{}"
            ),
            problem(
                "`s` takes `WriteStream`, but this argument is `ReadStream`",
                "s: keyboard{}"
            ),
            problem(
                "`k` takes `ReadStream`, but this value is `Stream`",
                "anything{}"
            ),
            problem(
                "`second` gives `ReadStream`, but this is `Stream`",
                "anything{}"
            ),
        ]
    );
}

#[test]
fn a_variable_passed_to_be_changed_has_its_parameters_type() {
    // A procedure could put any value of its parameter's type in the variable, which might not
    // be of the variable's.
    let src = in_program("var k: ReadWriteStream := console{}; call reopen{var s: k};");
    assert_eq!(
        problems_with_streams(&src),
        [problem(
            "`s` takes `ReadStream`, but this argument is `ReadWriteStream`",
            "var s: k"
        )]
    );
}

#[test]
fn the_runtime_supplies_a_value_of_a_subtype_as_a_constant() {
    // A constant can be asked for as any supertype of what is supplied, but a variable must be
    // asked for as what it is, since the runtime would be given back a value of another type.
    let src = "program {const output: Stream, const input: ReadStream} [ ];";
    assert_eq!(problems(src), []);
    let prelude = PRELUDE.replace("program {\n", "program {\n    var port: ReadWriteStream,\n");
    assert_ne!(prelude, PRELUDE);
    let src = "program {var port: ReadStream, const output: ReadStream} [ ];";
    assert_eq!(
        found(check_with(&prelude, src), src),
        [
            problem(
                "the runtime supplies `port` as `ReadWriteStream`, not `ReadStream`",
                "port"
            ),
            problem(
                "the runtime supplies `output` as `WriteStream`, not `ReadStream`",
                "output"
            ),
        ]
    );
}

#[test]
fn an_alias_is_the_type_it_stands_for() {
    // Anywhere a type is written, even in another alias, and in the program's heading.
    let src = r#"type alias Pets = Relation {name: Text, legs: Integer};
        type alias Animals = Pets;
        type alias Owners = Relation {owner: Text, pets: Pets};
        type alias Flag = Boolean;
        type alias Code = ExitCode;
        function both{f: Flag, g: Boolean} -> Flag [ f and g ];
        program {var exit_code: Code} [
            var pets: Pets := Relation{ {name: "Rex", legs: 4} };
            var animals: Animals := pets;
            var owners: Owners := Relation{ {owner: "Ann", pets: animals} };
            var flag := both{f: true, g: false};
            exit_code := ExitCode{count{owners}};
        ];"#;
    let checked = check(src);
    for (local, ty) in [
        ("animals:", "Relation {legs: Integer, name: Text}"),
        (
            "owners:",
            "Relation {owner: Text, pets: Relation {legs: Integer, name: Text}}",
        ),
        ("flag :=", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
    assert_eq!(found(checked, src), []);

    // Its name leads to its declaration.
    let checked = check(src);
    assert_eq!(
        checked.type_declaration(position(src, "Pets;", 0)),
        Some(Declaration {
            source: Source::Program,
            position: position(src, "Pets =", 0)
        })
    );

    // It can't stand for a type written with itself, nor share a name, nor name what isn't.
    assert_eq!(
        problems(
            "type alias Loop = Relation {next: Loop};
             type alias A = B;
             type alias B = A;
             type alias Integer = Text;
             type alias Lost = Relation {x: Nowhere};
             type alias Open = Relation {a: Integer, ...};
             program {} [ ];"
        ),
        [
            problem(
                "`Loop` stands for a type written with `Loop` itself",
                "Loop"
            ),
            problem("`A` stands for a type written with `A` itself", "A"),
            problem("`B` stands for a type written with `B` itself", "B"),
            problem("there is more than one type named `Integer`", "Integer"),
            problem("there is no type named `Nowhere`", "Nowhere"),
            problem(
                "`...` is only for the parameters of the prelude's functions, for now",
                "..."
            ),
        ]
    );
}

#[test]
fn supertypes_are_types_and_never_lead_back() {
    assert_eq!(
        prelude_problems("type A is B; type B is {A, Text}; type C is C; type D is Nothing;"),
        [
            problem(
                "`A` is its own supertype, by way of the types it is declared under",
                "A"
            ),
            problem(
                "`B` is its own supertype, by way of the types it is declared under",
                "B"
            ),
            problem("there is no type named `Text`", "Text"),
            problem(
                "`C` is its own supertype, by way of the types it is declared under",
                "C"
            ),
            problem("there is no type named `Nothing`", "Nothing"),
        ]
    );

    // A supertype's name is a use of the type, like any other.
    let src = "type A; type B is A;";
    assert_eq!(
        check_prelude(src).type_declaration(position(src, "is A", "is ".len())),
        Some(Declaration {
            source: Source::Prelude,
            position: position(src, "A;", 0),
        })
    );

    // Only the prelude declares types, with supertypes or not.
    let src = format!("{PROGRAM}type Name is Text;");
    assert_eq!(
        problems(&src),
        [problem(
            "`Name` has a supertype but no definition, which a program's types can't have yet",
            "Name"
        )]
    );
}

#[test]
fn value_from_gives_the_type_of_the_only_attribute() {
    let src = in_program(
        r#"const t = value_from{Relation{ {line: "hi"} }};
           const n = value_from{Relation{ {n: 1} }} + 1;
           const r = value_from{Relation{ {inner: Relation{ {a: 1} }} }};"#,
    );
    assert_eq!(problems(&src), []);
    let checked = check(&src);
    for (local, ty) in [
        ("t =", "Text"),
        ("n =", "Integer"),
        ("r =", "Relation {a: Integer}"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // Its argument must be a relation with one attribute, and it can't stand for a relation.
    let src = in_program(
        "const two = value_from{Relation{ {a: 1, b: 2} }};
         const scalar = value_from{3};
         const none = value_from{true};
         const g = value_from;",
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`relation` takes `Relation {_: type T}`, but this argument is \
                 `Relation {a: Integer, b: Integer}`",
                "Relation{ {a: 1, b: 2} }"
            ),
            problem(
                "`relation` takes `Relation {_: type T}`, but this argument is `Integer`",
                "3"
            ),
            problem(
                "`relation` takes `Relation {_: type T}`, but this argument is `Boolean`",
                "true"
            ),
            problem(
                "`value_from` can't be a relation, since it works on relations of any type",
                "value_from"
            ),
        ]
    );
}

#[test]
fn tuple_from_gives_the_only_tuple() {
    let src = in_program(
        r#"const pets = Relation{ {name: "Rex", legs: 4} };
           const rex = tuple_from{pets};
           const empty = tuple_from{true};
           const nested = tuple_from{Relation{ {at: {x: 1}} }};"#,
    );
    assert_eq!(problems(&src), []);
    let checked = check(&src);
    for (local, ty) in [
        ("rex =", "Tuple {legs: Integer, name: Text}"),
        ("empty =", "Tuple {}"),
        ("nested =", "Tuple {at: Tuple {x: Integer}}"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }

    // Its argument must be a relation, and it can't stand for a relation.
    let src = in_program(
        "const scalar = tuple_from{3}; const t = tuple_from{{a: 1}}; const g = tuple_from;",
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`relation` takes `Relation {...}`, but this argument is `Integer`",
                "3"
            ),
            problem(
                "`relation` takes `Relation {...}`, but this argument is `Tuple {a: Integer}`",
                "{a: 1}"
            ),
            problem(
                "`tuple_from` can't be a relation, since it works on relations of any type",
                "tuple_from"
            ),
        ]
    );
}

#[test]
fn a_parameters_heading_is_its_arguments() {
    // `t` must have the heading of `r`'s argument, and so must the result.
    let prelude = format!(
        "{PRELUDE}function both{{r: Relation {{...}}, t: Tuple heading of r}} -> Relation heading of r;\n"
    );
    let src = in_program(
        "const same = both{r: Relation{ {x: 1} }, t: {x: 2}};
         const mixed = both{r: Relation{ {x: 1} }, t: {y: 2}};",
    );
    let checked = check_with(&prelude, &src);
    assert_eq!(
        checked.local_type(position(&src, "same", 0)).as_deref(),
        Some("Relation {x: Integer}")
    );
    assert_eq!(
        found(checked, &src),
        [problem(
            "the arguments of `both` give `heading of r` more than one heading",
            "both"
        )]
    );
}

#[test]
fn a_type_variable_has_one_type_in_each_call() {
    let prelude = format!("{PRELUDE}function pick{{a: type T, b: type T}} -> type T;\n");
    let src = in_program(r#"const same = pick{a: 1, b: 2}; const mixed = pick{a: 1, b: "x"};"#);
    let checked = check_with(&prelude, &src);
    assert_eq!(
        checked.local_type(position(&src, "same", 0)).as_deref(),
        Some("Integer")
    );
    assert_eq!(
        found(checked, &src),
        [problem(
            "the arguments of `pick` give `type T` more than one type",
            "pick"
        )]
    );
}

#[test]
fn type_variables_and_any_name_are_for_the_preludes_functions() {
    let src = format!(
        "{PROGRAM}function f{{r: Relation {{_: type T}}}} -> type T [ value_from{{r}} ];
         procedure p{{x: type U}} [ ];"
    );
    let misplaced =
        "type variables are only for the signatures of the prelude's functions, for now";
    assert_eq!(
        problems(&src),
        [
            problem(
                "`_` is only for the parameters of the prelude's functions, for now",
                "_"
            ),
            problem(misplaced, "type T"),
            problem(misplaced, "type T"),
            problem(misplaced, "type U"),
        ]
    );
    assert_eq!(
        problems(&format!(
            "{PROGRAM}procedure p{{r: Integer, t: Tuple heading of r}} [ ];"
        )),
        [problem(
            "`heading of` is only for the signatures of the prelude's functions, for now",
            "Tuple heading of r"
        )]
    );

    // In the prelude, a variable in a function's result must be in a parameter's type too, a
    // heading must be a parameter's, and `_` is only for parameters.
    assert_eq!(
        prelude_problems(
            "type Integer; function f{x: Integer} -> type T; procedure p{r: Relation {_: Integer}};
             function g{x: Integer} -> Tuple heading of y;"
        ),
        [
            problem(
                "`type T` must be in a parameter's type too, which gives it its type",
                "f"
            ),
            problem(
                "`_` is only for the parameters of the prelude's functions, for now",
                "_"
            ),
            problem("there is no parameter `y` to take a heading from", "g"),
        ]
    );
}

#[test]
fn only_a_break_leaves_a_loop_with_no_condition() {
    // So a variable that every `break` follows an assignment to has a value after the loop,
    // which it wouldn't after a loop that tests a condition before its body, since the test
    // could end it before the body runs.
    let src = "program {var exit_code} [
        var n: Integer;
        loop [ n := 3; break; ];
        exit_code := ExitCode{n};
    ];";
    assert_eq!(problems(src), []);
    let src = "program {var exit_code} [
        var n: Integer;
        while true loop [ n := 3; break; ];
        exit_code := ExitCode{n};
    ];";
    assert_eq!(problems(src), [problem("`n` has no value yet here", "n")]);
}

#[test]
fn streams_are_read_from_and_written_to_as_their_types_allow() {
    let src = "program {input, output, error} [
        var line: Relation {line: Text};
        call read_line{stream: input, out line};
        call write_line{stream: output, line: \"hi\"};
        call write{stream: error, text: \"!\"};
        var same := output = error;
        call write_line{stream: input, line: \"no\"};
        call read_line{stream: output, out line};
    ];";
    assert_eq!(
        problems(src),
        [
            problem(
                "`stream` takes `WriteStream`, but this argument is `ReadStream`",
                "stream: input"
            ),
            problem(
                "`stream` takes `ReadStream`, but this argument is `WriteStream`",
                "stream: output"
            ),
        ]
    );
    let checked = check(src);
    assert_eq!(
        checked.local_type(position(src, "same", 0)).as_deref(),
        Some("Boolean")
    );
}

#[test]
fn streams_are_ephemeral_values() {
    // A stream is a value of Ephemeral, which has equality, so any two ephemeral values compare,
    // and a relation holds them like any other values: streams of either kind in one whose
    // heading says Stream.
    let src = "program {input, output} [
        var some: Ephemeral := input;
        var same := some = output;
        const streams = Relation {stream: Stream} { {stream: input}, {stream: output} };
        var input_again: ReadStream := some;
    ];";
    assert_eq!(
        problems(src),
        [problem(
            "`input_again` takes `ReadStream`, but this value is `Ephemeral`",
            "some"
        )]
    );
    assert_eq!(
        check(src).local_type(position(src, "same", 0)).as_deref(),
        Some("Boolean")
    );
}

#[test]
fn a_transaction_ends_at_its_end_or_at_a_commit() {
    // Its block is a scope of its own, and what follows it comes after its end or a `commit`,
    // which may skip the rest of the block.
    let src = in_program(
        r#"var a: Text;
           transaction [ a := "x"; var b := a; ];
           call print{a};
           var c: Text;
           transaction [ if true then [ commit; ]; c := "y"; ];
           call print{c};
           call print{b};"#,
    );
    assert_eq!(
        problems(&src),
        [
            problem("`c` has no value yet here", "c"),
            problem("there is no `b` here", "b"),
        ]
    );

    // A function changes nothing, so it has no transactions.
    let src = format!("{PROGRAM}function f{{}} -> Integer [ transaction [ ]; 1 ];");
    assert_eq!(
        problems(&src),
        [problem(
            "a function changes nothing, so it can't have a transaction",
            "transaction"
        )]
    );
}

#[test]
fn global_variables_are_reached_only_through_transactions() {
    let src = format!(
        "{}\nvar left: Integer := 3;\nvar names: Relation {{name: Text}};\nvar copy := left;\n\
         procedure keep{{var v: Integer}} [ ];\n\
         function peek{{}} -> Integer [ left ];",
        in_program(
            r#"transaction [
                   left := left - 1;
                   names := names union Relation{ {name: "Ann"} };
                   var count := left;
               ];
               left := 0;
               call print{line: "x"};
               transaction [ call keep{var v: left}; ];
               transaction [ var left := "hidden"; call print{line: left}; ];"#,
        )
    );
    let outside = "is in the program's database, so only a transaction can read or change it";
    assert_eq!(
        problems(&src),
        [
            problem(&format!("`left` {outside}"), "left"),
            problem(
                "`left` is in the program's database, so it can't be passed as `var`",
                "var v: left"
            ),
            problem(&format!("`left` {outside}"), "left"),
            problem(&format!("`left` {outside}"), "left"),
        ]
    );

    // A global's type is its declared one, or its value's.
    let src = format!(
        "{}\nvar greeting := \"hi\";",
        in_program("transaction [ var g := greeting; ];")
    );
    assert_eq!(problems(&src), []);
    assert_eq!(
        check(&src)
            .local_type(position(&src, "greeting :=", 0))
            .as_deref(),
        Some("Text")
    );
}

#[test]
fn global_variables_have_values_from_the_start() {
    // A relation, Boolean among them, starts empty; anything else must be given its value.
    let src = format!(
        "{PROGRAM}var names: Relation {{name: Text}};\nvar done: Boolean;\nvar left: Integer;\n\
         var wrong: Text := 1;\nvar left: Integer := 2;"
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`left` must be declared with its value, since a global of type `Integer` can't \
                 be without one",
                "left"
            ),
            problem(
                "there is more than one global variable or constant named `left`",
                "left"
            ),
            problem("`wrong` takes `Text`, but this value is `Integer`", "1"),
            problem(
                "there is more than one global variable or constant named `left`",
                "left"
            ),
        ]
    );
    assert_eq!(
        prelude_problems("type Integer; var left: Integer := 1;"),
        [problem(
            "the prelude can't declare global variables yet",
            "left"
        )]
    );
}

#[test]
fn global_constants_are_in_scope_everywhere_without_a_transaction() {
    // A global constant is read by functions, procedures, and the values of other globals, in
    // any order of declaration, and with no transaction, since it isn't in the database. A local
    // hides it from its declaration on.
    let src = format!(
        "{PROGRAM}const twice: Integer = limit * 2;\nconst limit = 3;\nvar left: Integer := limit;\n\
         function area{{radius: Approximate}} -> Approximate [ pi * radius * radius ];\n\
         procedure p{{}} [ var n := twice + limit; const limit = \"hidden\"; call print{{limit}}; ];\n\
         const again = copy;\nconst copy = limit;\nvar right := again;\nconst half = pi;"
    );
    assert_eq!(problems(&src), []);
    let checked = check(&src);
    // A global's type is its value's, also where its value is a copy of another constant's.
    for (constant, ty) in [
        ("twice:", "Integer"),
        ("limit =", "Integer"),
        ("limit = \"", "Text"),
        ("again =", "Integer"),
        ("copy =", "Integer"),
        ("right :=", "Integer"),
        ("half =", "Approximate"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, constant, 0)).as_deref(),
            Some(ty),
            "{constant}"
        );
    }

    // A local constant can be declared with its type too, which its value must fit.
    let src = in_program("const n: Integer = 1; const t: Text = 2; call print{t};");
    assert_eq!(
        problems(&src),
        [problem(
            "`t` takes `Text`, but this value is `Integer`",
            "2"
        )]
    );
}

#[test]
fn global_constants_never_change() {
    // A constant can't be assigned or passed to be changed, its value must fit its declared
    // type, and no two globals share a name, the prelude's `pi` among them.
    let src = format!(
        "{}\nconst limit = 3;\nconst typed: Text = 3;\nconst pi = 3e0;\nconst left = 1;\n\
         var left: Integer := 2;\nprocedure change{{var n: Integer}} [ ];",
        in_program("limit := 4; call change{var n: limit};")
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`limit` can't be changed here, so it can't be assigned",
                "limit"
            ),
            problem(
                "`limit` can't be changed here, so it can't be passed as `var`",
                "var n: limit"
            ),
            problem("`typed` takes `Text`, but this value is `Integer`", "3"),
            problem(
                "there is more than one global variable or constant named `pi`",
                "pi"
            ),
            problem(
                "there is more than one global variable or constant named `left`",
                "left"
            ),
            problem(
                "there is more than one global variable or constant named `left`",
                "left"
            ),
        ]
    );

    // A global variable is in the database, so a constant's value can't read one.
    let src = format!("{PROGRAM}var g: Integer := 1;\nconst c = g;");
    assert_eq!(
        problems(&src),
        [problem(
            "`g` is in the program's database, so only a transaction can read or change it",
            "g"
        )]
    );

    // A prelude's constant declared without a type has its value's, as the prelude's own check
    // works it out, though the program's doesn't look at the value.
    let prelude = format!("{PRELUDE}const tau = 2e0 * pi;\nconst also = tau;");
    assert_eq!(prelude_problems(&prelude), []);
    let src = in_program("var turn: Approximate := tau; var name: Text := also;");
    assert_eq!(
        found(check_with(&prelude, &src), &src),
        [problem(
            "`name` takes `Text`, but this value is `Approximate`",
            "also"
        )]
    );
}

#[test]
fn a_constant_is_not_worked_out_from_itself() {
    // Directly, through other constants, through a function it calls, or through a function it
    // stands for as a relation. A function may call itself, and a procedure value's procedure
    // may read the constant, since making the value doesn't run the procedure.
    let src = format!(
        "{PROGRAM}const a = b + 1;\nconst b = a;\nconst c = twice{{}};\n\
         function twice{{}} -> Integer [ c * 2 ];\n\
         const d = Relation{{ {{n: 1}} }} and half;\n\
         function half{{n: Integer}} -> Integer [ n div 2 + count{{d}} ];\n\
         const e = factorial{{n: 5}};\n\
         function factorial{{n: Integer}} -> Integer [ if n = 0 then 1 else n * factorial{{n: n - 1}} ];\n\
         const greet = say{{line: \"hi\"}};\n\
         procedure say{{stream: WriteStream, line: Text}} [ call greet{{stream}}; ];"
    );
    assert_eq!(
        problems(&src),
        [
            problem("`a` is worked out from `a` itself", "a"),
            problem("`b` is worked out from `b` itself", "b"),
            problem("`c` is worked out from `c` itself", "c"),
            problem("`d` is worked out from `d` itself", "d"),
        ]
    );
}

#[test]
fn a_tuple_literal_has_the_tuple_type_of_its_values() {
    let src = in_program(
        r#"const p = {y: "up", x: 1};
           const e = {};
           const nested = {at: p, pets: Relation{ {name: "Ann"} }};
           var q: Tuple {x: Integer, y: Text} := p;
           const pick = value_from{Relation{ {t: p} }};
           const r = Relation{ {at: p}, {at: {x: 2, y: "down"}} };
           var same := p = q;
           var other := p <> {x: 2, y: "up"};"#,
    );
    let checked = check(&src);
    for (local, ty) in [
        ("p =", "Tuple {x: Integer, y: Text}"),
        ("e =", "Tuple {}"),
        (
            "nested =",
            "Tuple {at: Tuple {x: Integer, y: Text}, pets: Relation {name: Text}}",
        ),
        ("pick =", "Tuple {x: Integer, y: Text}"),
        ("r =", "Relation {at: Tuple {x: Integer, y: Text}}"),
        ("same :=", "Boolean"),
        ("other :=", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
    assert_eq!(found(checked, &src), []);
}

#[test]
fn tuples_are_compared_only_for_equality_and_only_of_one_type() {
    let src = in_program(
        "const p = {x: 1, y: 2};
         var a := p = {x: 1};
         var b := p < p;
         var c := p = Relation{ {x: 1, y: 2} };
         var d: Tuple {x: Integer} := p;
         var e: Tuple {x: Unknown};",
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`=` compares tuples of the same type, but these are \
                 `Tuple {x: Integer, y: Integer}` and `Tuple {x: Integer}`",
                "p = {x: 1}"
            ),
            problem(
                "`<` doesn't take `Tuple {x: Integer, y: Integer}` and \
                 `Tuple {x: Integer, y: Integer}`",
                "p < p"
            ),
            problem(
                "`=` doesn't take `Tuple {x: Integer, y: Integer}` and \
                 `Relation {x: Integer, y: Integer}`",
                "p = Relation{ {x: 1, y: 2} }"
            ),
            problem(
                "`d` takes `Tuple {x: Integer}`, but this value is \
                 `Tuple {x: Integer, y: Integer}`",
                "p"
            ),
            problem("there is no type named `Unknown`", "Unknown"),
        ]
    );
}

#[test]
fn a_relation_literal_lists_tuples_of_one_type() {
    // Its tuples can be any expressions whose values are tuples.
    let src = format!(
        "{}\nfunction pet{{name: Text}} -> Tuple {{name: Text, legs: Integer}} [ {{name, legs: 4}} ];",
        in_program(
            r#"const p = {a: 1, b: 2};
               const r = Relation{p};
               const pets = Relation{ {name: "Tweety", legs: 2}, pet{name: "Rex"} };
               const typed = Relation {a: Integer, b: Integer} {p, {a: 3, b: 4}};
               const n = 3;
               const bad1 = Relation{n};
               const bad2 = Relation {a: Integer} {p};
               const bad3 = Relation{p, {a: 1}};"#
        )
    );
    let checked = check(&src);
    for (local, ty) in [
        ("r =", "Relation {a: Integer, b: Integer}"),
        ("pets =", "Relation {legs: Integer, name: Text}"),
        ("typed =", "Relation {a: Integer, b: Integer}"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
    assert_eq!(
        found(checked, &src),
        [
            problem(
                "a relation literal lists tuples, but this is `Integer`",
                "n"
            ),
            problem(
                "this relation's tuples are `Tuple {a: Integer}`, but this one is \
                 `Tuple {a: Integer, b: Integer}`",
                "p"
            ),
            problem(
                "this tuple is `Tuple {a: Integer, b: Integer}`, but another of this \
                 relation's is `Tuple {a: Integer}`",
                "p"
            ),
        ]
    );
}

#[test]
fn a_tuples_attribute_is_read_with_a_point() {
    let src = in_program(
        r#"const p = {name: "Rex", at: {x: 1, y: 2}};
           const name = p.name;
           const y = p.at.y;
           const pets = Relation{ {who: p} };
           const names = pets extend {name := who.name} project {name};
           const n = 3;
           const e1 = n.a;
           const e2 = p.b;
           const e3 = pets.who;
           const e4 = {}.a;"#,
    );
    let checked = check(&src);
    for (local, ty) in [
        ("name =", "Text"),
        ("y =", "Integer"),
        ("names =", "Relation {name: Text}"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
    assert_eq!(
        found(checked, &src),
        [
            problem(
                "`.a` takes a tuple, or a value of a type with components, but this is `Integer`",
                "n"
            ),
            problem(
                "there is no `b` in `Tuple {at: Tuple {x: Integer, y: Integer}, name: Text}`",
                "b"
            ),
            problem(
                "`.who` takes a tuple, or a value of a type with components, but this is \
                 `Relation {who: Tuple {at: Tuple {x: Integer, y: Integer}, name: Text}}`",
                "pets"
            ),
            problem("there is no `a` in `Tuple {}`", "a"),
        ]
    );
}

/// A type with a definition, as the tests below declare it.
const LENGTH: &str =
    "type Length {\n    {value: Approximate}\n        constraint value >= 0e0,\n};\n";

#[test]
fn a_type_with_a_definition_has_a_selector_and_components() {
    // The selector is a function named after the type, whose parameters are the components,
    // `.` reads a component, `=` and `<>` are the language's own, and a program can give the
    // type other operators with functions of its own.
    let src = format!(
        "{PROGRAM}{LENGTH}\
         function greater_or_equal{{left: Length, right: Length}} -> Boolean [\n\
             left.value >= right.value\n\
         ];\n\
         procedure p{{}} [\n\
             const a = Length{{3e0}};\n\
             const b = Length{{value: 4e0}};\n\
             var longer := b >= a;\n\
             var same := a = b;\n\
             var size := a.value;\n\
             const lengths = Relation{{ {{l: a}}, {{l: b}} }};\n\
         ];"
    );
    assert_eq!(problems(&src), []);
    let checked = check(&src);
    for (local, ty) in [
        ("a =", "Length"),
        ("b =", "Length"),
        ("longer :=", "Boolean"),
        ("same :=", "Boolean"),
        ("size :=", "Approximate"),
        ("lengths =", "Relation {l: Length}"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
}

/// A type with two possible representations, and its implementation, as the tests below declare
/// them.
const POINT: &str = "type Point {\n\
    {x: Approximate, y: Approximate},\n\
    {r: Approximate, theta: Approximate}\n\
        constraint r >= 0e0,\n\
};\n\
implementation for type Point {\n\
    x = r * cos{theta},\n\
    y = r * sin{theta},\n\
    r = sqrt{x * x + y * y},\n\
    theta = atan2{x, y},\n\
}\n\
canonical {x, y};\n";

#[test]
fn a_type_with_several_representations_has_a_selector_for_each() {
    // Each representation's selector takes its components, and `.` reads any component.
    let src = format!(
        "{PROGRAM}{POINT}\
         procedure p{{}} [\n\
             const a = Point{{x: 3e0, y: 4e0}};\n\
             const b = Point{{r: 5e0, theta: 0e0}};\n\
             var far := a.r;\n\
             var same := a = b;\n\
         ];"
    );
    assert_eq!(problems(&src), []);
    let checked = check(&src);
    for (local, ty) in [
        ("const a =", "Point"),
        ("const b =", "Point"),
        ("var far :=", "Approximate"),
        ("var same :=", "Boolean"),
    ] {
        let name = local.find(' ').unwrap() + 1;
        assert_eq!(
            checked.local_type(position(&src, local, name)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
}

#[test]
fn a_definition_is_worked_out_backwards_where_its_operators_allow() {
    // Range defines only the components that aren't canonical: `low` and `high` are worked out
    // backwards, from `stop = high + 1` by `+`'s key {right, add}, from `first = low`, which
    // is a copy, and from `count = high - low + 1` by `+`'s key and then `-`'s {right, subtract}.
    let src = format!(
        "{PROGRAM}\
         type Range {{\n\
             {{low: Integer, high: Integer}} constraint low <= high,\n\
             {{start: Integer, stop: Integer}} constraint start < stop,\n\
             {{first: Integer, count: Integer}} constraint count > 0,\n\
         }};\n\
         implementation for type Range {{\n\
             start = low,\n\
             stop = high + 1,\n\
             first = low,\n\
             count = high - low + 1,\n\
         }}\n\
         canonical {{low, high}};\n\
         procedure p{{}} [ var same := Range{{start: 3, stop: 6}} = Range{{first: 3, count: 3}}; ];"
    );
    assert_eq!(problems(&src), []);
}

#[test]
fn an_implementation_says_how_the_representations_correspond() {
    // Each representation must work out the canonical components, and those every other one,
    // by the definitions, forwards or backwards: Integer `*` doesn't run backwards, and neither
    // does a definition that names the component wanted twice.
    let src = format!(
        "{PROGRAM}\
         type Scaled {{ {{unit: Integer}}, {{double: Integer}} }};\n\
         implementation for type Scaled {{ double = unit * 2 }} canonical {{unit}};\n\
         type Twice {{ {{unit: Integer}}, {{double: Integer}} }};\n\
         implementation for type Twice {{ double = unit + unit }} canonical {{unit}};\n\
         type Pair {{ {{a: Integer, b: Integer}}, {{c: Integer, a: Text}} }};\n\
         type Two {{ {{n: Integer}}, {{m: Integer}} }};\n\
         type Half {{ {{x: Integer}}, {{r: Integer}} }};\n\
         implementation for type Half {{ x = r * 2 }} canonical {{x}};\n\
         implementation for type Integer {{}} canonical {{n}};\n\
         implementation for type Two {{ n = m, m = n, m = 1, z = 2, n = \"one\" }} canonical {{n, m}};"
    );
    assert_eq!(
        problems(&src),
        [
            problem("`unit` can't be worked out from {double}", "Scaled"),
            problem("`unit` can't be worked out from {double}", "Twice"),
            problem(
                "`Pair` has components named `a` of more than one type",
                "Pair"
            ),
            problem(
                "`Pair` has several possible representations, so it needs an implementation, \
                 which says how they correspond",
                "Pair"
            ),
            problem("`r` can't be worked out from {x}", "Half"),
            problem(
                "`Integer` has no definition, so it has no implementation",
                "Integer"
            ),
            problem(
                "the canonical components must be those of one of `Two`'s possible \
                 representations",
                "Two"
            ),
            problem("`n` is defined more than once", "n"),
            problem("`m` is defined more than once", "m"),
            problem("`m` is defined more than once", "m"),
            problem("`Two` has no component `z`", "z"),
            problem("`n` is defined more than once", "n"),
            problem("`n` takes `Integer`, but this value is `Text`", "\"one\""),
        ]
    );

    // A program can't implement the prelude's types.
    assert_eq!(
        problems_with_builtins(&format!(
            "{PROGRAM}implementation for type Text {{}} canonical {{t}};"
        )),
        [problem(
            "`Text` has no definition, so it has no implementation",
            "Text"
        )]
    );
}

#[test]
fn shorthands_are_checked_as_the_assignments_they_stand_for() {
    let src = format!(
        "{PROGRAM}var names: Relation {{name: Text}};\n\
         const fixed = Relation{{ {{name: \"Ann\"}} }};\n\
         procedure p{{out r: Relation {{name: Text}}}} [ insert r Relation{{ {{name: \"Bo\"}} }}; ];\n\
         procedure q{{}} [\n\
             insert names Relation{{ {{name: \"Ann\"}} }};\n\
             transaction [\n\
                 insert names Relation{{ {{nom: \"Ann\"}} }};\n\
                 insert fixed Relation{{ {{name: \"Bo\"}} }};\n\
                 delete names matching Relation{{ {{age: 3}} }};\n\
                 update names where name = \"Ann\" replace {{age := 3}};\n\
                 delete names where name = \"Ann\";\n\
             ];\n\
         ];"
    );
    assert_eq!(
        problems(&src),
        [
            problem("`r` has no value yet here", "r"),
            problem(
                "`names` is in the program's database, so only a transaction can read or change \
                 it",
                "names"
            ),
            problem(
                "`union` takes relations with the same attributes, but `name` isn't in every one",
                "insert"
            ),
            problem(
                "`union` takes relations with the same attributes, but `nom` isn't in every one",
                "insert"
            ),
            problem(
                "`fixed` can't be changed here, so it can't be assigned",
                "fixed"
            ),
            problem(
                "`matching` needs its operands to share an attribute",
                "matching"
            ),
            problem("there is no `age` to replace", "age"),
        ]
    );
}

#[test]
fn keys_are_irreducible_sets_of_a_relations_attributes() {
    // A key of a relation names some of its attributes, `key {}` none, whatever type the
    // relation is declared with or has from its value; Boolean is the type of the relations
    // with no attributes.
    let src = "type alias Vertices = Relation {number: Integer, x: Integer};\n\
               type Polygon {\n    {vertices: Vertices key {number} key {x}},\n};\n\
               var names: Relation {name: Text, age: Integer} key {name};\n\
               const pairs: Relation {a: Integer, b: Integer} key {a} key {b} = \
               Relation{ {a: 1, b: 2} };\n\
               program {} [\n    var flag: Boolean key {} := true;\n    \
               var r key {a} := Relation{ {a: 1, b: 2} };\n];";
    assert_eq!(problems(src), []);

    let src = "type Polygon {\n    {vertices: Relation {number: Integer} key {y}},\n};\n\
               var names: Relation {name: Text, age: Integer} key {name} key {age, name};\n\
               const pairs: Relation {a: Integer, b: Integer} key {a, b} key {b, a} = \
               Relation{ {a: 1, b: 2} };\n\
               program {} [\n    var n: Integer key {} := 3;\n    \
               var t key {} key {a} := Relation{ {a: 1} };\n];";
    assert_eq!(
        problems(src),
        [
            problem("`vertices` has no attribute `y`", "y"),
            problem(
                "this key contains `key {name}`, which is a key already",
                "key {age, name}"
            ),
            problem("this key is the same as `key {a, b}`", "key {b, a}"),
            problem("only a relation has keys, but `n` is `Integer`", "key {}"),
            problem(
                "this key contains `key {}`, which is a key already",
                "key {a}"
            ),
        ]
    );
}

#[test]
fn parameters_keys_are_checked_as_variables_are() {
    let src = format!(
        "{PROGRAM}type alias Pairs = Relation {{a: Integer, b: Integer}};\n\
         function f{{pairs: Pairs key {{a}}, n: Integer key {{}}}} -> Integer [ n ];\n\
         procedure p{{out pairs: Pairs key {{c}}, var more: Pairs key {{a}} key {{a, b}}}} [\n\
             pairs := more;\n\
         ];"
    );
    assert_eq!(
        problems(&src),
        [
            problem("only a relation has keys, but `n` is `Integer`", "key {}"),
            problem("`pairs` has no attribute `c`", "c"),
            problem(
                "this key contains `key {a}`, which is a key already",
                "key {a, b}"
            ),
        ]
    );
}

#[test]
fn operations_on_tuples_are_checked_as_on_the_relations_of_them() {
    let src = format!(
        "{PROGRAM}var names: Relation {{name: Text}};\n\
         procedure p{{}} [\n\
             const ann = {{name: \"Ann\", legs: 4}};\n\
             const a = ann project {{age}};\n\
             const b = ann where legs = 4;\n\
             const c = ann join Relation{{ {{name: \"Ann\"}} }};\n\
             const d = ann join {{legs: \"four\"}};\n\
             var t := {{a: 1}};\n\
             update t where a = 1 replace {{a := 2}};\n\
             insert t {{a: 2}};\n\
             delete t;\n\
             transaction [ insert names 3; ];\n\
         ];"
    );
    assert_eq!(
        problems(&src),
        [
            problem("there is no `age` to project", "age"),
            problem(
                "`where` takes a relation, but this is `Tuple {legs: Integer, name: Text}`",
                "ann"
            ),
            problem(
                "`join` takes relations, but this is `Tuple {legs: Integer, name: Text}`",
                "ann"
            ),
            problem(
                "`legs` is `Integer` in one operand and `Text` in another",
                "join"
            ),
            problem(
                "`where` takes a relation, but this is `Tuple {a: Integer}`",
                "t"
            ),
            problem(
                "`insert` changes a relation, but this is `Tuple {a: Integer}`",
                "t"
            ),
            problem(
                "`delete` changes a relation, but this is `Tuple {a: Integer}`",
                "t"
            ),
            problem(
                "`insert` takes a relation or a tuple, but this is `Integer`",
                "3"
            ),
        ]
    );
}

#[test]
fn a_dummy_type_has_only_its_subtypes_values() {
    // A program's type without a definition is a dummy type: its subtypes' values fit where it
    // is wanted, and it compares them, but it has no selector of its own.
    let src = format!(
        "{PROGRAM}type PlaneFigure;\n\
         type Ellipse is PlaneFigure {{ {{a: Integer, b: Integer}} constraint a >= b }};\n\
         function sides{{figure: PlaneFigure}} -> Integer [ 0 ];\n\
         procedure p{{}} [\n\
             var figure: PlaneFigure := Ellipse{{a: 2, b: 1}};\n\
             var other: PlaneFigure := Ellipse{{a: 3, b: 1}};\n\
             var same := figure = other;\n\
             var none := sides{{figure: Ellipse{{a: 1, b: 1}}}};\n\
             const figures = Relation {{figure: PlaneFigure}} {{ {{figure: Ellipse{{a: 1, b: 1}}}} }};\n\
         ];"
    );
    assert_eq!(problems(&src), []);

    // One with no subtypes has no values, and one with several supertypes has the values they
    // have in common, which needs them to have possible representations.
    let src = format!(
        "{PROGRAM}type Lonely;\n\
         type Common is {{Lonely, Other}};\n\
         type Nobody;\n\
         type Other {{ {{n: Integer}} }};\n\
         procedure p{{}} [ const v = Nobody{{}}; ];"
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`Common` has the values its supertypes have in common, but `Lonely` has no \
                 possible representation, which a type with several supertypes needs of each of \
                 them",
                "Common"
            ),
            problem(
                "`Nobody` has no definition and no subtypes, so it has no values",
                "Nobody"
            ),
            problem("there is no function named `Nobody`", "Nobody"),
        ]
    );
}

#[test]
fn a_subtype_constrains_its_supertypes_values() {
    // A subtype of a type with possible representations has them too, with their selectors, and
    // its constraint of its own says which of their values are its. Its own representation's
    // components that are named as its supertype's are the same components. An implementation
    // says how its representations correspond, and can hold its values as its supertype's.
    let src = format!(
        "{PROGRAM}type PlaneFigure;\n\
         type Ellipse is PlaneFigure {{ {{a: Integer, b: Integer, center: Integer}} constraint a >= b }};\n\
         type Circle is Ellipse {{ {{radius: Integer, center: Integer}}, constraint a = b }};\n\
         implementation for type Circle {{ a = radius, b = radius }} canonical {{radius, center}};\n\
         type Disc is Ellipse {{ {{r: Integer, center: Integer}}, constraint a = b }};\n\
         implementation for type Disc {{ a = r, b = r }};\n\
         type Unit is Circle {{ constraint radius = 1 }};\n\
         procedure p{{}} [\n\
             const c = Circle{{radius: 2, center: 0}};\n\
             const d = Circle{{a: 2, b: 2, center: 0}};\n\
             const e: Ellipse = c;\n\
             var same := c = d;\n\
             var sum := c.radius + c.a + c.center + Disc{{r: 1, center: 0}}.b;\n\
             const u = Unit{{radius: 1, center: 0}};\n\
             var w: Circle := Unit{{a: 1, b: 1, center: 0}};\n\
             var ua := u.a + u.radius;\n\
         ];"
    );
    assert_eq!(problems(&src), []);

    // What a subtype can't be, or isn't supported yet.
    let src = format!(
        "{PROGRAM}type Base {{ {{n: Integer}} }};\n\
         type Other {{ {{k: Integer}} }};\n\
         type Bare is Base {{ {{m: Integer}} }};\n\
         type Even is Integer {{ constraint true }};\n\
         type Loose {{ {{n: Integer}}, constraint true }};\n\
         type Both is {{Base, Other}} {{ constraint true }};\n\
         type Odd is Base {{ {{n: Text}}, constraint true }};\n\
         implementation for type Odd {{}} canonical {{n}};\n\
         type Polar {{ {{x: Integer}}, {{r: Integer}} }};\n\
         implementation for type Polar {{ r = x, x = r }} canonical {{x}};\n\
         type Mixed is Polar {{ constraint x = r }};\n\
         type Twin {{ {{p: Integer}}, {{q: Integer}} }};\n\
         implementation for type Twin {{ p = q, q = p }};"
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`Bare` has several possible representations, so it needs an implementation, \
                 which says how they correspond",
                "Bare"
            ),
            problem(
                "`Bare` is a subtype of `Base`, so its definition needs a constraint of its own, \
                 which says which of `Base`'s values are its",
                "Bare"
            ),
            problem(
                "`Even` is a subtype of `Integer`, which has no possible representation, and \
                 subtypes of such types aren't supported yet",
                "Even"
            ),
            problem(
                "`Loose` has no supertype with possible representations, so each of its \
                 constraints belongs to one of its own",
                "true"
            ),
            problem(
                "`Both`'s supertypes have no values in common, so it would have none",
                "Both"
            ),
            problem(
                "`Both` has every value its supertypes have in common, so it has no constraint \
                 of its own",
                "true"
            ),
            problem(
                "`Odd` has components named `n` of more than one type",
                "Odd"
            ),
            problem(
                "a type's constraint of its own is limited to the components of one of its \
                 supertypes' possible representations",
                "x = r"
            ),
            problem(
                "`Twin` has no supertype to take canonical components from, so its \
                 implementation names them",
                "Twin"
            ),
        ]
    );
}

#[test]
fn a_type_with_several_supertypes_has_the_values_they_share() {
    // Its values are those of each of its supertypes, whose possible representations and
    // selectors are its.
    let src = format!(
        "{PROGRAM}type Box {{ {{w: Integer, h: Integer}} }};\n\
         type Square is Box {{ constraint w = h }};\n\
         type Even is Box {{ constraint w mod 2 = 0 }};\n\
         type EvenSquare is {{Square, Even}};\n\
         procedure p{{}} [\n\
             const s = EvenSquare{{w: 2, h: 2}};\n\
             const b: Box = s;\n\
             var w := s.w + s.h;\n\
         ];"
    );
    assert_eq!(problems(&src), []);

    // What it can't be, or isn't supported yet.
    let src = format!(
        "{PROGRAM}type Box {{ {{w: Integer, h: Integer}} }};\n\
         type Square is Box {{ constraint w = h }};\n\
         type Even is Box {{ constraint w mod 2 = 0 }};\n\
         type Big is Box {{ {{size: Integer}}, constraint w > 9 }};\n\
         implementation for type Big {{ w = size, h = size }} canonical {{size}};\n\
         type Other {{ {{n: Integer}} }};\n\
         type Whole is Box;\n\
         type Narrowed is {{Square, Even}} {{ constraint w > 2 }};\n\
         type Redundant is {{Square, Box}};\n\
         type Disjoint is {{Square, Other}};\n\
         type Differently is {{Square, Big}};\n\
         type Builtin is {{Square, Integer}};"
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "`Whole` would have every value of `Box`, its only supertype, so it needs a \
                 definition with a constraint of its own",
                "Whole"
            ),
            problem(
                "`Narrowed` has every value its supertypes have in common, so it has no \
                 constraint of its own",
                "w > 2"
            ),
            problem(
                "`Redundant` would have every value of `Square`, which is a subtype of `Box`, so \
                 it can't be a subtype of both",
                "Redundant"
            ),
            problem(
                "`Disjoint`'s supertypes have no values in common, so it would have none",
                "Disjoint"
            ),
            problem(
                "`Differently`'s supertypes hold their values by different canonical components, \
                 which a type with several supertypes can't have yet",
                "Differently"
            ),
            problem(
                "`Builtin` has the values its supertypes have in common, but `Integer` has no \
                 possible representation, which a type with several supertypes needs of each of \
                 them",
                "Builtin"
            ),
        ]
    );
}

#[test]
fn types_with_definitions_are_checked() {
    // A constraint is a Boolean over its representation's components; a type isn't recursive;
    // `=` is the language's own; `.` names a component the type has; a selector takes its
    // components' types; and values of different types aren't compared.
    let src = format!(
        "{PROGRAM}{LENGTH}\
         type Odd {{ {{n: Integer}} constraint n mod 2 }};\n\
         type Big {{ {{n: Integer}} constraint size > 0 }};\n\
         type Node {{ {{next: Relation {{n: Node}}}} }};\n\
         function equal{{left: Length, right: Length}} -> Boolean [ true ];\n\
         procedure p{{}} [\n\
             const a = Length{{3e0}};\n\
             const c = a.size;\n\
             const d = Length{{3}};\n\
             var e := a = 3e0;\n\
         ];"
    );
    assert_eq!(
        problems(&src),
        [
            problem(
                "a constraint is a condition, so it must be a Boolean, but this is `Integer`",
                "n mod 2"
            ),
            problem("there is no `size` here", "size"),
            problem(
                "`Node` can't have a component of its own type, directly or through other \
                 types' components, since types aren't recursive",
                "Node"
            ),
            problem(
                "`=` and `<>` compare the values of every type, so a program can't declare \
                 `equal`",
                "equal"
            ),
            problem("there is no `size` in `Length`", "size"),
            problem(
                "`value` takes `Approximate`, but this argument is `Integer`",
                "3"
            ),
            problem("`=` doesn't take `Length` and `Approximate`", "a = 3e0"),
        ]
    );
}

#[test]
fn in_asks_whether_a_relation_has_a_tuple_or_a_value() {
    // A tuple with the relation's attributes, or a value of the type of its only attribute, or
    // of a subtype of it.
    let src = format!(
        "{}\nprocedure p{{const output: WriteStream}} [ var stream := output in Relation {{s: Stream}} {{}}; ];",
        in_program(
            r#"const pets = Relation{ {name: "Rex", legs: 4} };
               var has := {legs: 4, name: "Rex"} in pets;
               var empty := {} in true;
               var legs := 4 in pets project {legs};
               var at := {a: 1} in Relation{ {t: {a: 1}} };
               const a = 3 in pets;
               const b = {name: "Rex"} in 3;
               const c = {name: "Rex"} in pets;
               const d = "x" in pets project {legs};"#
        )
    );
    let checked = check(&src);
    for local in ["has :=", "empty :=", "legs :=", "at :=", "stream :="] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some("Boolean"),
            "{local}"
        );
    }
    let either = "`in` takes a tuple with the relation's attributes, or a value of the type of its \
                  only attribute, but these are";
    assert_eq!(
        found(checked, &src),
        [
            problem(
                &format!("{either} `Integer` and `Relation {{legs: Integer, name: Text}}`"),
                "3 in pets"
            ),
            problem(
                "`in` takes a relation on its right, but this is `Integer`",
                "3"
            ),
            problem(
                &format!(
                    "{either} `Tuple {{name: Text}}` and `Relation {{legs: Integer, name: Text}}`"
                ),
                r#"{name: "Rex"} in pets"#
            ),
            problem(
                &format!("{either} `Text` and `Relation {{legs: Integer}}`"),
                r#""x" in pets project {legs}"#
            ),
        ]
    );
}

#[test]
fn a_tuple_type_is_finite_when_its_attributes_types_are() {
    // A function of a finite tuple type is a relation the program can use whole, and one of an
    // infinite tuple type needs its parameter given.
    let src = format!(
        "{}
         function on{{t: Tuple {{b: Boolean}}}} -> Boolean [ t = {{b: true}} ];
         function unit{{t: Tuple {{}}}} -> Boolean [ t = {{}} ];
         function big{{t: Tuple {{n: Integer}}}} -> Boolean [ t = {{n: 1}} ];",
        in_program("var a := count{on}; var b := count{unit}; var c := count{big};")
    );
    assert_eq!(
        problems(&src),
        [problem(
            "nothing gives `big` its `t`, so it may have infinitely many tuples",
            "big"
        )]
    );
}

#[test]
fn a_procedure_named_with_some_arguments_is_a_procedure_value() {
    // Its type is that of the parameters left, and a variable holding one is called with them.
    let src = format!(
        "{}\nprocedure say{{stream: WriteStream, greeting: Text, name: Text}} [ ];
         procedure keep{{var v: Integer}} [ ];
         function f{{p: Procedure {{}}}} -> Integer [ call p{{}}; 1 ];",
        r#"program {output} [
               const greet = say{stream: output, greeting: "Hi"};
               const all = say{stream: output, greeting: "Hi", name: "Ann"};
               call greet{name: "Bo"};
               call all{};
               call greet{nam: "Bo"};
               call greet{name: 1};
               call greet{"Bo", "Cy"};
               const bad = keep{};
               var same := greet = say{greeting: "Hi", stream: output};
               var unlike := greet = all;
           ];"#
    );
    let checked = check(&src);
    for (local, ty) in [
        ("greet =", "Procedure {name: Text}"),
        ("all =", "Procedure {}"),
        ("same :=", "Boolean"),
    ] {
        assert_eq!(
            checked.local_type(position(&src, local, 0)).as_deref(),
            Some(ty),
            "{local}"
        );
    }
    assert_eq!(
        found(checked, &src),
        [
            problem("`greet` needs an argument for `name`", "greet"),
            problem("`greet` has no parameter named `nam`", r#"nam: "Bo""#),
            problem(
                "`name` takes `Text`, but this argument is `Integer`",
                "name: 1"
            ),
            problem("`greet` needs an argument for `name`", "greet"),
            problem(
                "say which parameter this argument is for, as in `name: value`",
                r#""Bo""#
            ),
            problem(
                "say which parameter this argument is for, as in `name: value`",
                r#""Cy""#
            ),
            problem(
                "`keep` has a `var` or `out` parameter, so it can't be a procedure value",
                "keep"
            ),
            problem(
                "`=` compares procedure values of the same type, but these are \
                 `Procedure {name: Text}` and `Procedure {}`",
                "greet = all"
            ),
            problem(
                "a function changes nothing, so it can't call a procedure",
                "p"
            ),
        ]
    );

    // A procedure value isn't a relation.
    let src = format!(
        "{}\nprocedure say{{name: Text}} [ ];",
        in_program("const g = say{}; var n := count{g};")
    );
    assert_eq!(
        problems(&src),
        [problem(
            "`relation` takes `Relation {...}`, but this argument is `Procedure {name: Text}`",
            "g"
        )]
    );
}
