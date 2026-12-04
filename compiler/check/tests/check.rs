//! Each rule of the checker, on small programs. Every expected problem is given as its message
//! and the text it points at.

use detour_check::{Declaration, PRELUDE, Source, check};

const HELLO: &str = include_str!("../../../examples/hello.detour");

/// A program needs a `main`; tests about other rules add this one.
const MAIN: &str = "procedure main{} [ ];\n";

fn problems(src: &str) -> Vec<(String, &str)> {
    check(src)
        .diagnostics
        .into_iter()
        .map(|d| (d.message, &src[d.span]))
        .collect()
}

fn problem(message: &str, at: &'static str) -> (String, &'static str) {
    (message.to_owned(), at)
}

/// `body` inside `main`.
fn in_main(body: &str) -> String {
    format!("procedure main{{}} [ {body} ];")
}

#[test]
fn hello_world_is_correct() {
    assert_eq!(problems(HELLO), []);
}

#[test]
fn the_prelude_parses_cleanly() {
    assert!(detour_syntax::parser::parse(PRELUDE).diagnostics.is_empty());
}

#[test]
fn types_must_exist_and_be_declared_once() {
    let src = format!("{MAIN}procedure p{{x: Foo}};");
    assert_eq!(
        problems(&src),
        [problem("there is no type named `Foo`", "Foo")]
    );

    let src = format!("{MAIN}type Text;");
    assert_eq!(
        problems(&src),
        [problem("there is more than one type named `Text`", "Text")]
    );
}

#[test]
fn a_heading_names_each_parameter_once() {
    let src = format!("{MAIN}procedure p{{a: Text, a: Integer}};");
    assert_eq!(
        problems(&src),
        [
            problem("this heading already has a parameter named `a`", "a"),
            problem("this heading already has a parameter named `a`", "a"),
        ]
    );
}

#[test]
fn the_entry_point() {
    assert_eq!(
        problems("procedure p{} [ ];"),
        [problem("a program needs a procedure called `main`", "")]
    );
    assert_eq!(
        problems("function main{} -> Integer;"),
        [problem("`main` must be a procedure", "main")]
    );
    assert_eq!(
        problems("procedure main{a: Text} [ ];"),
        [problem("`main` doesn't take parameters", "main")]
    );
}

#[test]
fn calls_must_name_a_procedure() {
    assert_eq!(
        problems(&in_main(r#"call writelm{"x"};"#)),
        [problem("there is no procedure named `writelm`", "writelm")]
    );

    let src = format!(
        "function f{{x: Integer}} -> Integer;\n{}",
        in_main("call f{1};")
    );
    assert_eq!(
        problems(&src),
        [problem(
            "`f` is a function; `call` only works with procedures",
            "f"
        )]
    );
}

#[test]
fn variables_must_be_in_scope() {
    assert_eq!(
        problems(&in_main("call writeln{x};")),
        [problem("there is no `x` here", "x")]
    );
}

#[test]
fn arguments_go_by_name_by_shorthand_or_to_the_only_parameter() {
    for src in [
        in_main(r#"call writeln{line: "x"};"#),
        in_main(r#"call writeln{"x"};"#),
        format!("{MAIN}procedure say{{line: Text}} [ call writeln{{line}}; ];"),
        format!("{MAIN}procedure say{{words: Text}} [ call writeln{{words}}; ];"),
    ] {
        assert_eq!(problems(&src), [], "{src}");
    }
}

#[test]
fn arguments_that_dont_fit() {
    assert_eq!(
        problems(&in_main("call writeln{1};")),
        [problem(
            "`line` takes `Text`, but this argument is `Integer`",
            "1"
        )]
    );
    assert_eq!(
        problems(&in_main(r#"call writeln{text: "x"};"#)),
        [
            problem("`writeln` needs an argument for `line`", "writeln"),
            problem("`writeln` has no parameter named `text`", r#"text: "x""#),
        ]
    );
    assert_eq!(
        problems(&in_main(r#"call writeln{"a", "b"};"#)),
        [
            problem("`writeln` needs an argument for `line`", "writeln"),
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
        problems(&in_main(r#"call writeln{line: "a", line: "b"};"#)),
        [
            problem("`line` is given more than once", r#"line: "a""#),
            problem("`line` is given more than once", r#"line: "b""#),
        ]
    );
}

#[test]
fn modes_must_agree() {
    let src = format!(
        "procedure set{{out x: Text}};\n{}",
        in_main(r#"call set{x: "a"};"#)
    );
    assert_eq!(
        problems(&src),
        [problem("`x` must be passed as `out`", r#"x: "a""#)]
    );

    assert_eq!(
        problems(&in_main(r#"call writeln{out "a"};"#)),
        [
            problem(
                "`writeln` doesn't change `line`, so pass it without `out`",
                r#"out "a""#
            ),
            problem("only a variable can be passed as `out`", r#"out "a""#),
        ]
    );
}

#[test]
fn only_changeable_variables_are_passed_to_be_changed_and_only_once() {
    let src = format!(
        "{MAIN}procedure set{{out x: Text}};\nprocedure p{{y: Text}} [ call set{{out x: y}}; ];"
    );
    assert_eq!(
        problems(&src),
        [problem(
            "`y` can't be changed here, so it can't be passed as `out`",
            "out x: y"
        )]
    );

    let src = format!(
        "{MAIN}procedure two{{out a: Text, out b: Text}};\n\
         procedure p{{out y: Text}} [ call two{{out a: y, out b: y}}; ];"
    );
    assert_eq!(
        problems(&src),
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
    let show = "procedure show{n: Integer};\nprocedure show{t: Text};\n";
    let src = format!("{show}{}", in_main(r#"call show{1}; call show{"a"};"#));
    assert_eq!(problems(&src), []);

    let src = format!("{show}{}", in_main("call show{x: 1};"));
    assert_eq!(
        problems(&src),
        [problem(
            "none of the `show` procedures take these arguments",
            "show"
        )]
    );

    let alike = "procedure show{n: Integer};\nprocedure show{m: Integer};\n";
    let src = format!("{alike}{}", in_main("call show{1};"));
    assert_eq!(
        problems(&src),
        [problem("this call could mean more than one `show`", "show")]
    );
}

#[test]
fn syntax_errors_come_back_with_the_checkers_problems() {
    let src = in_main(r#"call writelm{"x"}; call"#);
    assert_eq!(
        problems(&src),
        [
            problem("there is no procedure named `writelm`", "writelm"),
            problem("expected a procedure name, found `]`", "]"),
        ]
    );
}

/// Where `needle` first appears in `haystack`, skipping `skip` bytes of it: the position of a
/// name in a declaration or call.
fn position(haystack: &str, needle: &str, skip: usize) -> usize {
    haystack.find(needle).unwrap() + skip
}

#[test]
fn calls_resolve_to_the_operator_they_call() {
    let checked = check(HELLO);
    let call = position(HELLO, "call writeln", "call ".len());
    assert_eq!(
        checked.resolution(call),
        Some(Declaration {
            source: Source::Prelude,
            position: position(PRELUDE, "procedure writeln", "procedure ".len()),
        })
    );
}

#[test]
fn overloaded_calls_resolve_by_heading() {
    let src = format!(
        "procedure show{{n: Integer}};\nprocedure show{{t: Text}};\n{}",
        in_main(r#"call show{1}; call show{"a"};"#)
    );
    let checked = check(&src);
    let integer = position(&src, "show{n", 0);
    let text = position(&src, "show{t", 0);

    assert_eq!(
        checked.resolution(position(&src, "show{1}", 0)),
        Some(Declaration {
            source: Source::Program,
            position: integer
        })
    );
    assert_eq!(
        checked.resolution(position(&src, "show{\"a\"}", 0)),
        Some(Declaration {
            source: Source::Program,
            position: text
        })
    );
}

#[test]
fn calls_that_dont_resolve_have_no_resolution() {
    let unknown = in_main(r#"call writelm{"x"};"#);
    assert_eq!(
        check(&unknown).resolution(position(&unknown, "writelm", 0)),
        None
    );

    let alike = format!(
        "procedure show{{n: Integer}};\nprocedure show{{m: Integer}};\n{}",
        in_main("call show{1};")
    );
    assert_eq!(
        check(&alike).resolution(position(&alike, "show{1}", 0)),
        None
    );
}

#[test]
fn names_that_look_alike_are_alike() {
    // The parameter is written with `é` as one character, the argument with `e` and a combining
    // accent; both are the same name.
    let src = format!("{MAIN}procedure say{{caf\u{e9}: Text}} [ call writeln{{cafe\u{301}}}; ];");
    assert_eq!(problems(&src), []);
}

#[test]
fn integer_literals_must_fit_in_64_bits() {
    let show = "procedure show{n: Integer};\n";
    let src = format!("{show}{}", in_main("call show{9223372036854775807};"));
    assert_eq!(problems(&src), []);

    let src = format!("{show}{}", in_main("call show{9223372036854775808};"));
    assert_eq!(
        problems(&src),
        [problem(
            "`9223372036854775808` is too large for an Integer, whose largest value is \
             9223372036854775807",
            "9223372036854775808"
        )]
    );
}

#[test]
fn function_parameters_are_const() {
    let src = format!("{MAIN}function f{{out x: Text, var y: Text, z: Text}} -> Integer;");
    assert_eq!(
        problems(&src),
        [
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

/// A built-in procedure that gives its `out` parameter a value, for the tests that follow.
const FILL: &str = "procedure fill{out x: Text};\n";

#[test]
fn out_parameters_must_be_given_a_value() {
    let src = format!("{MAIN}procedure set{{out y: Text}} [ ];");
    assert_eq!(
        problems(&src),
        [problem(
            "`y` must be given a value before `set` returns",
            "y"
        )]
    );

    // Passing it on as an `out` argument gives it a value.
    let src = format!("{MAIN}{FILL}procedure set{{out y: Text}} [ call fill{{out x: y}}; ];");
    assert_eq!(problems(&src), []);
}

#[test]
fn out_parameters_have_no_value_until_given_one() {
    let read_first = format!(
        "{MAIN}{FILL}procedure set{{out y: Text}} [ call writeln{{y}}; call fill{{out x: y}}; ];"
    );
    assert_eq!(
        problems(&read_first),
        [problem("`y` has no value yet here", "y")]
    );

    let read_after = format!(
        "{MAIN}{FILL}procedure set{{out y: Text}} [ call fill{{out x: y}}; call writeln{{y}}; ];"
    );
    assert_eq!(problems(&read_after), []);

    // The value arrives when the call returns, so the call's other arguments can't read it.
    let same_call = format!(
        "{MAIN}procedure both{{out a: Text, b: Text}};\n\
         procedure set{{out y: Text}} [ call both{{out a: y, b: y}}; ];"
    );
    assert_eq!(
        problems(&same_call),
        [problem("`y` has no value yet here", "b: y")]
    );
}
