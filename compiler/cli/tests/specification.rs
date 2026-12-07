//! The specification, compared with the implementation.
//!
//! `specification/examples.xsl` turns the specification into a manifest of what in it can be
//! compared mechanically, and these tests check the implementation against each part of it:
//!
//! - Every example, made into a whole program as its kind says (see `specification/schema.rng`),
//!   has no problems, or at least one if the example says it isn't valid Detour. One that gives
//!   an exit status or output is run, with any input it gives as its standard input, and must
//!   end with that status and write that output. An
//!   expression followed by a comment that starts with a literal must equal that literal.
//! - The prelude's example is the implementation's prelude, token for token.
//! - The symbols are exactly the ones the lexer reads.
//! - The keywords are exactly the words the grammar uses as terminals, and the words the parser
//!   treats as keywords in the examples, so that every keyword is shown in some example.
//!
//! The manifest comes from xsltproc, which building the specification needs too.

mod common;

use std::collections::BTreeSet;
use std::ops::Range;
use std::process::Command;

use common::{detour_with_input, program, stderr, stdout};
use detour_check::{PRELUDE, check, check_prelude};
use detour_syntax::highlight::Highlight;
use detour_syntax::lexer::{Token, TokenKind, lex};
use detour_syntax::parser::parse;

const SPECIFICATION: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specification");

/// What the specification says that can be compared with the implementation.
#[derive(Default)]
struct Manifest {
    examples: Vec<Example>,
    symbols: Vec<String>,
    keywords: Vec<String>,
    terminals: Vec<String>,
}

#[derive(Default)]
struct Example {
    /// Where the example is: its section's or chapter's id, and its number.
    place: String,
    kind: String,
    valid: bool,
    exit: Option<i32>,
    given: String,
    input: String,
    output: Option<String>,
    text: String,
}

/// An example made into a whole program.
struct Program {
    source: String,
    /// Where the example's own text is in `source`, apart from what was added around it.
    own: Vec<Range<usize>>,
    /// The checks that running the program makes, which write a line for each that fails.
    checks: usize,
}

/// The manifest that `examples.xsl` makes of the specification.
fn manifest() -> Manifest {
    let output = Command::new("xsltproc")
        .args(["--xinclude", "examples.xsl", "detour.xml"])
        .current_dir(SPECIFICATION)
        .output()
        .expect("xsltproc, which building the specification needs, should run");
    assert!(output.status.success(), "{}", stderr(&output));

    read_manifest(&stdout(&output))
}

/// Reads the manifest's records (see `examples.xsl`).
fn read_manifest(text: &str) -> Manifest {
    let mut manifest = Manifest::default();
    let mut record = "";
    for line in text.lines() {
        if let Some(header) = line.strip_prefix("@@ ") {
            record = header.split(' ').next().unwrap_or_default();
            if let Some(place) = header.strip_prefix("example ") {
                manifest.examples.push(Example {
                    place: place.to_owned(),
                    valid: true,
                    ..Example::default()
                });
            }
            continue;
        }

        match record {
            "example" => {
                let example = manifest.examples.last_mut().unwrap();
                let (name, value) = line.split_once(' ').unwrap_or((line, ""));
                match name {
                    "kind" => example.kind = value.to_owned(),
                    "valid" => example.valid = value == "yes",
                    "exit" => example.exit = Some(value.parse().unwrap()),
                    "given" => example.given = value.to_owned(),
                    "input" => example.input = unescape(value),
                    "output" => example.output = Some(unescape(value)),
                    _ => panic!("an unknown line in the manifest: {line}"),
                }
            }
            "text" => {
                let example = manifest.examples.last_mut().unwrap();
                example.text.push_str(line);
                example.text.push('\n');
            }
            "symbols" => manifest.symbols.push(line.to_owned()),
            "keywords" => manifest.keywords.push(line.to_owned()),
            "terminals" => manifest.terminals.push(line.to_owned()),
            _ => {}
        }
    }

    assert!(
        !manifest.examples.is_empty(),
        "the manifest has no examples"
    );
    manifest
}

/// `text` with `examples.xsl`'s escapes undone: `\n` is a line break, and `\\` a backslash.
fn unescape(text: &str) -> String {
    let mut unescaped = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match (c, c == '\\') {
            (_, true) => match chars.next() {
                Some('n') => unescaped.push('\n'),
                Some(other) => unescaped.push(other),
                None => unescaped.push('\\'),
            },
            (c, false) => unescaped.push(c),
        }
    }

    unescaped
}

/// An example made into a whole program, as its kind says.
fn whole(example: &Example) -> Program {
    let mut source = String::new();
    let mut own = Vec::new();
    let mut checks = Vec::new();
    let mut push_own = |source: &mut String, text: &str| {
        let start = source.len();
        source.push_str(text);
        own.push(start..source.len());
    };

    match example.kind.as_str() {
        "program" | "prelude" => push_own(&mut source, &example.text),
        "declarations" => {
            push_own(&mut source, &example.text);
            source.push_str("\nprogram {} [];\n");
        }
        "statements" => {
            source.push_str("program {var exit_code: Integer, const output: WriteStream} [\n");
            source.push_str(&example.given);
            source.push('\n');
            push_own(&mut source, &example.text);
            source.push_str("];\n");
        }
        "expressions" => {
            source.push_str("program {var exit_code: Integer, const output: WriteStream} [\n");
            source.push_str(&example.given);
            source.push('\n');
            let lines = example.text.lines().filter(|line| !line.trim().is_empty());
            for (number, line) in lines.enumerate() {
                // The line may end in a comment, so the `;` goes on a line of its own.
                source.push_str(&format!("const example_{number} =\n"));
                push_own(&mut source, line);
                source.push_str("\n;\n");
                if let Some(literal) = expected(line) {
                    checks.push(format!(
                        "if not (example_{number} = {literal}) then [ \
                         call write_line{{stream: output, line: \"line {} isn't {}\"}}; \
                         exit_code := 1; ];\n",
                        number + 1,
                        literal.replace('"', "'")
                    ));
                }
            }
            source.push_str(&checks.concat());
            source.push_str("];\n");
        }
        kind => panic!("an example of an unknown kind: {kind}"),
    }

    Program {
        source,
        own,
        checks: checks.len(),
    }
}

/// The literal that the comment ending `line` starts with, if it does, as in `-- 7`,
/// `-- "Hello", the greeting`, or `-- 2: Ann and Bo`: a literal, or a number with a minus sign,
/// up to a comma, a colon, or the comment's end. A comment that starts with anything else is
/// prose, and isn't checked.
fn expected(line: &str) -> Option<String> {
    let comment = lex(line)
        .into_iter()
        .find(|token| token.kind == TokenKind::Comment)?;
    let text = line[comment.span].strip_prefix("--")?;
    let tokens: Vec<Token> = lex(text)
        .into_iter()
        .take_while(|token| {
            !(token.kind == TokenKind::Symbol && matches!(&text[token.span.clone()], "," | ":"))
        })
        .collect();

    let literal = |token: &Token| match token.kind {
        TokenKind::Integer | TokenKind::Approximate | TokenKind::Text => true,
        TokenKind::Word => matches!(&text[token.span.clone()], "true" | "false"),
        _ => false,
    };
    let number = |token: &Token| matches!(token.kind, TokenKind::Integer | TokenKind::Approximate);
    let found = match tokens.as_slice() {
        [only] if literal(only) => true,
        [minus, digits] => &text[minus.span.clone()] == "-" && number(digits),
        _ => false,
    };
    if !found {
        return None;
    }

    let span = tokens.first()?.span.start..tokens.last()?.span.end;
    Some(text[span].to_owned())
}

#[test]
fn every_example_does_what_it_says() {
    let manifest = manifest();
    let mut failures = Vec::new();
    for example in &manifest.examples {
        let place = &example.place;
        let whole = whole(example);
        let problems = if example.kind == "prelude" {
            check_prelude(&whole.source).diagnostics
        } else {
            check(&whole.source).diagnostics
        };

        match (example.valid, problems.is_empty()) {
            (true, false) => {
                failures.push(format!("{place}: {problems:?} in\n{}", whole.source));
                continue;
            }
            (false, true) => {
                failures.push(format!("{place}: no problems, but it isn't valid"));
                continue;
            }
            _ => {}
        }

        // Run the program if the example says what it does, or its expressions have values to
        // check. The checks write nothing, and leave the exit status 0, unless they fail.
        let (exit, output) = match (example.exit, &example.output, whole.checks) {
            (None, None, 0) => continue,
            (exit, output, 0) => (exit, output.clone()),
            _ => (Some(0), Some(String::new())),
        };
        let name = format!("specification/{}.detour", place.replace(' ', "-"));
        let ran = detour_with_input(&["run", &program(&name, &whole.source)], &example.input);
        if exit.is_some_and(|exit| ran.status.code() != Some(exit)) {
            failures.push(format!(
                "{place}: ended with {:?}, not {exit:?}: {}",
                ran.status.code(),
                stderr(&ran)
            ));
        }
        if output
            .as_ref()
            .is_some_and(|output| stdout(&ran) != *output)
        {
            failures.push(format!("{place}: wrote {:?}, not {output:?}", stdout(&ran)));
        }
    }

    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn the_prelude_is_the_one_specified() {
    let manifest = manifest();
    let specified: Vec<&Example> = manifest
        .examples
        .iter()
        .filter(|example| example.kind == "prelude")
        .collect();
    assert_eq!(
        specified.len(),
        1,
        "the specification should show the prelude once"
    );

    // Compared token by token, since only the implementation's prelude has comments.
    let tokens = |src: &str| -> Vec<(TokenKind, String)> {
        lex(src)
            .into_iter()
            .filter(|token| token.kind != TokenKind::Comment)
            .map(|token| (token.kind, src[token.span].to_owned()))
            .collect()
    };
    assert_eq!(tokens(&specified[0].text), tokens(PRELUDE));
}

#[test]
fn the_symbols_are_the_lexers() {
    let manifest = manifest();
    let specified: BTreeSet<&str> = manifest.symbols.iter().map(String::as_str).collect();

    // A symbol is one to three ASCII punctuation characters, so trying every such string finds
    // all of the lexer's: those it reads as a single symbol.
    let punctuation: Vec<char> = (' '..='~').filter(char::is_ascii_punctuation).collect();
    let mut candidates: Vec<String> = punctuation.iter().map(char::to_string).collect();
    for _ in 0..2 {
        let longer: Vec<String> = candidates
            .iter()
            .filter(|candidate| candidate.len() == candidates.last().map_or(0, String::len))
            .flat_map(|candidate| punctuation.iter().map(move |c| format!("{candidate}{c}")))
            .collect();
        candidates.extend(longer);
    }
    let read: BTreeSet<String> = candidates
        .into_iter()
        .filter(|candidate| {
            matches!(lex(candidate).as_slice(),
                [token] if token.kind == TokenKind::Symbol && token.span == (0..candidate.len()))
        })
        .collect();
    let read: BTreeSet<&str> = read.iter().map(String::as_str).collect();
    assert_eq!(specified, read);

    // Every terminal of the grammar that isn't a word is a symbol.
    let unknown: Vec<&String> = manifest
        .terminals
        .iter()
        .filter(|terminal| !is_word(terminal) && !specified.contains(terminal.as_str()))
        .collect();
    assert!(
        unknown.is_empty(),
        "terminals that aren't symbols: {unknown:?}"
    );
}

#[test]
fn the_keywords_are_the_grammars_and_the_parsers() {
    let manifest = manifest();
    let listed: BTreeSet<&str> = manifest.keywords.iter().map(String::as_str).collect();

    // The Keywords section lists exactly the words that the grammar uses.
    let used: BTreeSet<&str> = manifest
        .terminals
        .iter()
        .map(String::as_str)
        .filter(|terminal| is_word(terminal))
        .collect();
    assert_eq!(
        listed, used,
        "the keywords listed, and those the grammar uses"
    );

    // The parser treats exactly those words as keywords in the examples' own text, along with
    // the Boolean literals, which are reserved everywhere.
    let mut seen = BTreeSet::new();
    for example in &manifest.examples {
        let whole = whole(example);
        for (span, class) in parse(&whole.source).highlights {
            let own = whole
                .own
                .iter()
                .any(|range| range.start <= span.start && span.end <= range.end);
            if class == Highlight::Keyword && own {
                seen.insert(whole.source[span].to_owned());
            }
        }
    }
    let mut expected: BTreeSet<String> = listed.iter().map(|word| word.to_string()).collect();
    expected.extend(["true".to_owned(), "false".to_owned()]);
    assert_eq!(
        seen, expected,
        "the words the parser treats as keywords in the examples, and the keywords"
    );
}

/// Whether a terminal is a word, rather than a symbol: whether the lexer reads it as one name.
fn is_word(terminal: &str) -> bool {
    matches!(lex(terminal).as_slice(),
        [token] if token.kind == TokenKind::Word && token.span == (0..terminal.len()))
}
