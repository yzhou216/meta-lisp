// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Golden tests of the LLVM IR that small kernel programs compile to.  Each snapshot holds the
//! globals of the program's main module, with the linkage that their symbols get, its own
//! functions, its initializer and the function that releases its globals, without the
//! constructor and primitive wrappers or the application helpers that every module emits, so a
//! change to what code generation emits for a call, a match or a thunk shows up as a readable
//! diff.

use super::*;

/// The IR of a kernel-only program's own globals, functions and module.
fn intermediate(text: &str) -> String {
    let memory = Memory(HashMap::from([(
        PathBuf::from("/project/main.mlisp"),
        text.to_owned(),
    )]));
    let session = Session::new("/project", kernel_only(), &memory);
    let program = session
        .native(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    let lines = program.main().code.lines().collect::<Vec<_>>();
    let start = lines
        .iter()
        .position(|line| line.ends_with("$module = global i64 0"))
        .unwrap_or(0);
    lines[start..]
        .iter()
        .take_while(|line| !line.starts_with("define linkonce_odr "))
        .copied()
        .collect::<Vec<_>>()
        .join("\n")
        .trim_end()
        .to_owned()
}

#[test]
fn a_saturated_call() {
    insta::assert_snapshot!(intermediate(
        "(%define add3 (%lambda (%clause (a b c) (%integer.add a (%integer.add b c)))))
(%define main (add3 1 2 3))"
    ));
}

#[test]
fn a_partial_application() {
    insta::assert_snapshot!(intermediate(
        "(%define add3 (%lambda (%clause (a b c) (%integer.add a (%integer.add b c)))))
(%define add1 (add3 1))
(%define main (add1 2 3))"
    ));
}

#[test]
fn a_decision_tree() {
    insta::assert_snapshot!(intermediate(
        "(%data Option (a) None (Some a))
(%define depth
  (%lambda
    (%clause ((Some (Some 0))) 3)
    (%clause ((Some (Some _))) 2)
    (%clause ((Some None)) 1)
    (%clause (None) 0)))
(%define main (depth (Some (Some 5))))"
    ));
}

#[test]
fn a_thunk_and_its_force() {
    insta::assert_snapshot!(intermediate(
        "(%data Choice () Yes No)
(%signature pick (%arrow Choice (%lazy %integer) (%lazy %integer) %integer))
(%define pick (%lambda (%clause (Yes a _) a) (%clause (No _ b) b)))
(%define main (pick No (%integer.divide 1 0) 2))"
    ));
}

#[test]
fn a_call_within_a_recursive_group() {
    insta::assert_snapshot!(intermediate(
        "(%define isEven (%lambda (%clause (0) 1) (%clause (n) (isOdd (%integer.subtract n 1)))))
(%define isOdd (%lambda (%clause (0) 0) (%clause (n) (isEven (%integer.subtract n 1)))))
(%define main (isEven 10))"
    ));
}

/// The globals and functions that each module of a program defines or declares, with their
/// linkage, leaving out the bundled library and what every module emits under one name.
fn symbols(files: &[(&str, &str)], main: &str) -> String {
    let memory = Memory(
        files
            .iter()
            .map(|(path, text)| (Path::new("/project").join(path), (*text).to_owned()))
            .collect(),
    );
    let manifest = Manifest {
        name: Some("game".to_owned()),
        ..Manifest::default()
    };
    let session = Session::new("/project", manifest, &memory);
    let program = session
        .native(Path::new(main))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    program
        .modules
        .iter()
        .filter(|module| !module.cache.starts_with("bundled"))
        .map(|module| {
            let lines = module
                .code
                .lines()
                .filter(|line| {
                    (line.starts_with('@') && line.contains(" global "))
                        || (line.starts_with('@') && line.contains("$descriptor = "))
                        || (line.starts_with("define ") && !line.starts_with("define linkonce_odr"))
                })
                .map(|line| line.split(" {").next().unwrap_or(line))
                .collect::<Vec<_>>();
            format!("{}:\n{}", module.cache.display(), lines.join("\n"))
        })
        .collect::<Vec<_>>()
        .join("\n\n")
}

#[test]
fn symbols_across_modules() {
    insta::assert_snapshot!(symbols(
        &[
            (
                "score.mlisp",
                "type Score =
  | Points Integer
  | Nothing

double x = x * 2
bonus = 10
total =
  | Points n => double n + bonus
  | Nothing => 0

hide double
",
            ),
            (
                "twice.mlisp",
                "double x = x * 2

syntax expression \"twice\" body:expression = double body

hide double
",
            ),
            (
                "main.mlisp",
                "open (import \"score\")
open (import \"twice\")

main = (total (Points 4), (twice 3), Nothing)
",
            ),
        ],
        "main.mlisp"
    ));
}
