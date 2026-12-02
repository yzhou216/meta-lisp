// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Golden tests of the LLVM IR that small kernel programs compile to.  Each snapshot holds the
//! program's own functions and its module initializer, without the constructor and primitive
//! wrappers or the application helpers that every program shares, so a change to what code
//! generation emits for a call, a match or a thunk shows up as a readable diff.

use super::*;

/// The IR of a kernel-only program's own functions and module.
fn intermediate(text: &str) -> String {
    let memory = Memory(HashMap::from([(
        PathBuf::from("/project/main.mlisp"),
        text.to_owned(),
    )]));
    let session = Session::new("/project", kernel_only(), &memory);
    let module = session
        .native(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    let shared = [
        "define internal tailcc i64 @constructor.",
        "define internal tailcc i64 @primitive.",
        "define internal tailcc i64 @ml_apply.",
        "define internal tailcc i64 @ml_force(",
    ];
    let lines = module.lines().collect::<Vec<_>>();
    let start = lines
        .iter()
        .position(|line| line.starts_with("define "))
        .map_or(0, |first| {
            // The comment that names the first function belongs with it
            first - usize::from(first > 0 && lines[first - 1].starts_with("; "))
        });
    lines[start..]
        .iter()
        .take_while(|line| !shared.iter().any(|prefix| line.starts_with(prefix)))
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
