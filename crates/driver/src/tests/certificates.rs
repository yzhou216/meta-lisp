// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Golden tests of the explicitly typed kernel terms that `mlisp expand --typed` prints, the
//! certificates that the Lean model checks.  Each snapshot shows one part of the elaboration:
//! instantiations at uses, rows at row variables, schemes at definitions, types at lambdas,
//! recursive groups, rigid signature variables, laziness, and the declarations and
//! assumptions a module needs.

use super::*;

/// The certificate of a program held in memory, under a manifest.
fn certificate_with(manifest: Manifest, text: &str) -> String {
    let memory = Memory(HashMap::from([(
        PathBuf::from("/project/main.mlisp"),
        text.to_owned(),
    )]));
    let session = Session::new("/project", manifest, &memory);
    session
        .typed_file(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()))
}

fn certificate(text: &str) -> String {
    certificate_with(kernel_only(), text)
}

#[test]
fn a_polymorphic_definition_is_instantiated_at_each_use() {
    insta::assert_snapshot!(certificate(
        r#"(%define identity (%lambda (%clause (x) x)))
(%define main (%record (number (identity 1)) (text (identity "one"))))"#
    ));
}

#[test]
fn a_use_inside_its_own_group_instantiates_its_own_variables() {
    insta::assert_snapshot!(certificate(
        "(%define length (%lambda (%clause (%nil) 0) (%clause ((%cons _ rest)) (%integer.add 1 (length rest)))))
(%define main (length (%list 1 2 3)))"
    ));
}

#[test]
fn functions_that_call_each_other_form_one_group() {
    insta::assert_snapshot!(certificate(
        "(%define isEven (%lambda (%clause (0) 1) (%clause (n) (isOdd (%integer.subtract n 1)))))
(%define isOdd (%lambda (%clause (0) 0) (%clause (n) (isEven (%integer.subtract n 1)))))
(%define main (isEven 10))"
    ));
}

#[test]
fn a_signature_gives_the_scheme_its_definition_is_checked_against() {
    insta::assert_snapshot!(certificate(
        "(%data Nested (a) Flat (Nest a (Nested (%list a))))
(%signature depth (%arrow (Nested a) %integer))
(%define depth (%lambda (%clause (Flat) 0) (%clause ((Nest _ inner)) (%integer.add 1 (depth inner)))))
(%define main (depth (Nest 1 (Nest (%list 2) Flat))))"
    ));
}

/// A definition inside a function with a signature generalizes only its own variables, which
/// are named apart from the signature's, and a value equal to a parameter is not generalized.
#[test]
fn inner_definitions_generalize_apart_from_the_signature_around_them() {
    insta::assert_snapshot!(certificate(
        "(%signature keep (%arrow a (%record (first a) (second a) (third %integer))))
(%define keep
  (%lambda
    (%clause (x)
      (%let ((%define constant (%lambda (%clause (ignored) x)))
             (%define same x)
             (%define identity (%lambda (%clause (b) b))))
        (%record (first (constant 1)) (second (constant same)) (third (identity 3)))))))
(%define main (%field (keep \"kept\") third))"
    ));
}

#[test]
fn a_lazy_parameter_is_delayed_at_calls_and_forced_at_uses() {
    insta::assert_snapshot!(certificate(
        "(%signature choose (%arrow %integer (%arrow (%lazy a) (%arrow (%lazy a) a))))
(%define choose (%lambda (%clause (0 _ otherwise) otherwise) (%clause (_ chosen _) chosen)))
(%define main (choose 1 2 (%integer.divide 1 0)))"
    ));
}

#[test]
fn names_bound_twice_are_spelled_apart() {
    insta::assert_snapshot!(certificate(
        "(%define x 1)
(%define addX (%lambda (%clause (y) (%let ((%define x 2)) (%integer.add x y)))))
(%define main (%integer.add x (addX 3)))"
    ));
}

#[test]
fn a_block_and_its_records_keep_their_types() {
    insta::assert_snapshot!(certificate(
        "(%define point (%record (x 1) (y 2)))
(%define moved (%update point (x 3)))
(%define main (%let ((%define sum (%integer.add (%field moved x) (%field point y)))) sum))"
    ));
}

/// A row variable stands for the row a use gives it: a closed row, a row with fields and a row
/// variable of its own, or a row variable alone.
#[test]
fn a_row_variable_is_instantiated_at_the_row_it_stands_for() {
    insta::assert_snapshot!(certificate(
        "(%define getX (%lambda (%clause (p) (%field p x))))
(%define both (%lambda (%clause (p) (%integer.add (getX p) (%field p y)))))
(%define main (%record (alone (getX (%record (x 1)))) (more (getX (%record (x 2) (y 3)))) (both both)))"
    ));
}

#[test]
fn values_from_the_prelude_are_assumed_with_their_schemes() {
    insta::assert_snapshot!(certificate_with(
        Manifest::default(),
        "main = if 1 + 2 == 3 then Some \"three\" else None"
    ));
}

#[test]
fn a_module_that_would_abort_is_printed_without_running_it() {
    assert!(certificate("(%define main (%integer.divide 1 0))").contains("%integer.divide"));
}

#[test]
fn a_library_module_is_printed_by_name() {
    let memory = Memory::default();
    let session = Session::new("/project", Manifest::default(), &memory);
    let printed = session
        .typed_library("standard/symbols")
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(printed.starts_with("(%let "));
    assert_eq!(
        session
            .typed_library("standard/missing")
            .expect_err("there is no such module")
            .code,
        "missing-module"
    );
}

#[test]
fn the_fields_of_an_earlier_module_are_assumed_with_their_schemes() {
    let memory = Memory::default();
    let session = Session::new("/project", Manifest::default(), &memory);
    let printed = session
        .typed_library("standard/prelude")
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!printed.contains("%module"));
    assert!(printed.contains("(%assume reject (%forall ("));
    assert!(printed.contains("(Syntax (%record (children children) "));
    assert!(printed.contains("(reject (%at reject "));
}
