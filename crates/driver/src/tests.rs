// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Whole programs in memory, from source text to the value of `main`.

use std::{collections::HashMap, path::Path};

use super::*;

/// Source files held in memory.
#[derive(Default)]
struct Memory(HashMap<PathBuf, String>);

impl Sources for Memory {
    fn read(&self, path: &Path) -> Option<String> {
        self.0.get(path).cloned()
    }
}

fn kernel_only() -> Manifest {
    Manifest {
        prelude: PreludeChoice::None,
        ..Manifest::default()
    }
}

/// The value of `main` in a kernel-only program, or the rendered error.
fn kernel_program(text: &str) -> Result<String, String> {
    let memory = Memory::default();
    let session = Session::new("/project", kernel_only(), &memory);
    session
        .compile_text("main.mlisp", text)
        .map(|compiled| main_value(&compiled.value).to_string())
        .map_err(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.render()))
}

fn value(text: &str) -> String {
    kernel_program(text).unwrap_or_else(|error| panic!("{error}"))
}

fn error_code(text: &str) -> String {
    match kernel_program(text) {
        Ok(value) => panic!("expected an error, got {value}"),
        Err(error) => error.split(':').next().unwrap_or_default().to_owned(),
    }
}

#[test]
fn the_kernel_example_computes_a_mean() {
    let program = r#"(%token comment ";")
; A semicolon starts a comment from this line on.

(%data Sequence (element) Done (More element (Sequence element)))

(%signature sum (%arrow (Sequence %integer) %integer))
(%define sum
  (%lambda
    (%clause (Done) 0)
    (%clause ((More head tail)) (%integer.add head (sum tail)))))

(%define count
  (%lambda
    (%clause (Done) 0)
    (%clause ((More _ tail)) (%integer.add 1 (count tail)))))

; The integers from low to high, inclusive.
(%define range
  (%lambda
    (%clause (low high) (%when (%compare low high) 1) Done)
    (%clause (low high) (More low (range (%integer.add low 1) high)))))

(%define statistics
  (%lambda
    (%clause (numbers)
      (%let ((%define total (sum numbers))
             (%define size (count numbers)))
        (%record (total total) (size size) (mean (%integer.divide total size)))))))

(%define main (%field (statistics (range 1 10)) mean))
"#;
    assert_eq!(value(program), "5");
}

#[test]
fn integers_have_arbitrary_precision() {
    let program = "(%define factorial (%lambda (%clause (0) 1) (%clause (n) (%integer.multiply n (factorial (%integer.subtract n 1))))))
(%define main (factorial 30))";
    assert_eq!(value(program), "265252859812191058636308480000000");
}

#[test]
fn mutually_recursive_tail_calls_run_in_constant_space() {
    let program =
        "(%define isEven (%lambda (%clause (0) 1) (%clause (n) (isOdd (%integer.subtract n 1)))))
(%define isOdd (%lambda (%clause (0) 0) (%clause (n) (isEven (%integer.subtract n 1)))))
(%define main (isEven 1000000))";
    assert_eq!(value(program), "1");
}

#[test]
fn deep_recursion_and_long_lists_do_not_overflow() {
    let program = "(%define build (%lambda (%clause (0 list) list) (%clause (n list) (build (%integer.subtract n 1) (%cons n list)))))
(%define length (%lambda (%clause (%nil) 0) (%clause ((%cons _ rest)) (%integer.add 1 (length rest)))))
(%define main (length (build 200000 %nil)))";
    assert_eq!(value(program), "200000");
}

#[test]
fn division_by_zero_aborts() {
    assert_eq!(error_code("(%define main (%integer.divide 1 0))"), "abort");
}

#[test]
fn comment_markers_can_change_in_the_middle_of_a_file() {
    let program = "(%token comment \"#\")
# A comment (with an unbalanced parenthesis
(%define first 1)
(%hide (%token comment \"#\"))
(%token comment \";\")
; Another comment ) here
(%define main (%integer.add first 1))";
    assert_eq!(value(program), "2");
}

#[test]
fn records_project_and_update() {
    let program = "(%define person (%record (name \"Ada\") (age 36)))
(%define older (%update person (age 37)))
(%define main (%record (name (%field older name)) (age (%field older age)) (was (%field person age))))";
    assert_eq!(value(program), "{ age = 37, name = \"Ada\", was = 36 }");
}

#[test]
fn lists_and_shown_values() {
    let program = "(%data Option (a) None (Some a))
(%define main (%list (Some 1) None (Some (Some 2))))";
    assert_eq!(value(program), "[Some 1, None, Some (Some 2)]");
    assert_eq!(value("(%define main (%show (%list 1 2)))"), "\"[1, 2]\"");
}

#[test]
fn a_block_line_without_parentheses_is_a_group() {
    let program = "%define double (%lambda (%clause (x) (%integer.add x x)))
%define main (double 21)";
    assert_eq!(value(program), "42");
}

#[test]
fn errors_name_the_problem() {
    assert_eq!(error_code("(%define main undefinedName)"), "unbound-name");
    assert_eq!(
        error_code("(%define main 1)\n(%integer.add 1 2)\n(%define other 2)"),
        "expression-before-end"
    );
    assert_eq!(
        error_code("(%define ones (%cons 1 ones))\n(%define main ones)"),
        "recursive-value"
    );
    assert_eq!(
        error_code(
            "(%define size (%lambda (%clause (x) x)))\n(%define other 1)\n(%define size (%lambda (%clause (y) y)))"
        ),
        "duplicate-definition"
    );
}

#[test]
fn imports_between_files() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/main.mlisp"),
            "(%define Helper (%import \"./helper\"))\n(%open Helper)\n(%define main (double (%field Helper base)))".to_owned(),
        ),
        (
            PathBuf::from("/project/helper.mlisp"),
            "(%define base 21)\n(%define double (%lambda (%clause (x) (%integer.add x x))))".to_owned(),
        ),
    ]));
    let session = Session::new("/project", kernel_only(), &memory);
    let compiled = session
        .compile_file(Path::new("main.mlisp"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(main_value(&compiled.value).to_string(), "42");
}

#[test]
fn import_cycles_are_errors() {
    let memory = Memory(HashMap::from([
        (
            PathBuf::from("/project/a.mlisp"),
            "(%define B (%import \"./b\"))\n(%define main 1)".to_owned(),
        ),
        (
            PathBuf::from("/project/b.mlisp"),
            "(%define A (%import \"./a\"))\n(%define other 1)".to_owned(),
        ),
    ]));
    let session = Session::new("/project", kernel_only(), &memory);
    let error = session
        .compile_file(Path::new("a.mlisp"))
        .expect_err("a cycle fails");
    assert_eq!(error.code, "import-cycle");
}
