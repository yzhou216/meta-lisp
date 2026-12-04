// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Deeply nested and long source.  Reading, expansion, checking and printing are recursive, and
//! the tool runs them on a thread with a large stack, so nesting far deeper than a main thread
//! could hold compiles, runs and formats.  Some inputs once took time or memory that grew
//! faster than their length, and the tests at the end check that they stay quick.

mod common;

use std::{
    fs::File,
    path::{Path, PathBuf},
    process::Stdio,
    time::{Duration, Instant},
};

use common::{mlisp, shown};

/// Levels of nesting in each program, five times what the main thread's stack held.
const DEPTH: usize = 10_000;

/// A source file in a fresh temporary directory, removed when the test ends.
struct Source(PathBuf);

impl Source {
    fn new(name: &str, text: &str) -> Self {
        let directory =
            std::env::temp_dir().join(format!("mlisp-nesting-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).expect("the directory can be made");
        std::fs::write(directory.join("main.mlisp"), text).expect("the source can be written");
        Self(directory)
    }

    /// The source with a manifest beside it.
    fn with_manifest(self, manifest: &str) -> Self {
        std::fs::write(self.path().join("mlisp.toml"), manifest)
            .expect("the manifest can be written");
        self
    }

    fn path(&self) -> &Path {
        &self.0
    }

    /// Runs `mlisp` on the source with the given arguments before its name and returns what it
    /// printed, checking it succeeded.
    fn mlisp(&self, arguments: &[&str]) -> String {
        let output = mlisp()
            .current_dir(self.path())
            .args(arguments)
            .arg("main.mlisp")
            .output()
            .expect("mlisp runs");
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{}",
            shown(&output)
        );
        String::from_utf8_lossy(&output.stdout).into_owned()
    }

    /// Runs `mlisp` as `mlisp` does, and fails when it has not finished within the limit.  What
    /// it prints goes to files, so that a full pipe cannot stop it.
    fn mlisp_within(&self, arguments: &[&str], limit: Duration) -> String {
        let printed = self.path().join("printed");
        let errors = self.path().join("errors");
        let file = |path: &Path| File::create(path).expect("the output file can be made");
        let mut child = mlisp()
            .current_dir(self.path())
            .args(arguments)
            .arg("main.mlisp")
            .stdout(Stdio::from(file(&printed)))
            .stderr(Stdio::from(file(&errors)))
            .spawn()
            .expect("mlisp runs");
        let deadline = Instant::now() + limit;
        let finished = std::iter::from_fn(|| {
            (Instant::now() < deadline).then(|| {
                std::thread::sleep(Duration::from_millis(20));
                child.try_wait().expect("mlisp can be waited for")
            })
        })
        .flatten()
        .next();
        let Some(status) = finished else {
            let _ = child.kill();
            let _ = child.wait();
            panic!(
                "`mlisp {}` took longer than {limit:?} on {}",
                arguments.join(" "),
                self.path().display()
            );
        };
        let read = |path: &Path| std::fs::read_to_string(path).expect("the output can be read");
        let (printed, errors) = (read(&printed), read(&errors));
        assert!(
            status.success() && errors.is_empty(),
            "status {status}\nstdout {printed}\nstderr {errors}"
        );
        printed
    }
}

impl Drop for Source {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn nested_parentheses_run() {
    let text = format!("main = {}1{}\n", "(".repeat(DEPTH), ")".repeat(DEPTH));
    let source = Source::new("parentheses", &text);
    assert_eq!(source.mlisp(&["run"]), "1\n");
    assert_eq!(source.mlisp(&["format"]), "main = 1\n");
}

#[test]
fn long_operator_chains_run() {
    let terms = vec!["1"; DEPTH];
    let sum = Source::new("sum", &format!("main = {}\n", terms.join(" + ")));
    assert_eq!(sum.mlisp(&["run"]), format!("{DEPTH}\n"));
    assert_eq!(sum.mlisp(&["types"]), "main : Integer\n");
    let list = Source::new("list", &format!("main = {} ∷ []\n", terms.join(" ∷ ")));
    assert_eq!(
        list.mlisp(&["run"]),
        format!("[{}]\n", vec!["1"; DEPTH].join(", "))
    );
}

/// `(+ 1 (+ 1 ... 0))` in the Lisp surface, with `levels` calls of the macro `+`.
fn nested_lisp_sum(name: &str, levels: usize) -> Source {
    let text = format!(
        "(define main {}0{})\n",
        "(+ 1 ".repeat(levels),
        ")".repeat(levels)
    );
    Source::new(name, &text).with_manifest("prelude = \"lisp\"\n")
}

#[test]
fn nested_lisp_forms_run() {
    let source = nested_lisp_sum("lisp", DEPTH);
    assert_eq!(source.mlisp(&["run"]), format!("{DEPTH}\n"));
}

/// How long the nested macro calls, the long sum and the long module below may take.  An
/// optimized build ran each in under a second, and the code before they were made quick took
/// 12 seconds or more for each on the same machine, so the limit sits clear of both, with room
/// for a slower or busier machine.  The timed tests are left out of a debug build, whose code runs
/// about ten times slower and whose stack frames are too large for a sum of 60,000 terms even
/// on the tool's thread; `nix flake check` runs them.
const LIMIT: Duration = Duration::from_secs(8);

/// How long the `else if` chain below may take.  Its time still grows with the square of its
/// length, and the change that made it quick only divided that time by about four, from 12
/// seconds to 3.5 on the same machine, which no limit can tell apart on every machine.  This
/// limit catches only a much larger regression, such as a chain that grows faster than the
/// square of its length.
const CHAIN_LIMIT: Duration = Duration::from_secs(40);

/// Each macro call once copied its arguments and its result, so every call nested inside it
/// was copied once more: 5,000 levels took 12 seconds and 3.4 GB.
#[test]
#[cfg_attr(debug_assertions, ignore = "sized for an optimized build")]
fn nested_macro_calls_take_time_linear_in_their_depth() {
    let source = nested_lisp_sum("lisp-timed", 5_000);
    assert_eq!(source.mlisp_within(&["run"], LIMIT), "5000\n");
}

/// The resolver and the type checker once copied the list of variables a term uses at each
/// level of the term: a sum of 60,000 terms took 12 seconds.
#[test]
#[cfg_attr(debug_assertions, ignore = "sized for an optimized build")]
fn long_sums_take_time_linear_in_their_length() {
    let terms = 60_000;
    let text = format!("main = {}\n", vec!["1"; terms].join(" + "));
    let source = Source::new("sum-timed", &text);
    assert_eq!(source.mlisp_within(&["run"], LIMIT), format!("{terms}\n"));
}

/// A module's top level is one recursive group, and a call of one of its functions once made
/// the whole group's environment again, while the resolver and the type checker ordered its
/// definitions in time that grew with the square of their number or faster: this module of
/// 10,000 lines took 14 seconds to run, and takes half a second.
#[test]
#[cfg_attr(debug_assertions, ignore = "sized for an optimized build")]
fn long_modules_take_time_linear_in_their_length() {
    let blocks = 625;
    let block = |number: usize| {
        format!(
            "type Shape{number} =
  | Circle{number} Integer
  | Square{number} Integer

area{number} shape = match shape
  | Circle{number} radius ⇒ 3 * radius * radius
  | Square{number} side ⇒ side * side

total{number} shapes = match shapes
  | [] ⇒ 0
  | first ∷ rest ⇒ area{number} first + total{number} rest

shapes{number} = [Circle{number} {number}, Square{number} 2]

summary{number} = total{number} shapes{number}

"
        )
    };
    let text: String = (0..blocks)
        .map(block)
        .chain([format!("main = summary{}\n", blocks - 1)])
        .collect();
    assert!(text.lines().count() > 10_000);
    let source = Source::new("module-timed", &text);
    let last = blocks - 1;
    assert_eq!(
        source.mlisp_within(&["run"], LIMIT),
        format!("{}\n", 3 * last * last + 4)
    );
}

/// A line that continues the one above is read again with it, to see whether the joined line
/// has become a complete binding, so a chain of n `else` lines is read n times.  That stays,
/// but each reading once went through every rule for every token and kept every earlier
/// reading: 1,200 branches took 12 seconds, and 1,000 took 600 MB.
#[test]
#[cfg_attr(debug_assertions, ignore = "sized for an optimized build")]
fn else_if_chains_stay_quick() {
    let branches = 1_200;
    let lines: Vec<String> = std::iter::once(format!("  if score ≥ {branches} then {branches}"))
        .chain(
            (1..branches)
                .rev()
                .map(|branch| format!("  else if score ≥ {branch} then {branch}")),
        )
        .chain(["  else 0".to_owned()])
        .collect();
    let text = format!("grade score =\n{}\n\nmain = grade 5\n", lines.join("\n"));
    let source = Source::new("chain-timed", &text);
    assert_eq!(source.mlisp_within(&["run"], CHAIN_LIMIT), "5\n");
}
