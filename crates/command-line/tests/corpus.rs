// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The programs under `tests/` at the root of the repository, which the milestones name.  Each
//! one runs under `mlisp run` against its golden output: the exit status, what it printed and
//! any diagnostic.  The golden output of a program under `tests/types/` also holds the type
//! schemes that `mlisp types` prints.  On Unix the programs of the suites that the native
//! milestone names are also built with `mlisp build`, and a native program must print the same
//! output, exit with the same status, abort with the same message and leave no object alive.
//! Every program that reads is formatted as `mlisp format` would print it.
//!
//! A program is a file in a suite's directory, or a directory with a `main.mlisp` and the
//! modules it imports.  A directory may hold an `mlisp.toml`, as `tests/kernel/` does to start
//! from the kernel alone.  The programs run at the same time, since some of them make millions
//! of calls.

mod common;

use std::{
    path::{Path, PathBuf},
    process::Output,
};

use common::{corpus, mlisp, observed, shown};

/// The suites whose programs native code must run as the interpreter does.
#[cfg(unix)]
const NATIVE_SUITES: [&str; 3] = ["kernel", "standard", "types"];

/// Programs that only an optimized build runs, as `nix flake check` does, since the interpreter
/// of a debug build would take minutes over them.  A test of the driver runs `even-odd.mlisp`
/// with a shorter chain of calls in a debug build.
const OPTIMIZED_ONLY: [&str; 1] = ["kernel-even-odd"];

/// One program of the corpus.
struct Program {
    /// The suite and the program's name, which name its golden file
    name: String,
    suite: String,
    /// The file that `mlisp run` runs
    main: PathBuf,
    /// The source files of the program, which the formatter must leave alone
    files: Vec<PathBuf>,
}

fn entries(directory: &Path) -> Vec<PathBuf> {
    let listing = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("{} cannot be read: {error}", directory.display()));
    listing
        .map(|entry| entry.expect("the directory can be listed").path())
        .collect()
}

fn is_source(path: &Path) -> bool {
    path.extension()
        .is_some_and(|extension| extension == "mlisp")
}

fn file_name(path: &Path) -> String {
    path.file_stem()
        .expect("a program has a name")
        .to_string_lossy()
        .into_owned()
}

/// Every program of every suite, in a stable order.
fn programs() -> Vec<Program> {
    let suites = entries(&corpus())
        .into_iter()
        .filter(|path| path.is_dir())
        .collect::<Vec<_>>();
    let found = suites.iter().flat_map(|directory| {
        let suite = file_name(directory);
        entries(directory)
            .into_iter()
            .filter_map(move |path| {
                if is_source(&path) {
                    Some(Program {
                        name: format!("{suite}-{}", file_name(&path)),
                        suite: suite.clone(),
                        main: path.clone(),
                        files: vec![path],
                    })
                } else if path.join("main.mlisp").is_file() {
                    Some(Program {
                        name: format!("{suite}-{}", file_name(&path)),
                        suite: suite.clone(),
                        main: path.join("main.mlisp"),
                        files: entries(&path)
                            .into_iter()
                            .filter(|file| is_source(file))
                            .collect(),
                    })
                } else {
                    None
                }
            })
            .collect::<Vec<_>>()
    });
    let sorted = found
        .map(|program| (program.name.clone(), program))
        .collect::<std::collections::BTreeMap<_, _>>();
    sorted.into_values().collect()
}

/// `mlisp` run from a program's own directory on one of its files, so that a diagnostic names
/// the file without the path to the repository.
fn tool(command: &str, file: &Path, options: &[&str]) -> Output {
    mlisp()
        .current_dir(file.parent().expect("a program is in a suite"))
        .arg(command)
        .args(options)
        .arg(file.file_name().expect("a program has a name"))
        .output()
        .expect("mlisp runs")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// A program's golden output: the exit status, what it printed, any diagnostic, and the type
/// schemes when they are asked for.
fn golden(run: &Output, types: Option<&Output>) -> String {
    let section = |title: &str, bytes: &[u8]| {
        if bytes.is_empty() {
            String::new()
        } else {
            format!("{title}:\n{}", text(bytes))
        }
    };
    format!(
        "status: {:?}\n{}{}{}",
        run.status.code(),
        section("stdout", &run.stdout),
        section("stderr", &run.stderr),
        types.map_or_else(String::new, |types| section("types", &types.stdout))
    )
}

#[cfg(unix)]
fn native(program: &Program) -> Output {
    let directory = std::env::temp_dir().join(format!(
        "mlisp-corpus-{}-{}",
        std::process::id(),
        program.name
    ));
    std::fs::create_dir_all(&directory).expect("the temporary directory can be made");
    let output = common::built(&program.main, &directory.join(&program.name));
    let _ = std::fs::remove_dir_all(&directory);
    output
}

/// What running a program found.
struct Ran {
    run: Output,
    types: Option<Output>,
    native: Option<Output>,
    unformatted: Vec<String>,
}

/// Whether a program reads and checks, so that it has a value or an abort.
fn finishes(run: &Output) -> bool {
    matches!(run.status.code(), Some(0 | 2))
}

fn ran(program: &Program) -> Ran {
    let run = tool("run", &program.main, &[]);
    let types = (program.suite == "types" && run.status.success())
        .then(|| tool("types", &program.main, &[]));
    #[cfg(unix)]
    let native = (NATIVE_SUITES.contains(&program.suite.as_str()) && finishes(&run))
        .then(|| native(program));
    #[cfg(not(unix))]
    let native = None;
    // The kernel's programs have no surface to format
    let unformatted = if program.suite != "kernel" && finishes(&run) {
        program
            .files
            .iter()
            .map(|file| (file, tool("format", file, &["--check"])))
            .filter(|(_, output)| !output.status.success())
            .map(|(file, output)| format!("{}: {}", file.display(), shown(&output)))
            .collect()
    } else {
        Vec::new()
    };
    Ran {
        run,
        types,
        native,
        unformatted,
    }
}

#[test]
fn programs_print_their_golden_output_natively_too() {
    let programs = programs()
        .into_iter()
        .filter(|program| {
            !(cfg!(debug_assertions) && OPTIMIZED_ONLY.contains(&program.name.as_str()))
        })
        .collect::<Vec<_>>();
    let results = std::thread::scope(|scope| {
        let running = programs
            .iter()
            .map(|program| scope.spawn(move || ran(program)))
            .collect::<Vec<_>>();
        running
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect::<Vec<_>>()
    });
    programs.iter().zip(&results).for_each(|(program, ran)| {
        insta::with_settings!({
            snapshot_suffix => program.name.as_str(),
            input_file => &program.main,
            prepend_module_to_snapshot => false,
        }, {
            insta::assert_snapshot!("program", golden(&ran.run, ran.types.as_ref()));
        });
        if let Some(native) = &ran.native {
            assert_eq!(
                observed(&ran.run),
                observed(native),
                "{}:\ninterpreted: {}\nnative: {}",
                program.name,
                shown(&ran.run),
                shown(native)
            );
        }
        assert!(
            ran.unformatted.is_empty(),
            "{} is not formatted:\n{}",
            program.name,
            ran.unformatted.join("\n")
        );
    });
}

/// A program under `tests/surfaces/` comes in a standard and a Lisp version, `name-standard`
/// and `name-lisp`, which `mlisp expand` prints as the same kernel terms.
#[test]
fn both_surfaces_expand_to_the_same_terms() {
    let programs = programs();
    let surfaces = programs
        .iter()
        .filter(|program| program.suite == "surfaces")
        .collect::<Vec<_>>();
    let pairs = surfaces
        .iter()
        .filter_map(|standard| {
            let name = standard.name.strip_suffix("-standard")?;
            surfaces
                .iter()
                .find(|lisp| lisp.name == format!("{name}-lisp"))
                .map(|lisp| (standard, lisp))
        })
        .collect::<Vec<_>>();
    assert!(
        !pairs.is_empty(),
        "tests/surfaces/ holds no pair of programs"
    );
    pairs.iter().for_each(|(standard, lisp)| {
        let expanded = |program: &Program| text(&tool("expand", &program.main, &[]).stdout);
        assert_eq!(
            expanded(standard),
            expanded(lisp),
            "{} and {} expand differently",
            standard.name,
            lisp.name
        );
    });
}
