// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Generated kernel programs in the interpreter and as native code.  Each program that the
//! strategy of `meta-lisp-generator` makes runs under `mlisp run` and as the executable that
//! `mlisp build` makes of it, with the leak check.  Both must print the same output and exit
//! with the same status, and an abort must give the same message.  A program that does not
//! compile is a bug in the generator, since every generated program is meant to type check.
//! `proptest` shrinks a failing program before it reports it.
//!
//! `MLISP_GENERATED_CASES` sets the number of programs, 24 by default, and
//! `MLISP_GENERATED_SEED` the seed, 0 by default, so that the test sees the same programs on
//! every run unless asked otherwise.  When `MLISP_MODEL` names the model's executable, the
//! programs use the features on which the model must agree too, and the model also runs what
//! `mlisp expand` prints for each.
//!
//! The test needs `clang` and the runtime library, as `native.rs` does.

#![cfg(unix)]

mod common;

use std::{
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

use common::mlisp;
use meta_lisp_generator::{Features, MANIFEST, Program, programs, seeded_random};
use proptest::{
    prelude::*,
    test_runner::{Config, TestCaseError, TestRunner},
};

/// The longest that one run of a generated program may take.  Generated programs finish in
/// well under a second, so a run that takes longer is a generator bug or a hang.
const TIME_LIMIT: Duration = Duration::from_secs(60);

/// How a run ended, as the three implementations must agree on it.
#[derive(Debug, PartialEq, Eq)]
struct Outcome {
    status: Option<i32>,
    output: String,
    /// The first line of the diagnostic of an abort, which names its message
    abort: Option<String>,
}

/// What a finished run left behind.
struct Finished {
    outcome: Outcome,
    errors: String,
}

impl Finished {
    fn shown(&self) -> String {
        format!(
            "status {:?}\nstdout {}\nstderr {}",
            self.outcome.status, self.outcome.output, self.errors
        )
    }
}

fn number(variable: &str, default: u64) -> u64 {
    std::env::var(variable)
        .ok()
        .map(|value| {
            value
                .parse()
                .unwrap_or_else(|error| panic!("{variable}={value}: {error}"))
        })
        .unwrap_or(default)
}

/// Runs a command with its output in files of the directory, so that a program that prints a
/// lot cannot block, and kills it once it takes longer than `TIME_LIMIT`.
fn run(command: &mut Command, directory: &Path, label: &str) -> Result<Finished, TestCaseError> {
    let output_path = directory.join(format!("{label}.out"));
    let errors_path = directory.join(format!("{label}.err"));
    let create = |path: &Path| std::fs::File::create(path).expect("the output file can be made");
    let mut child = command
        .stdin(Stdio::null())
        .stdout(create(&output_path))
        .stderr(create(&errors_path))
        .spawn()
        .expect("the command starts");
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("the command can be waited for") {
            break status;
        }
        if start.elapsed() > TIME_LIMIT {
            let _ = child.kill();
            let _ = child.wait();
            return Err(TestCaseError::fail(format!(
                "{label} ran for more than {} seconds",
                TIME_LIMIT.as_secs()
            )));
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let read = |path: &Path| {
        String::from_utf8_lossy(&std::fs::read(path).expect("the output can be read")).into_owned()
    };
    let errors = read(&errors_path);
    let abort = (status.code() == Some(2)).then(|| errors.lines().next().unwrap_or("").to_owned());
    Ok(Finished {
        outcome: Outcome {
            status: status.code(),
            output: read(&output_path),
            abort,
        },
        errors,
    })
}

/// Runs one program every way and compares the outcomes.
fn agrees(directory: &Path, program: &Program, model: Option<&Path>) -> Result<(), TestCaseError> {
    let source = directory.join("generated.mlisp");
    std::fs::write(&source, program.source()).expect("the program can be written");
    let interpreted = run(mlisp().arg("run").arg(&source), directory, "interpreted")?;
    prop_assert!(
        matches!(interpreted.outcome.status, Some(0 | 2)),
        "the generated program does not compile, which is a generator bug:\n{}",
        interpreted.shown()
    );

    let executable = directory.join("generated");
    let build = run(
        mlisp()
            .arg("build")
            .arg(&source)
            .arg("--output")
            .arg(&executable),
        directory,
        "build",
    )?;
    prop_assert_eq!(
        build.outcome.status,
        Some(0),
        "mlisp build failed:\n{}",
        build.shown()
    );
    let native = run(
        Command::new(&executable).env("MLISP_LEAK_CHECK", "1"),
        directory,
        "native",
    )?;
    prop_assert!(
        native.outcome.status != Some(0)
            || native.errors.contains("mlisp: 0 objects are alive at exit"),
        "native code leaked:\n{}",
        native.shown()
    );
    prop_assert_eq!(
        &interpreted.outcome,
        &native.outcome,
        "the interpreter and native code disagree\ninterpreted: {}\nnative: {}",
        interpreted.shown(),
        native.shown()
    );

    if let Some(model) = model {
        let expanded = run(mlisp().arg("expand").arg(&source), directory, "expanded")?;
        prop_assert_eq!(expanded.outcome.status, Some(0), "{}", expanded.shown());
        let terms = directory.join("generated.kernel");
        std::fs::write(&terms, &expanded.outcome.output).expect("the terms can be written");
        let modeled = run(Command::new(model).arg(&terms), directory, "modeled")?;
        prop_assert_eq!(
            &interpreted.outcome,
            &modeled.outcome,
            "the interpreter and the model disagree\ninterpreted: {}\nmodel: {}",
            interpreted.shown(),
            modeled.shown()
        );
    }
    Ok(())
}

#[test]
fn generated_programs_agree() {
    let directory = std::env::temp_dir().join(format!("mlisp-generated-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("the temporary directory can be made");
    std::fs::write(directory.join("mlisp.toml"), MANIFEST).expect("the manifest can be written");
    let model = std::env::var_os("MLISP_MODEL").map(PathBuf::from);
    let strategy = match model {
        Some(_) => {
            let [lazy, aborting] = Features::for_the_model();
            prop_oneof![programs(lazy), programs(aborting)].boxed()
        }
        None => programs(Features::all()).boxed(),
    };
    let config = Config {
        cases: number("MLISP_GENERATED_CASES", 24) as u32,
        failure_persistence: None,
        // Every step runs a program three ways, so shrinking stops after a few minutes
        max_shrink_iters: 400,
        ..Config::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, seeded_random(number("MLISP_GENERATED_SEED", 0)));
    let result = runner.run(&strategy, |program| {
        agrees(&directory, &program, model.as_deref())
    });
    let _ = std::fs::remove_dir_all(&directory);
    if let Err(error) = result {
        panic!("{error}");
    }
}
