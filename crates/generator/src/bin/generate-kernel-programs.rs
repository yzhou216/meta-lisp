// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Writes a corpus of generated kernel programs, with the manifest they need, for
//! `model/differential.sh`.  The corpus depends only on the seed and the count, so the flake's
//! check sees the same programs on every run.  Half of the programs use laziness without aborts
//! and half aborts without laziness, the two feature sets on which the model must agree with the
//! interpreter.
//!
//! Usage: `generate-kernel-programs [--seed N] [--count N] DIRECTORY`

use std::{path::PathBuf, process::ExitCode};

use meta_lisp_generator::{Features, MANIFEST, programs, seeded_random};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, TestRunner},
};

/// What the command line asks for.
struct Request {
    seed: u64,
    count: usize,
    directory: PathBuf,
}

const USAGE: &str = "usage: generate-kernel-programs [--seed N] [--count N] DIRECTORY";

fn parse(arguments: &[String]) -> Result<Request, String> {
    let number = |value: Option<&String>, flag: &str| {
        value
            .ok_or_else(|| format!("{flag} needs a number"))?
            .parse::<u64>()
            .map_err(|error| format!("{flag}: {error}"))
    };
    match arguments {
        [flag, value, rest @ ..] if flag == "--seed" => Ok(Request {
            seed: number(Some(value), flag)?,
            ..parse(rest)?
        }),
        [flag, value, rest @ ..] if flag == "--count" => Ok(Request {
            count: number(Some(value), flag)? as usize,
            ..parse(rest)?
        }),
        [directory] if !directory.starts_with("--") => Ok(Request {
            seed: 0,
            count: 40,
            directory: PathBuf::from(directory),
        }),
        _ => Err(USAGE.to_owned()),
    }
}

fn write(request: &Request) -> Result<(), String> {
    let mut runner = TestRunner::new_with_rng(Config::default(), seeded_random(request.seed));
    std::fs::create_dir_all(&request.directory).map_err(|error| error.to_string())?;
    std::fs::write(request.directory.join("mlisp.toml"), MANIFEST)
        .map_err(|error| error.to_string())?;
    let feature_sets = Features::for_the_model();
    (0..request.count).try_for_each(|index| {
        let features = feature_sets[index % feature_sets.len()];
        let program = programs(features)
            .new_tree(&mut runner)
            .map_err(|error| error.to_string())?
            .current();
        let path = request
            .directory
            .join(format!("generated-{index:03}.mlisp"));
        std::fs::write(&path, program.source())
            .map_err(|error| format!("{}: {error}", path.display()))
    })
}

fn main() -> ExitCode {
    let arguments = std::env::args().skip(1).collect::<Vec<_>>();
    match parse(&arguments).and_then(|request| write(&request)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("generate-kernel-programs: {message}");
            ExitCode::FAILURE
        }
    }
}
