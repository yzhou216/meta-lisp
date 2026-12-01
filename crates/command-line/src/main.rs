// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The `mlisp` tool.  It is the only part of the compiler that touches the file system: it
//! reads the manifest and source files and prints what the driver produces.

use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use clap::{Parser, Subcommand, ValueEnum};
use meta_lisp_diagnostics::Diagnostic;
use meta_lisp_driver::{Manifest, Session, Sources, Surface, kernel_terms, main_value};

#[derive(Parser)]
#[command(
    name = "mlisp",
    version,
    about = "Runs, checks, expands, converts and formats Meta Lisp programs"
)]
struct Arguments {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Compile a program and print the value of its `main`
    Run {
        /// The program's file; the manifest's `main` when left out
        file: Option<PathBuf>,
    },
    /// Compile files and report their errors
    Check {
        /// Files to check, compiled in parallel
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
    /// Print a file's kernel terms
    Expand {
        /// The file to expand
        file: PathBuf,
    },
    /// Print the inferred type of everything a file exports
    Types {
        /// The file to check
        file: PathBuf,
    },
    /// Print a file in another surface, for a project whose prelude reads that surface
    Convert {
        /// The surface to write
        #[arg(long)]
        to: SurfaceName,
        /// The file to convert
        file: PathBuf,
    },
    /// Print files formatted in the surface their project's prelude reads
    Format {
        /// Rewrite each file that is not formatted, instead of printing it
        #[arg(long, conflicts_with = "check")]
        write: bool,
        /// Name each file that is not formatted, and change nothing
        #[arg(long)]
        check: bool,
        /// Files to format
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
}

/// Rewriting files is a side effect of `format --write`, and only of it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FormatAction {
    Print,
    Write,
    Check,
}

/// The surfaces a file can be converted to.
#[derive(Clone, Copy, ValueEnum)]
enum SurfaceName {
    Standard,
    Lisp,
}

impl From<SurfaceName> for Surface {
    fn from(name: SurfaceName) -> Self {
        match name {
            SurfaceName::Standard => Surface::Standard,
            SurfaceName::Lisp => Surface::Lisp,
        }
    }
}

/// Exit statuses: success, errors in the program, an aborted evaluation, and a failure of the
/// tool itself.
const PROGRAM_ERROR: u8 = 1;
const ABORTED: u8 = 2;
const TOOL_FAILURE: u8 = 3;

/// Source text read from the file system.
struct FileSystem;

impl Sources for FileSystem {
    fn read(&self, path: &Path) -> Option<String> {
        std::fs::read_to_string(path).ok()
    }
}

/// The directory of the nearest `mlisp.toml` above a path, and the manifest it holds.
fn find_manifest(start: &Path) -> Result<(PathBuf, Manifest), String> {
    let found = start
        .ancestors()
        .map(|directory| directory.join("mlisp.toml"))
        .find(|candidate| candidate.is_file());
    match found {
        Some(path) => {
            let text = std::fs::read_to_string(&path)
                .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
            let manifest = Manifest::parse(&text).map_err(|diagnostic| diagnostic.render())?;
            let root = path.parent().map(Path::to_path_buf).unwrap_or_default();
            Ok((root, manifest))
        }
        None => Ok((start.to_path_buf(), Manifest::default())),
    }
}

fn absolute(path: &Path) -> Result<PathBuf, String> {
    std::path::absolute(path).map_err(|error| format!("cannot resolve {}: {error}", path.display()))
}

fn report(diagnostic: &Diagnostic) -> ExitCode {
    eprintln!("{}", diagnostic.render());
    ExitCode::from(if diagnostic.code == "abort" {
        ABORTED
    } else {
        PROGRAM_ERROR
    })
}

fn execute(arguments: Arguments) -> Result<ExitCode, String> {
    let current = std::env::current_dir().map_err(|error| error.to_string())?;
    match arguments.command {
        Command::Run { file } => {
            let start = match &file {
                Some(file) => absolute(file)?
                    .parent()
                    .map(Path::to_path_buf)
                    .unwrap_or(current),
                None => current,
            };
            let (root, manifest) = find_manifest(&start)?;
            let file = match file {
                Some(file) => absolute(&file)?,
                None => root.join(
                    manifest
                        .main
                        .clone()
                        .ok_or("no file was given and the manifest names no `main`")?,
                ),
            };
            let session = Session::new(root, manifest, &FileSystem);
            Ok(match session.compile_file(&file) {
                Ok(compiled) => {
                    println!("{}", main_value(&compiled.value));
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(&diagnostic),
            })
        }
        Command::Check { files } => {
            let files = files
                .iter()
                .map(|file| absolute(file))
                .collect::<Result<Vec<_>, _>>()?;
            let start = files
                .first()
                .and_then(|file| file.parent())
                .map(Path::to_path_buf)
                .unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = Session::new(root, manifest, &FileSystem);
            let statuses: Vec<ExitCode> = session
                .compile_files(&files)
                .into_iter()
                .map(|(_, compiled)| match compiled {
                    Ok(_) => ExitCode::SUCCESS,
                    Err(diagnostic) => report(&diagnostic),
                })
                .collect();
            Ok(statuses
                .into_iter()
                .find(|status| *status != ExitCode::SUCCESS)
                .unwrap_or(ExitCode::SUCCESS))
        }
        Command::Types { file } => {
            let file = absolute(&file)?;
            let start = file.parent().map(Path::to_path_buf).unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = Session::new(root, manifest, &FileSystem);
            Ok(match session.compile_file(&file) {
                Ok(compiled) => {
                    compiled
                        .types
                        .record
                        .iter()
                        .for_each(|(name, scheme)| println!("{name} : {scheme}"));
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(&diagnostic),
            })
        }
        Command::Convert { to, file } => {
            let file = absolute(&file)?;
            let start = file.parent().map(Path::to_path_buf).unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = Session::new(root, manifest, &FileSystem);
            Ok(match session.convert_file(&file, to.into()) {
                Ok(text) => {
                    print!("{text}");
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(&diagnostic),
            })
        }
        Command::Format {
            write,
            check,
            files,
        } => {
            let action = match (write, check) {
                (true, _) => FormatAction::Write,
                (_, true) => FormatAction::Check,
                _ => FormatAction::Print,
            };
            let files = files
                .iter()
                .map(|file| absolute(file))
                .collect::<Result<Vec<_>, _>>()?;
            let start = files
                .first()
                .and_then(|file| file.parent())
                .map(Path::to_path_buf)
                .unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = Session::new(root, manifest, &FileSystem);
            let statuses = files
                .iter()
                .map(|file| format_one(&session, file, action))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(statuses
                .into_iter()
                .find(|status| *status != ExitCode::SUCCESS)
                .unwrap_or(ExitCode::SUCCESS))
        }
        Command::Expand { file } => {
            let file = absolute(&file)?;
            let start = file.parent().map(Path::to_path_buf).unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = Session::new(root, manifest, &FileSystem);
            Ok(match session.expand_file(&file) {
                Ok(expanded) => {
                    println!("{}", kernel_terms(&expanded));
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(&diagnostic),
            })
        }
    }
}

/// Formats one file: prints it, rewrites it when it changes, or reports whether it would.
fn format_one(session: &Session, file: &Path, action: FormatAction) -> Result<ExitCode, String> {
    let formatted = match session.format_file(file) {
        Ok(formatted) => formatted,
        Err(diagnostic) => return Ok(report(&diagnostic)),
    };
    let original = std::fs::read_to_string(file)
        .map_err(|error| format!("cannot read {}: {error}", file.display()))?;
    match action {
        FormatAction::Print => {
            print!("{formatted}");
            Ok(ExitCode::SUCCESS)
        }
        FormatAction::Write if formatted != original => std::fs::write(file, formatted)
            .map(|()| ExitCode::SUCCESS)
            .map_err(|error| format!("cannot write {}: {error}", file.display())),
        FormatAction::Write => Ok(ExitCode::SUCCESS),
        FormatAction::Check if formatted != original => {
            eprintln!("{} is not formatted", file.display());
            Ok(ExitCode::from(PROGRAM_ERROR))
        }
        FormatAction::Check => Ok(ExitCode::SUCCESS),
    }
}

fn main() -> ExitCode {
    execute(Arguments::parse()).unwrap_or_else(|message| {
        eprintln!("mlisp: {message}");
        ExitCode::from(TOOL_FAILURE)
    })
}
