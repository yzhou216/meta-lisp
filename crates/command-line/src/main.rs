// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The `mlisp` tool.  It is the only part of the compiler that touches the file system: it
//! reads the manifest and source files and prints what the driver produces.  Every error and
//! warning it prints, its own failures included, is a diagnostic drawn the same way.

mod build;
mod failure;
mod reporting;

use std::{
    io::Write,
    path::{Path, PathBuf},
    process::ExitCode,
};

use clap::{Parser, Subcommand, ValueEnum};
use failure::{failure, unreadable, unwritable};
use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_driver::{Cache, Manifest, Session, Sources, Surface, kernel_terms, main_value};
use reporting::{Appearance, Style};

#[derive(Parser)]
#[command(
    name = "mlisp",
    version,
    about = "Runs, checks, expands, converts and formats Meta Lisp programs"
)]
struct Arguments {
    /// How errors and warnings are drawn: graphical shows the source around each one, and
    /// narrated describes them in plain sentences, for screen readers and tools
    #[arg(
        long,
        global = true,
        value_enum,
        value_name = "STYLE",
        env = "MLISP_DIAGNOSTICS",
        default_value_t = Style::Graphical
    )]
    diagnostics: Style,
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
        #[arg(required_unless_present = "library")]
        file: Option<PathBuf>,
        /// Expand a module of the bundled library, such as `standard/prelude`, instead of a file
        #[arg(long, conflicts_with = "file")]
        library: Option<String>,
        /// Print the explicitly typed terms that type checking produces, which the Lean model
        /// checks, instead of the terms before resolution
        #[arg(long)]
        typed: bool,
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
    /// Compile a program to a native executable through LLVM, keeping each module's object
    /// file under `build/` for the next build
    Build {
        /// The program's file
        file: PathBuf,
        /// The executable to write; the file's name without its extension when left out
        #[arg(long, short)]
        output: Option<PathBuf>,
        /// Write the main module's LLVM IR instead of an executable
        #[arg(long)]
        emit_llvm: bool,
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

/// Source text and cached modules read from the file system.
struct FileSystem;

impl Sources for FileSystem {
    fn read(&self, path: &Path) -> Option<String> {
        std::fs::read_to_string(path).ok()
    }
}

impl Cache for FileSystem {
    fn read(&self, path: &Path) -> Option<Vec<u8>> {
        std::fs::read(path).ok()
    }
}

/// A session over the file system that keeps the cache of compiled modules under `build/`.
fn session(root: PathBuf, manifest: Manifest) -> Session<'static> {
    Session::new(root, manifest, &FileSystem).with_cache(&FileSystem)
}

/// Writes the cache files of every module a session compiled from source.  The cache only
/// saves work, so a file that cannot be written, as in a read-only source tree, is left out
/// without an error, and the next command compiles that module from source again.
fn keep_cache(session: &Session) {
    session.cache_files().iter().for_each(|file| {
        let _ = build::write_into_place(&file.path, &file.bytes);
    });
}

/// The directory of the nearest `mlisp.toml` above a path, and the manifest it holds.
fn find_manifest(start: &Path) -> Outcome<(PathBuf, Manifest)> {
    let found = start
        .ancestors()
        .map(|directory| directory.join("mlisp.toml"))
        .find(|candidate| candidate.is_file());
    match found {
        Some(path) => {
            let text = std::fs::read_to_string(&path).map_err(|error| unreadable(&path, error))?;
            let manifest = Manifest::parse(&text)?;
            let root = path.parent().map(Path::to_path_buf).unwrap_or_default();
            Ok((root, manifest))
        }
        None => Ok((start.to_path_buf(), Manifest::default())),
    }
}

fn absolute(path: &Path) -> Outcome<PathBuf> {
    std::path::absolute(path).map_err(|error| {
        failure(
            "unresolvable-path",
            format!("cannot resolve {}", path.display()),
            error,
        )
    })
}

/// Writes a command's output.  A reader that stops early, as `head` does, closes the pipe, which
/// ends the output quietly instead of failing.
fn emit(text: &str) -> Outcome<()> {
    let mut stdout = std::io::stdout().lock();
    match stdout
        .write_all(text.as_bytes())
        .and_then(|()| stdout.flush())
    {
        Err(error) if error.kind() != std::io::ErrorKind::BrokenPipe => Err(failure(
            "unwritable-output",
            "cannot write the output",
            error,
        )),
        _ => Ok(()),
    }
}

/// Prints the warnings about every module a command checked.
fn warn(appearance: &Appearance, session: &Session) {
    session
        .warnings()
        .iter()
        .for_each(|warning| appearance.print(warning));
}

/// Prints an error in the program, and gives the exit status it calls for.
fn report(appearance: &Appearance, diagnostic: &Diagnostic) -> ExitCode {
    appearance.print(diagnostic);
    ExitCode::from(if diagnostic.code == "abort" {
        ABORTED
    } else {
        PROGRAM_ERROR
    })
}

fn execute(command: Command, appearance: &Appearance) -> Outcome<ExitCode> {
    let current = std::env::current_dir().map_err(|error| {
        failure(
            "missing-current-directory",
            "cannot find the current directory",
            error,
        )
    })?;
    match command {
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
                None => root.join(manifest.main.clone().ok_or_else(|| {
                    Box::new(
                        Diagnostic::error(
                            "missing-main",
                            "no file was given and the manifest names no `main`",
                        )
                        .with_hint(
                            "give the program's file, or name it with `main` in the \
                             `[package]` table of mlisp.toml",
                        ),
                    )
                })?),
            };
            let session = session(root, manifest);
            let compiled = session.compile_file(&file);
            keep_cache(&session);
            warn(appearance, &session);
            Ok(match compiled {
                Ok(compiled) => {
                    emit(&format!("{}\n", main_value(&compiled.value)))?;
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(appearance, &diagnostic),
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
            let session = session(root, manifest);
            let compiled = session.compile_files(&files);
            keep_cache(&session);
            warn(appearance, &session);
            let statuses: Vec<ExitCode> = compiled
                .into_iter()
                .map(|(_, compiled)| match compiled {
                    Ok(_) => ExitCode::SUCCESS,
                    Err(diagnostic) => report(appearance, &diagnostic),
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
            let session = session(root, manifest);
            let compiled = session.compile_file(&file);
            keep_cache(&session);
            warn(appearance, &session);
            Ok(match compiled {
                Ok(compiled) => {
                    emit(
                        &compiled
                            .types
                            .record
                            .iter()
                            .map(|(name, scheme)| format!("{name} : {scheme}\n"))
                            .collect::<String>(),
                    )?;
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(appearance, &diagnostic),
            })
        }
        Command::Convert { to, file } => {
            let file = absolute(&file)?;
            let start = file.parent().map(Path::to_path_buf).unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = session(root, manifest);
            let converted = session.convert_file(&file, to.into());
            keep_cache(&session);
            Ok(match converted {
                Ok(text) => {
                    emit(&text)?;
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(appearance, &diagnostic),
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
            let session = session(root, manifest);
            let statuses = files
                .iter()
                .map(|file| format_one(appearance, &session, file, action))
                .collect::<Result<Vec<_>, _>>();
            keep_cache(&session);
            let statuses = statuses?;
            Ok(statuses
                .into_iter()
                .find(|status| *status != ExitCode::SUCCESS)
                .unwrap_or(ExitCode::SUCCESS))
        }
        Command::Build {
            file,
            output,
            emit_llvm,
        } => {
            let file = absolute(&file)?;
            let start = file.parent().map(Path::to_path_buf).unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = session(root.clone(), manifest);
            let program = session.native(&file);
            keep_cache(&session);
            warn(appearance, &session);
            let program = match program {
                Ok(program) => program,
                Err(diagnostic) => return Ok(report(appearance, &diagnostic)),
            };
            let output = output.unwrap_or_else(|| {
                let executable = file.with_extension("");
                if emit_llvm {
                    executable.with_extension("ll")
                } else {
                    executable
                }
            });
            if emit_llvm {
                std::fs::write(&output, &program.main().code)
                    .map_err(|error| unwritable("write", &output, error))?;
            } else {
                build::executable(&program, &root.join("build"), &output)?;
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Expand {
            file,
            library,
            typed,
        } => {
            let file = file.map(|file| absolute(&file)).transpose()?;
            let start = file
                .as_deref()
                .and_then(Path::parent)
                .map(Path::to_path_buf)
                .unwrap_or(current);
            let (root, manifest) = find_manifest(&start)?;
            let session = session(root, manifest);
            let printed = match (&file, &library, typed) {
                (Some(file), _, true) => session.typed_file(file),
                (Some(file), _, false) => session
                    .expand_file(file)
                    .map(|expanded| kernel_terms(&expanded)),
                (None, Some(name), true) => session.typed_library(name),
                (None, Some(name), false) => session
                    .expand_library(name)
                    .map(|expanded| kernel_terms(&expanded)),
                (None, None, _) => {
                    return Err(Box::new(Diagnostic::error(
                        "missing-file",
                        "give a file or a library module",
                    )));
                }
            };
            keep_cache(&session);
            Ok(match printed {
                Ok(text) => {
                    emit(&format!("{text}\n"))?;
                    ExitCode::SUCCESS
                }
                Err(diagnostic) => report(appearance, &diagnostic),
            })
        }
    }
}

/// Formats one file: prints it, rewrites it when it changes, or reports whether it would.
fn format_one(
    appearance: &Appearance,
    session: &Session,
    file: &Path,
    action: FormatAction,
) -> Outcome<ExitCode> {
    let formatted = match session.format_file(file) {
        Ok(formatted) => formatted,
        Err(diagnostic) => return Ok(report(appearance, &diagnostic)),
    };
    let original = std::fs::read_to_string(file).map_err(|error| unreadable(file, error))?;
    match action {
        FormatAction::Print => emit(&formatted).map(|()| ExitCode::SUCCESS),
        FormatAction::Write if formatted != original => std::fs::write(file, formatted)
            .map(|()| ExitCode::SUCCESS)
            .map_err(|error| unwritable("write", file, error)),
        FormatAction::Write => Ok(ExitCode::SUCCESS),
        FormatAction::Check if formatted != original => Ok(report(
            appearance,
            &Diagnostic::error(
                "unformatted-file",
                format!("{} is not formatted", file.display()),
            )
            .with_hint("`mlisp format --write` rewrites it formatted"),
        )),
        FormatAction::Check => Ok(ExitCode::SUCCESS),
    }
}

/// Runs the command, and prints a failure of the tool itself, which ends it with its own exit
/// status.
fn main() -> ExitCode {
    let arguments = Arguments::parse();
    let appearance = Appearance::for_standard_error(arguments.diagnostics);
    execute(arguments.command, &appearance).unwrap_or_else(|failure| {
        appearance.print(&failure);
        ExitCode::from(TOOL_FAILURE)
    })
}
