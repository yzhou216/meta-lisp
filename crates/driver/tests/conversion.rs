// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Surface conversion and formatting of the programs under `tests/` at the root of the
//! repository, which milestone M4 of `doc/implementation.md` asks for.
//!
//! Every file that `mlisp` accepts is converted to the other surface, back, and to the other
//! surface again.  Each version of a program must compute the value that the original
//! computes, apart from the places in files that `Syntax.location` gives, which conversion may
//! change, or fail with the same error, the third conversion must give the text of the first,
//! so that the printers reach a fixed point, and every version must keep the comments of the
//! original, written with its own surface's marker.  A program in raw kernel forms has no
//! surface, so it goes through two such chains, one that starts in the standard surface and
//! one that starts in the Lisp surface.  A program is checked by value only when its main file
//! is accepted; the other files it holds are converted all the same.  A debug build does not run
//! the programs that would take its interpreter minutes, but converts them.
//!
//! A file that the printer refuses to convert is listed in `conversion/refusals.txt` with the
//! code of the refusal and its reason.  The test fails when a listed file converts, or when a
//! file that is not listed is refused, so the list only shrinks.
//!
//! Every file that `mlisp format` accepts formats to text that formats to itself.

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use meta_lisp_driver::{Manifest, PreludeChoice, STACK, Session, Sources, Surface, main_value};
use rayon::prelude::*;

/// Where every program's project lives in memory.
const PROJECT: &str = "/project";

/// Programs that only an optimized build runs, as `nix flake check` does, since the interpreter
/// of a debug build would take minutes over them.  A debug build converts them all the same.
const OPTIMIZED_ONLY: [&str; 1] = ["kernel/even-odd.mlisp"];

/// Source files held in memory, by their path relative to the project.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Files(BTreeMap<PathBuf, String>);

impl Sources for Files {
    fn read(&self, path: &Path) -> Option<String> {
        path.strip_prefix(PROJECT)
            .ok()
            .and_then(|relative| self.0.get(relative))
            .cloned()
    }
}

/// One program of the corpus: a file of a suite's directory, or a directory with a
/// `main.mlisp` and the modules it imports.
struct Program {
    /// Path of the program's directory under `tests/`, such as `kernel` or `macros/debug`
    directory: Vec<String>,
    files: Files,
    /// The file the program runs, relative to its directory
    main: PathBuf,
    /// The settings of the `mlisp.toml` in the program's directory
    manifest: Manifest,
}

impl Program {
    /// How the list of refusals names a file of the program: its path under `tests/`, with
    /// `/` between the parts on every system.
    fn file_name(&self, file: &Path) -> String {
        self.directory
            .iter()
            .cloned()
            .chain(
                file.components()
                    .map(|component| component.as_os_str().to_string_lossy().into_owned()),
            )
            .collect::<Vec<_>>()
            .join("/")
    }

    /// The surface the program is written in, or `None` for raw kernel forms.
    fn surface(&self) -> Option<Surface> {
        match self.manifest.prelude {
            PreludeChoice::Standard => Some(Surface::Standard),
            PreludeChoice::Lisp => Some(Surface::Lisp),
            PreludeChoice::None | PreludeChoice::Path(_) => None,
        }
    }

    /// The program's settings in a project whose prelude reads a surface.
    fn manifest_for(&self, surface: Surface) -> Manifest {
        Manifest {
            prelude: match surface {
                Surface::Standard => PreludeChoice::Standard,
                Surface::Lisp => PreludeChoice::Lisp,
            },
            ..self.manifest.clone()
        }
    }
}

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests")
}

fn entries(directory: &Path) -> Vec<PathBuf> {
    let listing = fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("{} cannot be read: {error}", directory.display()));
    let mut paths = listing
        .map(|entry| entry.expect("the directory can be listed").path())
        .collect::<Vec<_>>();
    paths.sort();
    paths
}

fn is_source(path: &Path) -> bool {
    path.extension()
        .is_some_and(|extension| extension == "mlisp")
}

fn last_part(path: &Path) -> String {
    path.file_name()
        .expect("a path under tests/ has a name")
        .to_string_lossy()
        .into_owned()
}

fn read(path: &Path) -> String {
    fs::read_to_string(path)
        .unwrap_or_else(|error| panic!("{} cannot be read: {error}", path.display()))
}

/// The settings of the `mlisp.toml` in a directory, or the defaults when it has none.
fn manifest_in(directory: &Path) -> Manifest {
    let path = directory.join("mlisp.toml");
    if path.is_file() {
        Manifest::parse(&read(&path))
            .unwrap_or_else(|diagnostic| panic!("{}: {}", path.display(), diagnostic.message))
    } else {
        Manifest::default()
    }
}

/// Every program of every suite, in the order of their paths.
fn programs() -> Vec<Program> {
    entries(&corpus())
        .into_iter()
        .filter(|path| path.is_dir())
        .flat_map(|suite| {
            let suite_name = last_part(&suite);
            entries(&suite).into_iter().filter_map(move |path| {
                if is_source(&path) {
                    Some(Program {
                        directory: vec![suite_name.clone()],
                        files: Files(BTreeMap::from([(
                            PathBuf::from(last_part(&path)),
                            read(&path),
                        )])),
                        main: PathBuf::from(last_part(&path)),
                        manifest: manifest_in(&suite),
                    })
                } else if path.join("main.mlisp").is_file() {
                    Some(Program {
                        directory: vec![suite_name.clone(), last_part(&path)],
                        files: Files(
                            entries(&path)
                                .into_iter()
                                .filter(|file| is_source(file))
                                .map(|file| (PathBuf::from(last_part(&file)), read(&file)))
                                .collect(),
                        ),
                        main: PathBuf::from("main.mlisp"),
                        manifest: manifest_in(&path),
                    })
                } else {
                    None
                }
            })
        })
        .collect()
}

/// What running a program gives: the value of `main`, or the code and message of the error
/// that stopped it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Observed {
    Value(String),
    Error { code: String, message: String },
}

/// A value with the line and column of each place in a file that it shows, such as
/// `main.mlisp:12:41`, left out.  Only `Syntax.location` gives such a place, and the macros
/// document lets conversion change it, since it looks at how the source is laid out.
fn without_places(value: &str) -> String {
    const EXTENSION: &str = ".mlisp:";
    let digits = |text: &str| {
        text.len()
            - text
                .trim_start_matches(|character: char| character.is_ascii_digit())
                .len()
    };
    value
        .split(EXTENSION)
        .enumerate()
        .fold(String::new(), |text, (index, piece)| {
            let line = digits(piece);
            let column = piece[line..]
                .strip_prefix(':')
                .map(digits)
                .filter(|column| line > 0 && *column > 0);
            match (index, column) {
                (0, _) => piece.to_owned(),
                (_, Some(column)) => {
                    format!("{text}{EXTENSION}_:_{}", &piece[line + 1 + column..])
                }
                (_, None) => format!("{text}{EXTENSION}{piece}"),
            }
        })
}

fn observed(session: &Session, main: &Path) -> Observed {
    match session.compile_file(main) {
        Ok(compiled) => Observed::Value(without_places(&main_value(&compiled.value).to_string())),
        Err(diagnostic) => Observed::Error {
            code: diagnostic.code.to_owned(),
            message: diagnostic.message,
        },
    }
}

/// The comments of a file, each without its marker and without spaces at the ends of its
/// lines, which the printers leave out.
fn comments_of(session: &Session, file: &Path) -> Result<Vec<String>, String> {
    let expanded = session
        .expand_file(file)
        .map_err(|diagnostic| diagnostic.message)?;
    meta_lisp_printer::comments(&expanded)
        .map(|comments| {
            comments
                .iter()
                .map(|body| {
                    body.lines()
                        .map(str::trim_end)
                        .collect::<Vec<_>>()
                        .join("\n")
                })
                .collect()
        })
        .map_err(|diagnostic| diagnostic.message)
}

/// What went wrong with a program.
#[derive(Debug, Default)]
struct Findings {
    /// Each refused file, by its name in the list of refusals, with the code of the refusal and
    /// its message
    refused: BTreeMap<String, (String, String)>,
    /// Everything else that went wrong, which no list excuses
    failures: Vec<String>,
}

impl Findings {
    fn failure(message: String) -> Self {
        Self {
            failures: vec![message],
            ..Self::default()
        }
    }

    fn joined(self, other: Self) -> Self {
        Self {
            refused: self.refused.into_iter().chain(other.refused).collect(),
            failures: self.failures.into_iter().chain(other.failures).collect(),
        }
    }
}

fn surface_name(surface: Option<Surface>) -> &'static str {
    match surface {
        Some(Surface::Standard) => "standard",
        Some(Surface::Lisp) => "Lisp",
        None => "kernel",
    }
}

fn other(surface: Surface) -> Surface {
    match surface {
        Surface::Standard => Surface::Lisp,
        Surface::Lisp => Surface::Standard,
    }
}

/// One version of a program: its files and the project that reads them.
struct Version {
    files: Files,
    manifest: Manifest,
    surface: Option<Surface>,
    /// Whether this is the program as written, rather than what the printers wrote
    original: bool,
}

impl Version {
    fn session(&self) -> Session<'_> {
        Session::new(PROJECT, self.manifest.clone(), &self.files)
    }

    /// The version in another surface, from every file that this version's project expands.
    /// A file that does not expand is left out when this is the original, and is a failure
    /// otherwise, since the printers wrote it.  When the printer refuses a file, the files
    /// of the program that it converts are refused as `unchecked`, since the program cannot
    /// be read in the other surface without the refused file.
    fn converted(&self, program: &Program, target: Surface) -> Result<Version, Findings> {
        let session = self.session();
        let outcomes = self
            .files
            .0
            .keys()
            .map(|file| {
                let name = program.file_name(file);
                match session.expand_file(file) {
                    Err(_) if self.original => Ok(None),
                    Err(diagnostic) => Err(Findings::failure(format!(
                        "{name} in the {} surface does not expand: {}\n{}",
                        surface_name(self.surface),
                        diagnostic.message,
                        self.files.0[file]
                    ))),
                    Ok(expanded) => match meta_lisp_printer::convert(&expanded, target) {
                        Ok(text) => Ok(Some((file.clone(), text))),
                        Err(diagnostic) => Err(Findings {
                            refused: BTreeMap::from([(
                                name,
                                (diagnostic.code.to_owned(), diagnostic.message),
                            )]),
                            failures: Vec::new(),
                        }),
                    },
                }
            })
            .collect::<Vec<_>>();
        let findings = outcomes
            .iter()
            .filter_map(|outcome| outcome.as_ref().err())
            .fold(Findings::default(), |gathered, findings| {
                gathered.joined(Findings {
                    refused: findings.refused.clone(),
                    failures: findings.failures.clone(),
                })
            });
        if findings.refused.is_empty() && findings.failures.is_empty() {
            return Ok(Version {
                files: Files(outcomes.into_iter().flatten().flatten().collect()),
                manifest: program.manifest_for(target),
                surface: Some(target),
                original: false,
            });
        }
        let refused = findings
            .refused
            .keys()
            .cloned()
            .collect::<Vec<_>>()
            .join(", ");
        let unchecked = outcomes
            .iter()
            .filter_map(|outcome| outcome.as_ref().ok().cloned().flatten())
            .map(|(file, _)| {
                (
                    program.file_name(&file),
                    (
                        "unchecked".to_owned(),
                        format!("converts, but its program cannot be read without {refused}"),
                    ),
                )
            })
            .collect::<BTreeMap<_, _>>();
        Err(findings.joined(Findings {
            refused: if refused.is_empty() {
                BTreeMap::new()
            } else {
                unchecked
            },
            failures: Vec::new(),
        }))
    }
}

/// The differences between what a version of a program shows and what the original shows:
/// the outcome of its main file, and the comments of each file.
fn compared(
    program: &Program,
    original: &Version,
    expected: Option<&Observed>,
    comments: &BTreeMap<PathBuf, Vec<String>>,
    version: &Version,
) -> Vec<String> {
    let session = version.session();
    let surface = surface_name(version.surface);
    let outcome = expected
        .filter(|_| version.files.0.contains_key(&program.main))
        .and_then(|expected| {
            let found = observed(&session, &program.main);
            (found != *expected).then(|| {
                format!(
                    "{} in the {surface} surface gives {found:?}, where the original gives \
                     {expected:?}\n{}",
                    program.file_name(&program.main),
                    version.files.0[&program.main]
                )
            })
        });
    let comment_differences = comments.iter().filter_map(|(file, expected)| {
        let found = comments_of(&session, file);
        (found.as_ref() != Ok(expected)).then(|| {
            format!(
                "{} in the {surface} surface has the comments {found:?}, where the {} original \
                 has {expected:?}\n{}",
                program.file_name(file),
                surface_name(original.surface),
                version.files.0[file]
            )
        })
    });
    outcome.into_iter().chain(comment_differences).collect()
}

/// One chain of conversions from the original: to `first`, to the other surface, and to
/// `first` again, which must give the text of the first conversion.  A program in kernel forms
/// is written without the fixities of a surface, so its first conversion writes every operator
/// as a function, and the chain goes on to the other surface once more, which must give the
/// text of the second conversion.
fn chain(program: &Program, original: &Version, first: Surface) -> Findings {
    let session = original.session();
    let runs = !(cfg!(debug_assertions)
        && OPTIMIZED_ONLY.contains(&program.file_name(&program.main).as_str()));
    let main_accepted = session.expand_file(&program.main).is_ok();
    let expected = (runs && main_accepted).then(|| observed(&session, &program.main));
    let comments = original
        .files
        .0
        .keys()
        .filter_map(|file| {
            comments_of(&session, file)
                .ok()
                .map(|comments| (file.clone(), comments))
        })
        .collect::<BTreeMap<_, _>>();
    let unchanged = |earlier: &Version, later: &Version, surface: Surface| {
        earlier
            .files
            .0
            .iter()
            .filter(|(file, text)| later.files.0.get(*file) != Some(*text))
            .map(|(file, text)| {
                format!(
                    "{} converted to the {} surface and back does not convert to the same \
                     text:\n{text}\nand then\n{}",
                    program.file_name(file),
                    surface_name(Some(surface)),
                    later.files.0.get(file).cloned().unwrap_or_default()
                )
            })
            .collect::<Vec<_>>()
    };
    let steps = || -> Result<Vec<String>, Findings> {
        let there = original.converted(program, first)?;
        let back = there.converted(program, other(first))?;
        let again = back.converted(program, first)?;
        let fixed_point = match original.surface {
            Some(_) => unchanged(&there, &again, first),
            None => unchanged(
                &back,
                &again.converted(program, other(first))?,
                other(first),
            ),
        };
        Ok(
            compared(program, original, expected.as_ref(), &comments, &there)
                .into_iter()
                .chain(compared(
                    program,
                    original,
                    expected.as_ref(),
                    &comments,
                    &back,
                ))
                .chain(fixed_point)
                .collect(),
        )
    };
    match steps() {
        Ok(failures) => Findings {
            failures,
            ..Findings::default()
        },
        Err(findings) => findings,
    }
}

/// Every chain of conversions of a program: from its surface to the other and back, or both
/// ways for a program in kernel forms.
fn checked(program: &Program) -> Findings {
    let original = Version {
        files: program.files.clone(),
        manifest: program.manifest.clone(),
        surface: program.surface(),
        original: true,
    };
    let firsts = match program.surface() {
        Some(surface) => vec![other(surface)],
        None => vec![Surface::Standard, Surface::Lisp],
    };
    firsts
        .into_par_iter()
        .map(|first| chain(program, &original, first))
        .reduce(Findings::default, Findings::joined)
}

/// The expected refusals by file name, each with the code of its refusal.  Each line names a
/// file by its path under `tests/`, gives the code, and gives the reason.
fn expected_refusals(text: &str) -> Result<BTreeMap<String, String>, String> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let mut words = line.split_whitespace();
            match (words.next(), words.next(), words.next()) {
                (Some(file), Some(code), Some(_)) => Ok((file.to_owned(), code.to_owned())),
                _ => Err(format!(
                    "the refusal `{line}` is not a file, the code of the refusal, and a reason"
                )),
            }
        })
        .collect()
}

/// A pool of threads with the stack that `mlisp` gives the compiler, since some programs nest
/// deeply.
fn pool() -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new()
        .stack_size(STACK)
        .build()
        .expect("the threads start")
}

#[test]
fn every_program_converts_to_the_other_surface_and_back() {
    let programs = programs();
    let findings = pool().install(|| {
        programs
            .par_iter()
            .map(checked)
            .reduce(Findings::default, Findings::joined)
    });
    let listed = expected_refusals(&read(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/conversion/refusals.txt"),
    ))
    .unwrap_or_else(|problem| panic!("{problem}"));
    let unexpected = findings
        .refused
        .iter()
        .filter(|(file, (code, _))| listed.get(*file) != Some(code))
        .map(|(file, (code, message))| {
            format!("{file} is refused with `{code}`, which the list does not name: {message}")
        });
    let converting = listed
        .iter()
        .filter(|(file, _)| !findings.refused.contains_key(*file))
        .map(|(file, _)| format!("{file} converts now; remove it from the list of refusals"));
    let problems = findings
        .failures
        .into_iter()
        .chain(unexpected)
        .chain(converting)
        .collect::<Vec<_>>();
    assert!(problems.is_empty(), "{}", problems.join("\n\n"));
}

/// The problems with formatting one file: that the formatted text does not format to itself.
/// A file that the formatter refuses, as it does a program in kernel forms or one that does not
/// read, is no problem.
fn format_problems(program: &Program, file: &Path) -> Option<String> {
    let session = Session::new(PROJECT, program.manifest.clone(), &program.files);
    let once = session.format_file(file).ok()?;
    let files = Files(
        program
            .files
            .0
            .iter()
            .map(|(path, text)| {
                (
                    path.clone(),
                    if path == file {
                        once.clone()
                    } else {
                        text.clone()
                    },
                )
            })
            .collect(),
    );
    let twice = Session::new(PROJECT, program.manifest.clone(), &files).format_file(file);
    match twice {
        Ok(twice) if twice == once => None,
        Ok(twice) => Some(format!(
            "{} formats to\n{once}\nwhich formats to\n{twice}",
            program.file_name(file)
        )),
        Err(diagnostic) => Some(format!(
            "{} formats to\n{once}\nwhich the formatter refuses: {}",
            program.file_name(file),
            diagnostic.message
        )),
    }
}

#[test]
fn formatting_every_program_is_idempotent() {
    let programs = programs();
    let problems = pool().install(|| {
        programs
            .par_iter()
            .flat_map(|program| {
                program
                    .files
                    .0
                    .keys()
                    .filter_map(|file| format_problems(program, file))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    });
    assert!(problems.is_empty(), "{}", problems.join("\n\n"));
}
