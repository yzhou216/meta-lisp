// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The code examples of the design documents, compiled and run in memory.
//!
//! Every `haskell` and `scheme` block of `doc/*.md` is an example.  A `haskell` block is read
//! with the standard prelude and a `scheme` block with the Lisp prelude, and a block whose first
//! form starts with `(%` is a kernel-only program.  Each document is a project of its own, so a
//! block saved as a file with the `file` directive can be imported by the blocks after it.  A
//! block must compile, and must be formatted as `mlisp format` writes it.  When a `text` block
//! right after it shows `$ mlisp run` and the output, or a diagnostic, the block must print that
//! output or fail with that code.
//!
//! HTML comments of the form `<!-- example: directive -->` just before a block change what is
//! checked, as the section on testing in `doc/implementation.md` describes.  An example that
//! needs something the compiler does not implement yet is listed in
//! `tests/documentation/known-failures.txt`, and the test fails when such an example starts to
//! pass, so the list only shrinks.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use imbl::OrdMap;
use meta_lisp_driver::{Manifest, PreludeChoice, Session, Sources, main_value};
use pulldown_cmark::{CodeBlockKind, Event, Parser, Tag, TagEnd};
use rayon::prelude::*;

/// Where every example's project lives in memory.
const PROJECT: &str = "/project";

/// The file an example is compiled as when it does not name one.
const MAIN: &str = "main.mlisp";

/// Source files held in memory.
struct Memory(OrdMap<PathBuf, String>);

impl Sources for Memory {
    fn read(&self, path: &Path) -> Option<String> {
        path.strip_prefix(PROJECT)
            .ok()
            .and_then(|relative| self.0.get(relative))
            .cloned()
    }
}

/// The surface a block is written in, by its language tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Language {
    Standard,
    Lisp,
}

impl Language {
    fn from_tag(tag: &str) -> Option<Self> {
        match tag {
            "haskell" => Some(Self::Standard),
            "scheme" => Some(Self::Lisp),
            _ => None,
        }
    }
}

/// What an HTML comment before a block asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Directive {
    /// The block is a fragment, such as a grammar shape or a signature alone
    Skip,
    /// The block adds to the program of an earlier example in the same document: the one
    /// before it, or the one named by its section's anchor and position, as in
    /// `continues algebraic-data-types:1`
    Continues(Option<String>),
    /// The block's layout is not the formatter's, on purpose
    Unformatted,
    /// The block is saved as this file of the document's project and compiled as it
    File(String),
    /// The block is read with this prelude instead of its language's
    Prelude(PreludeChoice),
    /// The block must fail with this code
    Error(String),
    /// The block must compile with a warning of this code
    Warning(String),
    /// The block's `main` must print this
    Value(String),
}

impl Directive {
    fn parse(text: &str) -> Result<Self, String> {
        let (word, argument) = text
            .split_once(' ')
            .map_or((text, ""), |(word, argument)| (word, argument.trim()));
        match (word, argument) {
            ("skip", "") => Ok(Self::Skip),
            ("continues", "") => Ok(Self::Continues(None)),
            ("continues", example) => Ok(Self::Continues(Some(example.to_owned()))),
            ("unformatted", "") => Ok(Self::Unformatted),
            ("file", path) if !path.is_empty() => Ok(Self::File(path.to_owned())),
            ("prelude", "standard") => Ok(Self::Prelude(PreludeChoice::Standard)),
            ("prelude", "lisp") => Ok(Self::Prelude(PreludeChoice::Lisp)),
            ("prelude", "none") => Ok(Self::Prelude(PreludeChoice::None)),
            ("prelude", path) if path.ends_with(".mlisp") => {
                Ok(Self::Prelude(PreludeChoice::Path(PathBuf::from(path))))
            }
            ("error", code) if !code.is_empty() => Ok(Self::Error(code.to_owned())),
            ("warning", code) if !code.is_empty() => Ok(Self::Warning(code.to_owned())),
            ("value", value) if !value.is_empty() => Ok(Self::Value(value.to_owned())),
            _ => Err(format!("`<!-- example: {text} -->` is not a directive")),
        }
    }
}

/// The directives in an HTML block, one per `<!-- example: ... -->` comment.
fn directives(html: &str) -> Vec<Result<Directive, String>> {
    html.split("<!--")
        .skip(1)
        .filter_map(|comment| comment.split_once("-->"))
        .filter_map(|(inside, _)| inside.trim().strip_prefix("example:"))
        .map(|text| Directive::parse(text.trim()))
        .collect()
}

/// What a block must do when it is compiled.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Expectation {
    Compiles,
    Fails(String),
    Warns(String),
    Prints(String),
}

/// What a `text` block shows of the block before it: the output of `mlisp run`, or a diagnostic
/// whose first line is its code.
fn shown_expectation(text: &str) -> Option<Expectation> {
    let lines: Vec<&str> = text.lines().collect();
    let is_code =
        |line: &str| !line.is_empty() && line.chars().all(|c| c.is_ascii_lowercase() || c == '-');
    match lines.as_slice() {
        [command, output @ ..] if command.starts_with("$ mlisp run") => {
            Some(Expectation::Prints(output.join("\n").trim_end().to_owned()))
        }
        [code, "", message, ..] if is_code(code) && message.starts_with("  error:") => {
            Some(Expectation::Fails((*code).to_owned()))
        }
        [code, "", message, ..] if is_code(code) && message.starts_with("  warning:") => {
            Some(Expectation::Warns((*code).to_owned()))
        }
        _ => None,
    }
}

/// A code block of a document, as written.
#[derive(Debug)]
struct Block {
    /// The example's name in failure reports and in the list of known failures, such as
    /// `types.md#lazy:2`: the document, the section's anchor and the block's position among
    /// the section's examples
    name: String,
    /// The document and line of the opening fence
    location: String,
    language: Language,
    text: String,
    directives: Vec<Directive>,
    /// What a `text` block right after this one shows
    shown: Option<Expectation>,
}

/// The anchor that a heading's text gets on GitHub.
fn anchor(heading: &str) -> String {
    heading
        .to_lowercase()
        .chars()
        .filter(|c| c.is_alphanumeric() || matches!(c, ' ' | '-' | '_'))
        .map(|c| if c == ' ' { '-' } else { c })
        .collect()
}

/// Where a parser is in a document: in which section, inside which element, and what it has
/// seen that the next block needs.
#[derive(Default)]
struct Reading {
    document: String,
    section: String,
    /// How many sections so far had each anchor, which tells repeated anchors apart
    anchors: OrdMap<String, usize>,
    /// Examples so far in the section
    examples_in_section: usize,
    /// Directives waiting for the next block
    pending: Vec<Result<Directive, String>>,
    /// The text of the heading or code block being read
    open: Option<Open>,
    /// Whether the element just finished was an example, whose output a `text` block may show
    after_example: bool,
    blocks: Vec<Block>,
    problems: Vec<String>,
}

/// An element whose text is being collected.
enum Open {
    Heading(String),
    Code {
        tag: String,
        line: usize,
        text: String,
    },
}

impl Reading {
    fn with_problem(self, line: usize, problem: &str) -> Self {
        let problem = format!("doc/{}:{line}: {problem}", self.document);
        Self {
            problems: self.problems.into_iter().chain([problem]).collect(),
            ..self
        }
    }

    /// The reading after one event of the parser, which starts on `line`.
    fn step(self, event: Event, line: usize) -> Self {
        let reading = match &event {
            Event::Start(Tag::CodeBlock(_) | Tag::HtmlBlock) | Event::Html(_) | Event::End(_) => {
                self
            }
            Event::Start(_) if !self.pending.is_empty() => Self {
                pending: Vec::new(),
                ..self
            }
            .with_problem(
                line,
                "a directive comes before something that is not a block",
            ),
            _ => self,
        };
        match event {
            Event::Start(Tag::Heading { .. }) => Self {
                open: Some(Open::Heading(String::new())),
                after_example: false,
                ..reading
            },
            Event::Start(Tag::CodeBlock(kind)) => reading.start_code(kind, line),
            Event::Start(_) => Self {
                after_example: false,
                ..reading
            },
            Event::Text(text) | Event::Code(text) => Self {
                open: reading.open.map(|open| match open {
                    Open::Heading(heading) => Open::Heading(heading + &text),
                    Open::Code {
                        tag,
                        line,
                        text: code,
                    } => Open::Code {
                        tag,
                        line,
                        text: code + &text,
                    },
                }),
                ..reading
            },
            Event::Html(html) => Self {
                pending: reading
                    .pending
                    .into_iter()
                    .chain(directives(&html))
                    .collect(),
                ..reading
            },
            Event::End(TagEnd::Heading(_)) => match reading.open {
                Some(Open::Heading(heading)) => Self {
                    open: None,
                    ..reading
                }
                .start_section(&heading),
                _ => reading,
            },
            Event::End(TagEnd::CodeBlock) => match reading.open {
                Some(Open::Code { tag, line, text }) => Self {
                    open: None,
                    ..reading
                }
                .finish_code(&tag, line, text),
                _ => reading,
            },
            _ => reading,
        }
    }

    fn start_section(self, heading: &str) -> Self {
        let base = anchor(heading);
        let seen = self.anchors.get(&base).copied().unwrap_or(0);
        let section = match seen {
            0 => base.clone(),
            _ => format!("{base}-{seen}"),
        };
        Self {
            anchors: self.anchors.update(base, seen + 1),
            section,
            examples_in_section: 0,
            ..self
        }
    }

    fn start_code(self, kind: CodeBlockKind, line: usize) -> Self {
        let tag = match kind {
            CodeBlockKind::Fenced(info) => info.split_whitespace().next().unwrap_or("").to_owned(),
            CodeBlockKind::Indented => String::new(),
        };
        let reading = if Language::from_tag(&tag).is_none() && !self.pending.is_empty() {
            Self {
                pending: Vec::new(),
                ..self
            }
            .with_problem(
                line,
                "a directive comes before a block that is not an example",
            )
        } else {
            self
        };
        Self {
            open: Some(Open::Code {
                tag,
                line,
                text: String::new(),
            }),
            ..reading
        }
    }

    fn finish_code(self, tag: &str, line: usize, text: String) -> Self {
        match Language::from_tag(tag) {
            Some(language) => {
                let index = self.examples_in_section + 1;
                let (directives, problems): (Vec<_>, Vec<_>) =
                    self.pending.into_iter().partition(Result::is_ok);
                let block = Block {
                    name: format!("{}#{}:{index}", self.document, self.section),
                    location: format!("doc/{}:{line}", self.document),
                    language,
                    text,
                    directives: directives.into_iter().filter_map(Result::ok).collect(),
                    shown: None,
                };
                let reading = Self {
                    examples_in_section: index,
                    pending: Vec::new(),
                    after_example: true,
                    blocks: self.blocks.into_iter().chain([block]).collect(),
                    ..self
                };
                problems
                    .into_iter()
                    .filter_map(Result::err)
                    .fold(reading, |reading, problem| {
                        reading.with_problem(line, &problem)
                    })
            }
            None => {
                let shown = (self.after_example && tag == "text")
                    .then(|| shown_expectation(&text))
                    .flatten();
                let count = self.blocks.len();
                let blocks = self
                    .blocks
                    .into_iter()
                    .enumerate()
                    .map(|(index, block)| match &shown {
                        Some(shown) if index + 1 == count => Block {
                            shown: Some(shown.clone()),
                            ..block
                        },
                        _ => block,
                    })
                    .collect();
                Self {
                    blocks,
                    after_example: false,
                    ..self
                }
            }
        }
    }
}

/// Reads a document's examples, or the problems with its directives.
fn read_document(document: &str, markdown: &str) -> (Vec<Block>, Vec<String>) {
    let line_of = |offset: usize| markdown[..offset].matches('\n').count() + 1;
    let start = Reading {
        document: document.to_owned(),
        ..Reading::default()
    };
    let finished = Parser::new(markdown)
        .into_offset_iter()
        .fold(start, |reading, (event, range)| {
            reading.step(event, line_of(range.start))
        });
    let finished = if finished.pending.is_empty() {
        finished
    } else {
        let end = line_of(markdown.len());
        finished.with_problem(end, "a directive at the end comes before no block")
    };
    (finished.blocks, finished.problems)
}

/// One example ready to check: a project in memory and the file to compile in it.
#[derive(Debug)]
struct Example {
    name: String,
    location: String,
    prelude: PreludeChoice,
    files: OrdMap<PathBuf, String>,
    path: PathBuf,
    /// The program the example compiles, which formatting must leave alone
    program: String,
    expectation: Expectation,
    format: FormatCheck,
}

/// How an example is compared with what `mlisp format` writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FormatCheck {
    /// Not at all, as for a kernel-only program, which has no surface to format in
    None,
    /// Character for character, as for the standard surface
    Exact,
    /// With every run of white space taken as one space.  The Lisp printer writes each
    /// top-level form on one line, while the documents break long forms the way Lisp code is
    /// usually laid out, so only the tokens and their order are compared.
    Tokens,
}

impl FormatCheck {
    fn agrees(self, written: &str, formatted: &str) -> bool {
        let tokens = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
        match self {
            Self::None => true,
            Self::Exact => written.trim_end() == formatted.trim_end(),
            Self::Tokens => tokens(written) == tokens(formatted),
        }
    }
}

/// What a block that continues an example builds on.
#[derive(Clone)]
struct Continued {
    program: String,
    path: PathBuf,
    language: Language,
}

/// What the examples of a document so far leave for the next: the project's files, and the
/// program of every example so far, which a block that continues one adds to.
#[derive(Default)]
struct Project {
    document: String,
    files: OrdMap<PathBuf, String>,
    /// Programs of the examples so far by name, such as `types.md#lazy:2`
    programs: OrdMap<String, Continued>,
    last: Option<String>,
    /// The examples so far, `None` for a skipped block
    examples: Vec<Option<Example>>,
    problems: Vec<String>,
}

impl Project {
    fn with_problem(self, location: &str, problem: &str) -> Self {
        let problem = format!("{location}: {problem}");
        Self {
            problems: self.problems.into_iter().chain([problem]).collect(),
            ..self
        }
    }

    /// The program that a block continues, if it continues one.
    fn continued(&self, block: &Block) -> Result<Option<Continued>, &'static str> {
        let continues = block
            .directives
            .iter()
            .find_map(|directive| match directive {
                Directive::Continues(example) => Some(example),
                _ => None,
            });
        let Some(named) = continues else {
            return Ok(None);
        };
        let name = named
            .as_ref()
            .map(|example| format!("{}#{example}", self.document))
            .or_else(|| self.last.clone());
        match name.and_then(|name| self.programs.get(&name).cloned()) {
            Some(continued) if continued.language == block.language => Ok(Some(continued)),
            Some(_) => Err("it continues a block of another surface"),
            None => Err("it continues no example before it"),
        }
    }

    /// The project with one more block of its document.
    fn add(self, block: Block) -> Self {
        let continued = match self.continued(&block) {
            Ok(continued) => continued,
            Err(problem) => return self.with_problem(&block.location, problem),
        };
        let has = |directive: &Directive| block.directives.contains(directive);
        let named = block
            .directives
            .iter()
            .find_map(|directive| match directive {
                Directive::File(path) => Some(PathBuf::from(path)),
                _ => None,
            });
        let (program, path) = match continued {
            Some(continued) => (
                format!("{}\n{}", continued.program, block.text),
                named.unwrap_or(continued.path),
            ),
            None => (
                block.text.clone(),
                named.unwrap_or_else(|| PathBuf::from(MAIN)),
            ),
        };
        let prelude = block
            .directives
            .iter()
            .find_map(|directive| match directive {
                Directive::Prelude(prelude) => Some(prelude.clone()),
                _ => None,
            })
            .unwrap_or_else(|| prelude_for(block.language, &program));
        let expectation = block
            .directives
            .iter()
            .find_map(|directive| match directive {
                Directive::Error(code) => Some(Expectation::Fails(code.clone())),
                Directive::Warning(code) => Some(Expectation::Warns(code.clone())),
                Directive::Value(value) => Some(Expectation::Prints(value.clone())),
                _ => None,
            })
            .or(block.shown.clone())
            .unwrap_or(Expectation::Compiles);
        let files = self.files.update(path.clone(), program.clone());
        let example = (!has(&Directive::Skip)).then(|| Example {
            name: block.name.clone(),
            location: block.location.clone(),
            format: match (block.language, &prelude, &expectation) {
                _ if has(&Directive::Unformatted) => FormatCheck::None,
                (_, _, Expectation::Fails(_)) => FormatCheck::None,
                (_, PreludeChoice::None | PreludeChoice::Path(_), _) => FormatCheck::None,
                (Language::Standard, _, _) => FormatCheck::Exact,
                (Language::Lisp, _, _) => FormatCheck::Tokens,
            },
            prelude,
            files: files.clone(),
            path: path.clone(),
            program: program.clone(),
            expectation,
        });
        let continued = Continued {
            program,
            path: path.clone(),
            language: block.language,
        };
        Self {
            // A file stays in the project for the examples after it; a main program does not
            files: if path == Path::new(MAIN) {
                self.files
            } else {
                files
            },
            programs: self.programs.update(block.name.clone(), continued),
            last: Some(block.name),
            examples: self.examples.into_iter().chain([example]).collect(),
            ..self
        }
    }
}

/// The prelude a program is read with: its language's, unless its first form is a raw kernel
/// form.
fn prelude_for(language: Language, program: &str) -> PreludeChoice {
    let first_form = program
        .lines()
        .map(str::trim_start)
        .find(|line| !line.is_empty() && !line.starts_with(';') && !line.starts_with("--"));
    match (language, first_form) {
        (_, Some(form)) if form.starts_with("(%") => PreludeChoice::None,
        (Language::Standard, _) => PreludeChoice::Standard,
        (Language::Lisp, _) => PreludeChoice::Lisp,
    }
}

/// The examples of a document's blocks, `None` for a skipped block, and the problems with
/// their directives.
fn examples(document: &str, blocks: Vec<Block>) -> (Vec<Option<Example>>, Vec<String>) {
    let start = Project {
        document: document.to_owned(),
        ..Project::default()
    };
    let project = blocks.into_iter().fold(start, Project::add);
    (project.examples, project.problems)
}

/// How an example went.
enum Verdict {
    Passed,
    /// It does not compile or does not do what the document shows, for this reason
    Failed(String),
    /// It works, but is not formatted; this is what `mlisp format` writes, or why it fails
    Unformatted(String),
}

fn check(example: &Example) -> Verdict {
    let memory = Memory(example.files.clone());
    let manifest = Manifest {
        prelude: example.prelude.clone(),
        ..Manifest::default()
    };
    let session = Session::new(PROJECT, manifest, &memory);
    let compiled = session.compile_file(&example.path);
    let warnings = session.warnings();
    let failure = match (&example.expectation, compiled) {
        (Expectation::Fails(code), Err(diagnostic)) if diagnostic.code == code => None,
        (Expectation::Fails(code), Err(diagnostic)) => Some(format!(
            "should fail with `{code}`, but fails with `{}`: {}",
            diagnostic.code, diagnostic.message
        )),
        (Expectation::Fails(code), Ok(_)) => {
            Some(format!("should fail with `{code}`, but compiles"))
        }
        (_, Err(diagnostic)) => Some(format!("{}: {}", diagnostic.code, diagnostic.message)),
        (Expectation::Warns(code), Ok(_)) => (!warnings.iter().any(|warning| warning.code == code))
            .then(|| format!("should warn with `{code}`, but does not")),
        (Expectation::Prints(expected), Ok(compiled)) => {
            let printed = main_value(&compiled.value).to_string();
            (printed != *expected).then(|| format!("prints `{printed}` instead of `{expected}`"))
        }
        (Expectation::Compiles, Ok(_)) => None,
    };
    let unexpected_warning = warnings
        .iter()
        .find(|warning| {
            !matches!(&example.expectation, Expectation::Warns(code) if code == warning.code)
        })
        .map(|warning| format!("warns with `{}`: {}", warning.code, warning.message));
    match failure.or(unexpected_warning) {
        Some(failure) => Verdict::Failed(failure),
        None if example.format == FormatCheck::None => Verdict::Passed,
        None => match session.format_file(&example.path) {
            Ok(text) if example.format.agrees(&example.program, &text) => Verdict::Passed,
            Ok(text) => Verdict::Unformatted(text),
            Err(diagnostic) => Verdict::Unformatted(format!(
                "(formatting fails with `{}`: {})",
                diagnostic.code, diagnostic.message
            )),
        },
    }
}

/// How a known failure fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Failure {
    /// The example does not compile or does not do what the document shows
    Fails,
    /// The example works, but `mlisp format` writes it differently or refuses it
    Unformatted,
}

/// The known failures by example name.  Each line names an example, says how it fails, and
/// gives the reason, as in `types.md#lazy:2 fails a constructor field cannot be lazy`.
fn known_failures(text: &str) -> Result<BTreeMap<String, Failure>, String> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let mut words = line.split_whitespace();
            match (words.next(), words.next(), words.next()) {
                (Some(name), Some("fails"), Some(_)) => Ok((name.to_owned(), Failure::Fails)),
                (Some(name), Some("unformatted"), Some(_)) => {
                    Ok((name.to_owned(), Failure::Unformatted))
                }
                _ => Err(format!(
                    "the known failure `{line}` is not a name, `fails` or `unformatted`, and a reason"
                )),
            }
        })
        .collect()
}

fn documentation_directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../doc")
}

#[test]
fn the_examples_in_the_documents_compile_and_print_what_they_show() {
    let directory = documentation_directory();
    let documents: BTreeSet<PathBuf> = fs::read_dir(&directory)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()))
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "md"))
        .collect();
    let (examples, problems): (Vec<Option<Example>>, Vec<String>) = documents
        .iter()
        .map(|path| {
            let document = path.file_name().unwrap_or_default().to_string_lossy();
            let markdown = fs::read_to_string(path)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
            let (blocks, reading_problems) = read_document(&document, &markdown);
            let (examples, project_problems) = examples(&document, blocks);
            (
                examples,
                reading_problems
                    .into_iter()
                    .chain(project_problems)
                    .collect::<Vec<_>>(),
            )
        })
        .fold(
            (Vec::new(), Vec::new()),
            |(examples, problems), (more, found)| {
                (
                    examples.into_iter().chain(more).collect(),
                    problems.into_iter().chain(found).collect(),
                )
            },
        );
    let skipped = examples.iter().filter(|example| example.is_none()).count();
    let examples: Vec<Example> = examples.into_iter().flatten().collect();
    let known_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/documentation/known-failures.txt");
    let known = fs::read_to_string(&known_path)
        .map_err(|error| format!("cannot read {}: {error}", known_path.display()))
        .and_then(|text| known_failures(&text))
        .unwrap_or_else(|problem| panic!("{problem}"));
    let names: BTreeSet<&str> = examples
        .iter()
        .map(|example| example.name.as_str())
        .collect();
    let results: Vec<(&Example, Verdict)> = examples
        .par_iter()
        .map(|example| (example, check(example)))
        .collect();
    let failures = results.iter().filter_map(|(example, verdict)| {
        let place = format!("{} ({})", example.location, example.name);
        match (verdict, known.get(&example.name)) {
            (Verdict::Passed, Some(_)) => Some(format!(
                "{place} passes, but is listed as a known failure; remove it from the list"
            )),
            (Verdict::Passed, None)
            | (Verdict::Failed(_), Some(Failure::Fails))
            | (Verdict::Unformatted(_), Some(Failure::Unformatted)) => None,
            (Verdict::Unformatted(_), Some(Failure::Fails)) => Some(format!(
                "{place} now does what the document shows, but is not formatted; list it as \
                 unformatted or format it"
            )),
            (Verdict::Failed(failure), _) => Some(format!("{place}: {failure}")),
            (Verdict::Unformatted(formatted), None) => Some(format!(
                "{place} is not formatted; mlisp format writes:\n{formatted}"
            )),
        }
    });
    let stale = known
        .keys()
        .filter(|name| !names.contains(name.as_str()))
        .map(|name| format!("the known failure {name} names no example"));
    let errors: Vec<String> = problems.into_iter().chain(failures).chain(stale).collect();
    println!(
        "{} examples run, {} of them known failures, and {skipped} skipped",
        examples.len(),
        known.len()
    );
    assert!(errors.is_empty(), "{}", errors.join("\n\n"));
}
