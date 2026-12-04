// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Milestone M0 asks that every file under `tests/` reads losslessly, and that what
//! `mlisp expand` prints reads back to the same kernel terms.  Each file that expands is checked
//! both ways.  The tokens and comments that the lexer finds in each stretch of its text that
//! the reader read, with the token rules of that stretch, must give the stretch back, as
//! [`meta_lisp_reader::check_lossless`] checks, and so must those of the text between
//! stretches.  What `mlisp expand` prints for it is then read again as a module
//! that starts in the kernel's scope, as a module of a project whose prelude is `"none"` does,
//! at the file's own place, so that its imports find the same modules.  The text is one line,
//! an expression, so the module that reads it is a block that binds nothing around that
//! expression, which must print as the text does.

use std::collections::BTreeSet;

use meta_lisp_kernel::Expression;
use meta_lisp_reader::{check_lossless, comments, tokens};

use super::*;

/// A macro definition prints as its `%macro` step, the form as it was written, and then as the
/// hidden function that runs the macro, `%macro:name`.  The form can hold its body on lines of
/// its own as `(%block at n)`, which nothing reads, and parentheses around one item that the
/// reader drops, and reading the step again defines the hidden function a second time.
const MACRO_STEP: &str = "a macro definition prints as the form it was written with";

/// An `%open` step prints the form as it was written, with the standard surface's `import` or
/// a module of the prelude such as `Float`, which the kernel's starting scope does not bind.
const OPEN_STEP: &str = "an open prints with names that only the prelude binds";

/// The files whose expansion does not read back to the same kernel terms, by their path under
/// `tests/`, with the reason.  The test fails when one of them reads back, so the list only
/// shrinks.
const UNREADABLE: [(&str, &str); 13] = [
    ("macros/debug/debugging.mlisp", MACRO_STEP),
    ("macros/debug/main.mlisp", OPEN_STEP),
    ("macros/features/forms.mlisp", MACRO_STEP),
    ("macros/features/main.mlisp", OPEN_STEP),
    ("macros/hygiene/logic.mlisp", MACRO_STEP),
    ("macros/hygiene/main.mlisp", OPEN_STEP),
    ("macros/lisp-quotes/main.mlisp", OPEN_STEP),
    ("macros/lisp-quotes/quoting.mlisp", MACRO_STEP),
    ("macros/runaway/loops.mlisp", MACRO_STEP),
    ("macros/runaway-steps/spinning.mlisp", MACRO_STEP),
    ("modules/fixity-conflict/main.mlisp", OPEN_STEP),
    ("modules/hidden-helper/main.mlisp", OPEN_STEP),
    ("modules/local-open.mlisp", OPEN_STEP),
];

/// Every source file under a directory and the directories in it, in a stable order.
fn source_files(directory: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("{} cannot be read: {error}", directory.display()))
        .map(|entry| entry.expect("the directory can be listed").path())
        .collect::<BTreeSet<_>>();
    entries
        .into_iter()
        .flat_map(|path| {
            if path.is_dir() {
                source_files(&path)
            } else if path
                .extension()
                .is_some_and(|extension| extension == "mlisp")
            {
                vec![path]
            } else {
                Vec::new()
            }
        })
        .collect()
}

/// A file's path under `tests/`.
fn in_corpus(file: &Path) -> PathBuf {
    file.strip_prefix(corpus()).unwrap_or(file).to_path_buf()
}

/// What checking one file found.
enum Checked {
    /// The file does not expand, as the programs that show an error in reading or expansion do
    /// not
    Unexpanded,
    /// Whether the file reads losslessly, and whether its expansion reads back
    Expanded {
        lossless: Result<(), String>,
        read_back: Result<(), String>,
    },
}

fn check(file: &Path) -> Checked {
    let (root, manifest) = project_of(file);
    let session = Session::new(root, manifest, &Repository);
    match session.expand_file(file) {
        Err(_) => Checked::Unexpanded,
        Ok(expanded) => Checked::Expanded {
            lossless: lossless(&expanded),
            read_back: read_back(&session, file, &expanded),
        },
    }
}

/// Checks that a module's text reads losslessly.  Each stretch that the reader read must give
/// its text back from the tokens and comments that the lexer finds in it with the stretch's
/// token rules.  The text between stretches is read as the language server reads it, with the
/// rules of the stretch after it, or with those of the last stretch at the end of the file.
/// Such text is a line of nothing but a comment, which the reader skips while it looks for the
/// next line, or the lines indented under a line whose rule reads them with the line, which
/// the expander does not record as stretches of their own.
fn lossless(module: &ExpandedModule) -> Result<(), String> {
    let source = &module.source;
    let text = source.text();
    let stretches = {
        let mut stretches = module
            .readings
            .iter()
            .filter(|reading| reading.span.source().path() == source.path())
            .map(|reading| {
                (
                    reading.span.start(),
                    reading.span.end(),
                    &reading.notation.tokens,
                )
            })
            .collect::<Vec<_>>();
        stretches.sort_by_key(|(start, end, _)| (*start, *end));
        stretches
    };
    let gaps = stretches
        .iter()
        .scan(0, |covered, (start, end, rules)| {
            let gap = (*covered < *start).then_some((*covered, *start, *rules));
            *covered = (*covered).max(*end);
            Some(gap)
        })
        .flatten()
        .collect::<Vec<_>>();
    let covered = stretches.iter().map(|(_, end, _)| *end).max().unwrap_or(0);
    let last = stretches
        .last()
        .map_or(&module.notation.tokens, |(_, _, rules)| *rules);
    stretches
        .iter()
        .copied()
        .chain(gaps)
        .chain((covered < text.len()).then_some((covered, text.len(), last)))
        .try_for_each(|(start, end, rules)| {
            let (found, written) = tokens(source, start, end, rules)
                .and_then(|found| {
                    comments(source, start, end, rules).map(|written| (found, written))
                })
                .map_err(|diagnostic| diagnostic.render())?;
            check_lossless(text, start..end, rules, &found, &written)
                .map_err(|problem| format!("{start}..{end}: {problem}"))
        })
}

/// Reads what `mlisp expand` prints for a module back, as a module that starts in the kernel's
/// scope at the file's place, and compares the expression it holds with the module.
fn read_back(session: &Session, file: &Path, expanded: &ExpandedModule) -> Result<(), String> {
    let printed = kernel_terms(expanded);
    let (id, _) = session.file_origin(file);
    let source = SourceFile::new(expanded.source.path(), printed.as_str());
    let again = expand_module(id, source, &Starting::Kernel, session)
        .map_err(|diagnostic| format!("the expansion does not read: {}", diagnostic.render()))?;
    let terms = match &again.body {
        Expression::Let {
            fragments, body, ..
        } if fragments.is_empty() => body.to_string(),
        other => other.to_string(),
    };
    let same = printed
        .chars()
        .zip(terms.chars())
        .take_while(|(first, second)| first == second)
        .map(|(character, _)| character.len_utf8())
        .sum::<usize>();
    let from = |text: &str| text[same..].chars().take(160).collect::<String>();
    (terms == printed).then_some(()).ok_or_else(|| {
        format!(
            "the expansion reads back to other terms, from byte {same} on\nprinted:   {}\nread back: {}",
            from(&printed),
            from(&terms)
        )
    })
}

#[test]
fn every_file_reads_losslessly_and_its_expansion_reads_back() {
    let files = source_files(&corpus());
    let checked = std::thread::scope(|scope| {
        let running = files
            .iter()
            .map(|file| {
                std::thread::Builder::new()
                    .stack_size(1 << 28)
                    .spawn_scoped(scope, move || check(file))
                    .expect("a thread starts")
            })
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
    let unreadable = UNREADABLE
        .iter()
        .map(|(name, _)| name.split('/').collect::<PathBuf>())
        .collect::<BTreeSet<_>>();
    let found = files
        .iter()
        .map(|file| in_corpus(file))
        .collect::<BTreeSet<_>>();
    let expanded = checked
        .iter()
        .filter(|checked| matches!(checked, Checked::Expanded { .. }))
        .count();
    assert!(
        expanded > 40,
        "only {expanded} of the {} files under tests/ expand",
        files.len()
    );
    let problems = files
        .iter()
        .zip(&checked)
        .filter_map(|(file, checked)| {
            let name = in_corpus(file);
            let listed = unreadable.contains(&name);
            let name = name.display();
            match checked {
                Checked::Unexpanded => listed.then(|| {
                    format!("{name} is listed as unreadable, but it does not expand at all")
                }),
                Checked::Expanded {
                    lossless: Err(problem),
                    ..
                } => Some(format!("{name} does not read losslessly: {problem}")),
                Checked::Expanded {
                    read_back: Ok(()), ..
                } => listed.then(|| {
                    format!(
                        "{name} reads back, but is listed as unreadable; remove it from the list"
                    )
                }),
                Checked::Expanded {
                    read_back: Err(problem),
                    ..
                } => (!listed).then(|| format!("{name}: {problem}")),
            }
        })
        .chain(unreadable.difference(&found).map(|name| {
            format!(
                "{} is listed as unreadable, but does not exist",
                name.display()
            )
        }))
        .collect::<Vec<_>>();
    assert!(problems.is_empty(), "{}", problems.join("\n\n"));
}

/// A quote prints each of its unquotes where it was, and a clause whose one pattern is a group
/// prints without the parentheses that the reader would drop, so both read back as printed.
#[test]
fn quotes_and_clauses_of_one_group_print_as_they_read() {
    let memory = Memory(HashMap::from([(
        PathBuf::from("/project/main.mlisp"),
        "(%data Box (a) (Box a))
(%define open (%lambda (%clause ((Box x)) x)))
(%define main (%quote (sum (%unquote (%integer.add 1 2)) (%quote (%unquote (%unquote (open (Box 3))))))))"
            .to_owned(),
    )]));
    let session = Session::new("/project", kernel_only(), &memory);
    let file = Path::new("/project/main.mlisp");
    let expanded = session
        .expand_file(file)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.render()));
    let printed = kernel_terms(&expanded);
    assert!(
        printed.contains("(%clause (Box x) x)")
            && printed.contains(
                "(%quote (sum (%unquote (%integer.add 1 2)) (%quote (%unquote (%unquote (open (Box 3)))))))"
            ),
        "{printed}"
    );
    read_back(&session, file, &expanded).unwrap_or_else(|problem| panic!("{problem}"));
}
