// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! mlisp(1), which `clap_mangen` renders from the definition of the command line, together with
//! the sections that it cannot derive from it.  Each command takes few arguments, so the page
//! describes every command in a subsection of its own rather than in a page of its own.

use std::{io, io::Write, iter};

use clap::{Arg, ArgAction, Command, CommandFactory};
use clap_mangen::{
    Man,
    roff::{Inline, Roff, bold, italic, line_break, roman},
};

use super::super::arguments::Arguments;

/// Section that `clap_mangen` derives from a command
type Section = fn(&Man, &mut dyn Write) -> io::Result<()>;

/// Returns mlisp(1), dated `date`.
pub fn command_page(date: &str) -> String {
    let command = Arguments::command();
    // Help and version options, which building adds
    let built = {
        let mut built = command.clone();
        built.build();
        built
    };
    // man-pages(7) starts the summary in the NAME section in lower case
    let summary = command
        .get_about()
        .map_or_else(String::new, |about| uncapitalized(&about.to_string()));
    // Notice that --version prints after the version, with its link on a line of its own, so
    // that roff neither hyphenates the link nor spreads out the words before it
    let notice = built
        .get_long_version()
        .and_then(|version| version.split_once('\n'))
        .map_or_else(String::new, |(_, notice)| notice.replace(" <", "\n<"));
    let man = Man::new(command.clone().about(summary))
        .date(date)
        .manual("General Commands Manual");
    let placeholders = placeholders(&command);
    let sections = [
        rendered(&man, Man::render_title),
        rendered(&man, Man::render_name_section),
        synopsis(&built).render(),
        description(&command, &placeholders).render(),
        code_spans(&rendered(&man, Man::render_options_section)),
        commands(&command, &placeholders),
        epilogue(&notice).render(),
    ];
    // Each section comes with the same preamble, which defines the apostrophe, and the page
    // keeps it only once
    let preamble = Roff::new().render();
    iter::once(preamble.clone())
        .chain(
            sections
                .iter()
                .map(|section| section.replace(&preamble, "")),
        )
        .collect()
}

fn rendered(man: &Man, section: Section) -> String {
    let mut text = Vec::new();
    section(man, &mut text).expect("writing to memory does not fail");
    String::from_utf8(text).expect("the page is UTF-8")
}

/// Returns the SYNOPSIS section: the options that every command takes before the command,
/// then each option that stands alone, such as `--help`, on a line of its own.
fn synopsis(command: &Command) -> Roff {
    let name = command.get_name();
    let (shared, alone): (Vec<&Arg>, Vec<&Arg>) = command
        .get_arguments()
        .filter(|argument| !argument.is_hide_set())
        .partition(|argument| argument.is_global_set());
    let commands: Vec<Inline> = iter::once(bold(name))
        .chain(shared.into_iter().flat_map(usage))
        .chain([
            roman(" "),
            italic("COMMAND"),
            roman(" ["),
            italic("ARGUMENT"),
            roman("]..."),
        ])
        .collect();
    let lines = iter::once(commands).chain(alone.into_iter().map(|argument| {
        iter::once(bold(name))
            .chain(iter::once(roman(" ")))
            .chain(flags(argument))
            .collect()
    }));
    let mut roff = Roff::new();
    roff.control("SH", ["SYNOPSIS"]);
    lines.enumerate().for_each(|(index, line)| {
        if index > 0 {
            roff.control("br", []);
        }
        roff.text(line);
    });
    roff
}

/// Returns the COMMANDS section, which gives each command a subsection with its usage, its
/// description and its arguments.  The command line before building holds only the commands
/// and arguments of its definition, without the `help` command and the help options that
/// building adds.
fn commands(command: &Command, placeholders: &[String]) -> String {
    iter::once(heading("COMMANDS").render())
        .chain(command.get_subcommands().map(|subcommand| {
            let name = format!("{} {}", command.get_name(), subcommand.get_name());
            let mut roff = Roff::new();
            roff.control("SS", [subcommand.get_name()]).text(
                iter::once(bold(name))
                    .chain(usages(subcommand))
                    .collect::<Vec<_>>(),
            );
            roff.extend([details(subcommand, placeholders)]);
            let arguments = rendered(
                &Man::new(subcommand.clone().disable_help_flag(true)),
                Man::render_options_section,
            );
            roff.render() + &code_spans(arguments.replacen(".SH OPTIONS\n", "", 1).as_str())
        }))
        .collect()
}

/// Returns the usage of each argument of a command, options first, as the synopsis gives it.
fn usages(command: &Command) -> Vec<Inline> {
    let (positionals, options): (Vec<&Arg>, Vec<&Arg>) = command
        .get_arguments()
        .filter(|argument| !argument.is_hide_set())
        .partition(|argument| argument.is_positional());
    options
        .into_iter()
        .chain(positionals)
        .flat_map(usage)
        .collect()
}

/// Returns `argument` as a synopsis gives it, after a space: its flags apart by bars, then its
/// value, if it takes one, in brackets unless it is required, and an ellipsis if it can be
/// given more than once.  The derive of clap names a value even for a flag that takes none.
fn usage(argument: &Arg) -> Vec<Inline> {
    let flags = flags(argument);
    let value = argument
        .get_value_names()
        .filter(|_| argument.get_action().takes_values())
        .map(|names| italic(names.join(" ")));
    let space = (!flags.is_empty() && value.is_some()).then(|| roman(" "));
    let (open, close) = if argument.is_required_set() {
        ("", "")
    } else {
        ("[", "]")
    };
    let repeated = matches!(argument.get_action(), ArgAction::Append).then(|| roman("..."));
    iter::once(roman(format!(" {open}")))
        .chain(flags)
        .chain(space)
        .chain(value)
        .chain([roman(close)])
        .chain(repeated)
        .collect()
}

/// Returns the flags of `argument`, short before long, apart by bars.
fn flags(argument: &Arg) -> Vec<Inline> {
    [
        argument.get_short().map(|short| format!("-{short}")),
        argument.get_long().map(|long| format!("--{long}")),
    ]
    .into_iter()
    .flatten()
    .flat_map(|flag| [roman("|"), bold(flag)])
    .skip(1)
    .collect()
}

/// Returns the DESCRIPTION section, from the long description of the command line.  Its first
/// paragraph needs no macro, since the heading starts one.
fn description(command: &Command, placeholders: &[String]) -> Roff {
    let text = command
        .get_long_about()
        .or_else(|| command.get_about())
        .map(ToString::to_string)
        .unwrap_or_default();
    let (first, rest) = text.split_once("\n\n").unwrap_or((&text, ""));
    [
        heading("DESCRIPTION"),
        line(prose(&first.replace('\n', " "), placeholders)),
    ]
    .into_iter()
    .chain(paragraphs(rest, placeholders))
    .collect()
}

/// Returns what a command's long description adds to its summary, or the summary when it has
/// no long description.  The summary comes first in the long description, which the usage
/// before it makes unneeded.
fn details(command: &Command, placeholders: &[String]) -> Roff {
    let text = match (command.get_long_about(), command.get_about()) {
        (Some(long), Some(summary)) => long
            .to_string()
            .strip_prefix(&summary.to_string())
            .map_or_else(|| long.to_string(), str::to_owned),
        (long, summary) => long
            .or(summary)
            .map(ToString::to_string)
            .unwrap_or_default(),
    };
    paragraphs(&text, placeholders).collect()
}

/// Returns each paragraph of a text, as `paragraph` gives it.
fn paragraphs<'a>(text: &'a str, placeholders: &'a [String]) -> impl Iterator<Item = Roff> + 'a {
    text.split("\n\n")
        .map(str::trim)
        .filter(|paragraph| !paragraph.is_empty())
        .map(|text| paragraph(prose(&text.replace('\n', " "), placeholders)))
}

/// Returns text of the help in the fonts of a manual page: code that backticks quote, flags
/// and references to other pages in bold, and the placeholders of values in italics.
fn prose(text: &str, placeholders: &[String]) -> Vec<Inline> {
    text.split('`')
        .enumerate()
        .flat_map(|(index, part)| {
            if index % 2 == 1 {
                vec![bold(part)]
            } else {
                part.split_inclusive(' ')
                    .flat_map(|word| styled(word, placeholders))
                    .collect()
            }
        })
        .collect()
}

/// Returns a word of the help in its font, with the punctuation and the space after it in
/// roman.
fn styled(word: &str, placeholders: &[String]) -> Vec<Inline> {
    let core = word.trim_end_matches([' ', ',', '.', ';', ':']);
    let rest = &word[core.len()..];
    let reference = core
        .strip_suffix(')')
        .and_then(|core| core.split_once('('))
        .filter(|(_, section)| section.chars().all(|character| character.is_ascii_digit()));
    let styled = match reference {
        Some((name, section)) => vec![bold(name), roman(format!("({section})"))],
        None if core.starts_with("--") => vec![bold(core)],
        None if placeholders.iter().any(|placeholder| placeholder == core) => {
            vec![italic(core)]
        }
        None => vec![roman(core)],
    };
    styled.into_iter().chain([roman(rest)]).collect()
}

/// Returns the names of the values that the arguments of the command line take, which its
/// help writes in capitals.
fn placeholders(command: &Command) -> Vec<String> {
    iter::once(command)
        .chain(command.get_subcommands())
        .flat_map(Command::get_arguments)
        .filter(|argument| argument.get_action().takes_values())
        .flat_map(|argument| argument.get_value_names().unwrap_or_default())
        .map(ToString::to_string)
        .chain(iter::once("COMMAND".to_owned()))
        .collect()
}

/// Returns the roff of a section that `clap_mangen` rendered with code that backticks quote in
/// bold.  Only the text of the help has backticks, which roff takes as opening quotes.
fn code_spans(roff: &str) -> String {
    roff.lines()
        .map(|line| {
            if line.starts_with('.') {
                format!("{line}\n")
            } else {
                line.split('`')
                    .enumerate()
                    .map(|(index, part)| {
                        if index % 2 == 1 {
                            format!(r"\fB{part}\fR")
                        } else {
                            part.to_owned()
                        }
                    })
                    .chain(iter::once("\n".to_owned()))
                    .collect()
            }
        })
        .collect()
}

/// Returns an entry of a list: its tag on the first line, its text indented below.
fn entry(tag: impl Into<Vec<Inline>>, text: impl Into<Vec<Inline>>) -> Roff {
    let mut roff = Roff::new();
    roff.control("TP", []).text(tag).text(text);
    roff
}

fn heading(name: &str) -> Roff {
    let mut roff = Roff::new();
    roff.control("SH", [name]);
    roff
}

fn line(text: impl Into<Vec<Inline>>) -> Roff {
    let mut roff = Roff::new();
    roff.text(text);
    roff
}

fn paragraph(text: impl Into<Vec<Inline>>) -> Roff {
    let mut roff = Roff::new();
    roff.control("PP", []).text(text);
    roff
}

/// Returns an example: the sentence that introduces it, then the lines of the shell.
fn example(introduction: &str, lines: &[&str]) -> Roff {
    let mut roff = line([roman(introduction)]);
    roff.control("PP", [])
        .control("RS", ["4"])
        .control("EX", []);
    lines.iter().for_each(|line| {
        roff.text([roman(*line)]);
    });
    roff.control("EE", []).control("RE", []);
    roff
}

/// Returns the sections after the commands, which the definition of the command line cannot
/// give: the environment, the files, the exit statuses, examples, the copyright and license
/// notice, and other pages.
fn epilogue(notice: &str) -> Roff {
    let notice: Vec<Inline> = notice
        .lines()
        .flat_map(|line| [line_break(), roman(line)])
        .skip(1)
        .collect();
    [
        environment(),
        files(),
        exit_status(),
        examples(),
        heading("COPYRIGHT"),
        line(notice),
        heading("SEE ALSO"),
        line([
            bold("mlisp.toml"),
            roman("(5), "),
            bold("clang"),
            roman("(1)"),
        ]),
    ]
    .into_iter()
    .collect()
}

fn environment() -> Roff {
    [
        heading("ENVIRONMENT"),
        entry(
            [bold("MLISP_DIAGNOSTICS")],
            [
                roman("Style of errors and warnings, "),
                bold("graphical"),
                roman(" or "),
                bold("narrated"),
                roman(", when "),
                bold("--diagnostics"),
                roman(" gives none."),
            ],
        ),
        entry(
            [bold("NO_COLOR")],
            [roman(
                "When set to anything but the empty string, graphical diagnostics have no color.",
            )],
        ),
        entry(
            [bold("CLICOLOR_FORCE")],
            [
                roman("When set to anything but the empty string or "),
                bold("0"),
                roman(
                    ", graphical diagnostics are colored even when standard error is not a \
                     terminal, unless ",
                ),
                bold("NO_COLOR"),
                roman(" is set."),
            ],
        ),
        entry(
            [bold("CLICOLOR")],
            [
                roman("When "),
                bold("0"),
                roman(", graphical diagnostics on a terminal have no color."),
            ],
        ),
        entry(
            [bold("TERM")],
            [
                roman("When "),
                bold("dumb"),
                roman(", graphical diagnostics on a terminal have no color."),
            ],
        ),
        entry(
            [bold("MLISP_CLANG")],
            [
                roman("C compiler that "),
                bold("mlisp build"),
                roman(" compiles LLVM IR and links executables with, instead of "),
                bold("clang"),
                roman(" from "),
                bold("PATH"),
                roman(
                    ".  The Nix package sets it to the clang that it was built with, unless it \
                     is set already.",
                ),
            ],
        ),
        entry(
            [bold("MLISP_RUNTIME")],
            [
                roman("Runtime library that "),
                bold("mlisp build"),
                roman(" links executables with, instead of "),
                italic("libmeta_lisp_runtime.a"),
                roman(" next to "),
                bold("mlisp"),
                roman(" or in the "),
                italic("lib"),
                roman(" directory beside the one that holds it."),
            ],
        ),
        entry(
            [bold("MLISP_LEAK_CHECK")],
            [
                roman("When set, even to the empty string, an executable that "),
                bold("mlisp build"),
                roman(
                    " wrote releases every value of the program as it ends, and reports on \
                     standard error how many objects are still alive.",
                ),
            ],
        ),
    ]
    .into_iter()
    .collect()
}

fn files() -> Roff {
    [
        heading("FILES"),
        entry(
            [italic("mlisp.toml")],
            [
                roman("Manifest of a package, which "),
                bold("mlisp.toml"),
                roman(
                    "(5) describes.  A command looks for it in the directory of the first file \
                     that it is given, or in the current directory when it is given none, and \
                     then in each directory above.  The directory that holds it is the root of \
                     the package, and without one, the root is the directory where the search \
                     began.",
                ),
            ],
        ),
        entry(
            [italic("build/")],
            [
                roman(
                    "Cache under the root of the package: the interface and code of each module \
                     that a command compiled, from which a later command loads an imported \
                     module while its source and the settings of the manifest are unchanged, \
                     and the LLVM IR and object file of each module that ",
                ),
                bold("mlisp build"),
                roman(
                    " compiled.  Interface and code files that cannot be written, as in a \
                     read-only directory, are left out without an error.  Removing the \
                     directory loses nothing but time.",
                ),
            ],
        ),
        entry(
            [italic("libmeta_lisp_runtime.a")],
            [
                roman("Runtime library that native executables link against, next to "),
                bold("mlisp"),
                roman(" or in the "),
                italic("lib"),
                roman(" directory beside the one that holds it, unless "),
                bold("MLISP_RUNTIME"),
                roman(" names another."),
            ],
        ),
    ]
    .into_iter()
    .collect()
}

fn exit_status() -> Roff {
    [
        heading("EXIT STATUS"),
        entry([bold("0")], [roman("The command succeeded.")]),
        entry(
            [bold("1")],
            [
                roman(
                    "The program has an error, such as a type error or an import that finds no \
                     file, or a file is not formatted, for ",
                ),
                bold("mlisp format --check"),
                roman("."),
            ],
        ),
        entry(
            [bold("2")],
            [roman(
                "Evaluating the program aborted, as a failed match does, or the command line \
                 could not be parsed.",
            )],
        ),
        entry(
            [bold("3")],
            [
                roman(
                    "The command could not be carried out: a file, the manifest among them, \
                     could not be read or written, the manifest is not valid, ",
                ),
                bold("mlisp run"),
                roman(" was given no file and the manifest names no "),
                bold("main"),
                roman(", the C compiler could not run or failed, or an editor stopped "),
                bold("mlisp language-server"),
                roman(" without shutting it down first."),
            ],
        ),
        paragraph([
            bold("mlisp check"),
            roman(" and "),
            bold("mlisp format"),
            roman(
                " end with the status of the first file, in the order given, that has an \
                 error.  An executable that ",
            ),
            bold("mlisp build"),
            roman(" wrote ends with status 0 or 2, as "),
            bold("mlisp run"),
            roman(" would."),
        ]),
    ]
    .into_iter()
    .collect()
}

/// Returns the EXAMPLES section, a paragraph apart from each other.  The first needs no
/// macro, since the heading starts a paragraph.
fn examples() -> Roff {
    let examples = [
        example(
            "Run the program that the manifest of the package in the current directory names:",
            &["$ mlisp run"],
        ),
        example(
            "Check every file of a package, and format the files in place:",
            &[
                "$ mlisp check source/*.mlisp",
                "$ mlisp format --write source/*.mlisp",
            ],
        ),
        example(
            "Print a file of the standard surface in the Lisp surface:",
            &["$ mlisp convert --to lisp source/shapes.mlisp"],
        ),
        example(
            "Compile a program to an executable, and run it:",
            &[
                "$ mlisp build --output shapes source/shapes.mlisp",
                "$ ./shapes",
            ],
        ),
        example(
            "Describe errors in plain sentences, as a screen reader reads them best:",
            &["$ mlisp --diagnostics narrated check source/main.mlisp"],
        ),
    ];
    iter::once(heading("EXAMPLES"))
        .chain(
            examples
                .into_iter()
                .enumerate()
                .flat_map(|(index, example)| {
                    let mut separator = Roff::new();
                    if index > 0 {
                        separator.control("PP", []);
                    }
                    [separator, example]
                }),
        )
        .collect()
}

fn uncapitalized(text: &str) -> String {
    text.chars()
        .take(1)
        .flat_map(char::to_lowercase)
        .chain(text.chars().skip(1))
        .collect()
}
