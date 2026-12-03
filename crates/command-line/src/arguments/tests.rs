// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

use std::path::PathBuf;

use clap::{Command as Definition, CommandFactory, Parser};

use super::{Arguments, Command, Style, SurfaceName};

fn parsed(arguments: &[&str]) -> Option<Arguments> {
    Arguments::try_parse_from(arguments).ok()
}

/// Every command of the definition, the command line itself first, after building, which adds
/// the help options and the `help` command.
fn commands() -> Vec<Definition> {
    let mut command = Arguments::command();
    command.build();
    std::iter::once(command.clone())
        .chain(command.get_subcommands().cloned())
        .collect()
}

#[test]
fn command_line_is_well_formed() {
    Arguments::command().debug_assert();
}

#[test]
fn version_tells_the_copyright_and_license() {
    let version = Arguments::command().render_long_version();
    assert!(
        version.starts_with(concat!("mlisp ", env!("CARGO_PKG_VERSION"), "\n")),
        "{version}"
    );
    assert!(
        version.contains("Copyright (C) 2026 Yiyu Zhou"),
        "{version}"
    );
    assert!(version.contains("License GPLv3+"), "{version}");
    assert_eq!(
        Arguments::command().render_version(),
        concat!("mlisp ", env!("CARGO_PKG_VERSION"), "\n")
    );
}

#[test]
fn summaries_are_capitalized_without_a_final_period() {
    let summaries: Vec<String> = commands()
        .iter()
        .flat_map(|command| {
            command
                .get_about()
                .map(|about| (command.get_name().to_owned(), about.to_string()))
                .into_iter()
                .chain(command.get_arguments().filter_map(|argument| {
                    argument.get_help().map(|help| {
                        (
                            format!("{} {}", command.get_name(), argument.get_id()),
                            help.to_string(),
                        )
                    })
                }))
        })
        .filter(|(_, summary)| !summary.starts_with(char::is_uppercase) || summary.ends_with('.'))
        .map(|(owner, summary)| format!("{owner}: {summary}"))
        .collect();
    assert!(summaries.is_empty(), "{summaries:#?}");
}

#[test]
fn every_command_and_argument_has_help() {
    let silent: Vec<String> = commands()
        .iter()
        .flat_map(|command| {
            command
                .get_about()
                .is_none()
                .then(|| command.get_name().to_owned())
                .into_iter()
                .chain(
                    command
                        .get_arguments()
                        .filter(|argument| argument.get_help().is_none())
                        .map(|argument| format!("{} {}", command.get_name(), argument.get_id())),
                )
        })
        .collect();
    assert!(silent.is_empty(), "{silent:?} lack help");
}

#[test]
fn long_descriptions_are_sentences() {
    let unfinished: Vec<String> = commands()
        .iter()
        .filter_map(|command| {
            command
                .get_long_about()
                .map(|about| (command.get_name().to_owned(), about.to_string()))
        })
        .filter(|(_, about)| !about.trim_end().ends_with('.'))
        .map(|(name, _)| name)
        .collect();
    assert!(unfinished.is_empty(), "{unfinished:?}");
}

#[test]
fn diagnostics_are_graphical_unless_chosen_before_or_after_the_command() {
    let style = |arguments: &[&str]| parsed(arguments).map(|parsed| parsed.diagnostics);
    // A variable of the environment that sets the style would make this depend on the shell
    if std::env::var_os("MLISP_DIAGNOSTICS").is_none() {
        assert_eq!(
            style(&["mlisp", "check", "a.mlisp"]),
            Some(Style::Graphical)
        );
    }
    assert_eq!(
        style(&["mlisp", "--diagnostics", "narrated", "check", "a.mlisp"]),
        Some(Style::Narrated)
    );
    assert_eq!(
        style(&["mlisp", "check", "--diagnostics=narrated", "a.mlisp"]),
        Some(Style::Narrated)
    );
    assert_eq!(
        style(&["mlisp", "--diagnostics", "fancy", "check", "a"]),
        None
    );
}

#[test]
fn run_takes_its_file_or_none() {
    let file = |arguments: &[&str]| match parsed(arguments).map(|parsed| parsed.command) {
        Some(Command::Run { file }) => Some(file),
        _ => None,
    };
    assert_eq!(file(&["mlisp", "run"]), Some(None));
    assert_eq!(
        file(&["mlisp", "run", "main.mlisp"]),
        Some(Some(PathBuf::from("main.mlisp")))
    );
    assert_eq!(file(&["mlisp", "run", "a.mlisp", "b.mlisp"]), None);
}

#[test]
fn check_and_format_take_at_least_one_file() {
    assert!(parsed(&["mlisp", "check"]).is_none());
    assert!(parsed(&["mlisp", "format"]).is_none());
    let files = match parsed(&["mlisp", "check", "a.mlisp", "b.mlisp"]).map(|parsed| parsed.command)
    {
        Some(Command::Check { files }) => files,
        _ => Vec::new(),
    };
    assert_eq!(files, [PathBuf::from("a.mlisp"), PathBuf::from("b.mlisp")]);
}

#[test]
fn expand_takes_a_file_or_a_library_module_but_not_both() {
    assert!(parsed(&["mlisp", "expand"]).is_none());
    assert!(
        parsed(&[
            "mlisp",
            "expand",
            "a.mlisp",
            "--library",
            "standard/prelude"
        ])
        .is_none()
    );
    assert!(matches!(
        parsed(&[
            "mlisp",
            "expand",
            "--typed",
            "--library",
            "standard/prelude"
        ])
        .map(|parsed| parsed.command),
        Some(Command::Expand {
            file: None,
            library: Some(_),
            typed: true
        })
    ));
}

#[test]
fn convert_needs_a_surface() {
    assert!(parsed(&["mlisp", "convert", "a.mlisp"]).is_none());
    assert!(matches!(
        parsed(&["mlisp", "convert", "--to", "lisp", "a.mlisp"]).map(|parsed| parsed.command),
        Some(Command::Convert {
            to: SurfaceName::Lisp,
            ..
        })
    ));
}

#[test]
fn format_writes_or_checks_but_not_both() {
    assert!(parsed(&["mlisp", "format", "--write", "--check", "a.mlisp"]).is_none());
    assert!(matches!(
        parsed(&["mlisp", "format", "--check", "a.mlisp"]).map(|parsed| parsed.command),
        Some(Command::Format {
            write: false,
            check: true,
            ..
        })
    ));
}

#[test]
fn build_writes_its_output_by_a_short_or_a_long_option() {
    let output = |arguments: &[&str]| match parsed(arguments).map(|parsed| parsed.command) {
        Some(Command::Build { output, .. }) => output,
        _ => None,
    };
    let shapes = Some(PathBuf::from("shapes"));
    assert_eq!(
        output(&["mlisp", "build", "-o", "shapes", "a.mlisp"]),
        shapes
    );
    assert_eq!(
        output(&["mlisp", "build", "a.mlisp", "--output=shapes"]),
        shapes
    );
    assert_eq!(output(&["mlisp", "build", "a.mlisp"]), None);
}
