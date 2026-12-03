// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

use std::path::{Path, PathBuf};

use clap::CommandFactory;

use super::{SCDOC, files, page_path};
use crate::arguments::Arguments;

const DATE: &str = "2026-11-01";

fn command_page() -> String {
    let (_, page) = files(DATE)
        .into_iter()
        .find(|(path, _)| path == "man/man1/mlisp.1")
        .expect("the share directory holds mlisp(1)");
    String::from_utf8(page).expect("the page is UTF-8")
}

/// Returns the lines of a section of mlisp(1), without its heading, which roff quotes when it
/// holds a space.
fn section(page: &str, name: &str) -> Vec<String> {
    let heading = if name.contains(' ') {
        format!(".SH \"{name}\"")
    } else {
        format!(".SH {name}")
    };
    page.lines()
        .skip_while(|line| *line != heading)
        .skip(1)
        .take_while(|line| !line.starts_with(".SH "))
        .map(str::to_owned)
        .collect()
}

/// Returns the tags of the entries of a list in a section of mlisp(1), the lines after each
/// `.TP`.
fn tags(page: &str, name: &str) -> Vec<String> {
    let lines = section(page, name);
    lines
        .iter()
        .zip(lines.iter().skip(1))
        .filter(|(line, _)| *line == ".TP")
        .map(|(_, tag)| tag.clone())
        .collect()
}

/// Every Rust file under a directory, the files of tests left out.
fn sources(directory: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(directory)
        .into_iter()
        .flatten()
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .flat_map(|path| {
            if path.is_dir() {
                if path.ends_with("tests") {
                    Vec::new()
                } else {
                    sources(&path)
                }
            } else if path.extension().is_some_and(|extension| extension == "rs")
                && !path.ends_with("tests.rs")
            {
                vec![path]
            } else {
                Vec::new()
            }
        })
        .collect()
}

#[test]
fn share_directory_holds_every_page_and_completion() {
    let mut paths: Vec<String> = files(DATE)
        .into_iter()
        .map(|(path, _)| path)
        .chain(SCDOC.iter().map(|(name, _)| page_path(name)))
        .collect();
    paths.sort();
    assert_eq!(
        paths,
        [
            "bash-completion/completions/mlisp",
            "elvish/lib/mlisp.elv",
            "fish/vendor_completions.d/mlisp.fish",
            "man/man1/mlisp.1",
            "man/man5/mlisp.toml.5",
            "nushell/vendor/autoload/mlisp.nu",
            "powershell/Modules/mlisp/mlisp.psm1",
            "zsh/site-functions/_mlisp",
        ]
    );
}

#[test]
fn completions_of_every_shell_offer_every_command_and_option() {
    let words: Vec<String> = Arguments::command()
        .get_subcommands()
        .flat_map(|command| {
            std::iter::once(command.get_name().to_owned()).chain(
                command
                    .get_arguments()
                    .filter_map(|argument| argument.get_long().map(|long| format!("--{long}"))),
            )
        })
        .chain(["--diagnostics".to_owned()])
        .collect();
    let lacking: Vec<String> = files(DATE)
        .into_iter()
        .filter(|(path, _)| !path.starts_with("man/"))
        .flat_map(|(path, script)| {
            let script = String::from_utf8(script).expect("completions are text");
            words
                .iter()
                .filter(|word| {
                    let word = word.trim_start_matches('-');
                    !script.contains(word)
                })
                .map(|word| format!("{path} lacks {word}"))
                .collect::<Vec<_>>()
        })
        .collect();
    assert!(lacking.is_empty(), "{lacking:#?}");
}

#[test]
fn command_page_gives_its_date_and_version_in_its_title() {
    let title = format!(
        r#".TH mlisp 1 {DATE} "mlisp {}" "General Commands Manual""#,
        env!("CARGO_PKG_VERSION")
    );
    assert!(
        command_page().lines().any(|line| line == title),
        "mlisp(1) lacks the title {title}"
    );
}

#[test]
fn command_page_keeps_one_preamble() {
    let page = command_page();
    assert!(page.starts_with(".ie \\n(.g .ds Aq \\(aq\n.el .ds Aq '\n.TH "));
    assert_eq!(page.matches(".ds Aq").count(), 2);
}

#[test]
fn synopsis_gives_the_options_before_the_command_and_alone() {
    assert_eq!(
        section(&command_page(), "SYNOPSIS"),
        [
            r"\fBmlisp\fR [\fB\-\-diagnostics\fR \fISTYLE\fR] \fICOMMAND\fR [\fIARGUMENT\fR]...",
            ".br",
            r"\fBmlisp\fR \fB\-h\fR|\fB\-\-help\fR",
            ".br",
            r"\fBmlisp\fR \fB\-V\fR|\fB\-\-version\fR",
        ]
    );
}

#[test]
fn command_page_describes_every_command_with_its_usage() {
    let page = command_page();
    let commands = section(&page, "COMMANDS");
    let usages: Vec<(String, String)> = commands
        .iter()
        .zip(commands.iter().skip(1))
        .filter_map(|(line, usage)| {
            line.strip_prefix(".SS ")
                .map(|name| (name.to_owned(), usage.clone()))
        })
        .collect();
    let names: Vec<String> = Arguments::command()
        .get_subcommands()
        .map(|command| command.get_name().to_owned())
        .collect();
    assert_eq!(
        usages.iter().map(|(name, _)| name).collect::<Vec<_>>(),
        names.iter().collect::<Vec<_>>()
    );
    let usage = |name: &str| {
        usages
            .iter()
            .find(|(command, _)| command == name)
            .map(|(_, usage)| usage.as_str())
    };
    assert_eq!(usage("run"), Some(r"\fBmlisp run\fR [\fIFILE\fR]"));
    assert_eq!(usage("check"), Some(r"\fBmlisp check\fR \fIFILE\fR..."));
    assert_eq!(
        usage("convert"),
        Some(r"\fBmlisp convert\fR \fB\-\-to\fR \fISURFACE\fR \fIFILE\fR")
    );
    assert_eq!(
        usage("build"),
        Some(concat!(
            r"\fBmlisp build\fR [\fB\-o\fR|\fB\-\-output\fR \fIOUTPUT\fR] ",
            r"[\fB\-\-emit\-llvm\fR] \fIFILE\fR"
        ))
    );
    // The help of the arguments of each command follows it, without a heading of its own
    assert_eq!(page.matches(".SH OPTIONS").count(), 1);
    assert!(commands.iter().any(|line| line == r"\fB\-\-emit\-llvm\fR"));
}

#[test]
fn command_page_sets_code_in_bold_rather_than_in_backticks() {
    let page = command_page();
    let quoted: Vec<&str> = page
        .lines()
        .filter(|line| !line.starts_with('.') && line.contains('`'))
        .collect();
    assert!(quoted.is_empty(), "{quoted:#?}");
    assert!(page.contains(r"such as \fBstandard/prelude\fR"));
    assert!(page.contains(r"Compiles \fIFILE\fR, or the file that \fBmain\fR"));
}

#[test]
fn command_page_describes_every_variable_that_mlisp_reads() {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let crates = std::fs::read_dir(workspace.join("crates"))
        .expect("the workspace has crates")
        .filter_map(Result::ok)
        .map(|entry| entry.path().join("src"));
    let read: Vec<String> = crates
        .flat_map(|directory| sources(&directory))
        .flat_map(|file| {
            let text = std::fs::read_to_string(&file).expect("a source file reads");
            ["var_os(\"", "var(\""]
                .iter()
                .flat_map(|call| {
                    text.match_indices(call)
                        .filter_map(|(start, _)| {
                            let rest = &text[start + call.len()..];
                            rest.split_once('"').map(|(name, _)| name.to_owned())
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        })
        // Variables of the color conventions, which `reporting::colored` reads by name
        .chain(["NO_COLOR", "CLICOLOR_FORCE", "CLICOLOR", "TERM"].map(str::to_owned))
        .chain(
            Arguments::command()
                .get_arguments()
                .filter_map(|argument| argument.get_env())
                .map(|name| name.to_string_lossy().into_owned()),
        )
        .collect();
    assert!(read.iter().any(|name| name == "MLISP_CLANG"), "{read:?}");
    let described = tags(&command_page(), "ENVIRONMENT");
    let undescribed: Vec<&String> = read
        .iter()
        .filter(|name| !described.contains(&format!(r"\fB{name}\fR")))
        .collect();
    assert!(
        undescribed.is_empty(),
        "mlisp(1) does not describe {undescribed:?}"
    );
}

#[test]
fn command_page_lists_every_exit_status() {
    let statuses: Vec<String> = [0, crate::PROGRAM_ERROR, crate::ABORTED, crate::TOOL_FAILURE]
        .iter()
        .map(|status| format!(r"\fB{status}\fR"))
        .collect();
    assert_eq!(tags(&command_page(), "EXIT STATUS"), statuses);
}

#[test]
fn scdoc_pages_start_with_their_name_and_section() {
    SCDOC.iter().for_each(|(name, source)| {
        let (page, section) = name.rsplit_once('.').expect("a page names its section");
        let preamble = format!("{page}({section}) ");
        assert!(source.starts_with(&preamble), "{name}");
    });
}

#[test]
fn manifest_page_describes_every_setting() {
    let (_, page) = SCDOC
        .iter()
        .find(|(name, _)| *name == "mlisp.toml.5")
        .expect("scdoc renders mlisp.toml(5)");
    let undescribed: Vec<&str> = [
        "*[package]*",
        "*name* = _string_",
        "*version* = _string_",
        "*prelude* = _string_",
        "*source-directories* = _array of strings_",
        "*main* = _string_",
        "*[expansion]*",
        "*depth-limit* = _integer_",
        "*step-limit* = _integer_",
        "*[format]*",
        "*unicode-symbols* = _boolean_",
    ]
    .into_iter()
    .filter(|setting| !page.contains(setting))
    .collect();
    assert!(undescribed.is_empty(), "{undescribed:?}");
}
