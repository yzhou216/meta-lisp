// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! What `mlisp` installs besides its program, laid out as the share directory of a prefix holds
//! it: the manual pages and the completions of each shell.  The build script writes it into the
//! directory that `MLISP_SHARE_DIR` names, and the tests check what it holds.  The program
//! itself leaves this module out.
//!
//! mlisp(1) comes from the definition of the command line, which `clap_mangen` renders, and
//! the completions from the same definition, which `clap_complete` renders.  mlisp.toml(5)
//! comes from its scdoc source, which only the build script hands to scdoc.

mod manual;
#[cfg(test)]
mod tests;

use clap::CommandFactory;
use clap_complete::{Generator, Shell, generate};
use clap_complete_nushell::Nushell;

use super::arguments::Arguments;

/// Manual pages that scdoc renders, by their file name, with their sources
pub const SCDOC: [(&str, &str); 1] = [(
    "mlisp.toml.5",
    include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/man/mlisp.toml.5.scd")),
)];

/// Returns the path of a manual page under the share directory, in the directory of the
/// section that its name ends in.
pub fn page_path(name: &str) -> String {
    let (_, section) = name.rsplit_once('.').expect("a page names its section");
    format!("man/man{section}/{name}")
}

/// Returns each file that renders without scdoc, by its path under the share directory, with
/// its contents: mlisp(1), dated `date`, and the completions of every shell.
pub fn files(date: &str) -> Vec<(String, Vec<u8>)> {
    let completions = [
        ("bash-completion/completions/mlisp", script(Shell::Bash)),
        ("zsh/site-functions/_mlisp", script(Shell::Zsh)),
        ("fish/vendor_completions.d/mlisp.fish", script(Shell::Fish)),
        // Module that `use mlisp` loads from a directory of XDG_DATA_DIRS
        ("elvish/lib/mlisp.elv", script(Shell::Elvish)),
        // Module that `Import-Module mlisp` loads from a directory of PSModulePath
        (
            "powershell/Modules/mlisp/mlisp.psm1",
            script(Shell::PowerShell),
        ),
        ("nushell/vendor/autoload/mlisp.nu", script(Nushell)),
    ];
    std::iter::once((
        page_path("mlisp.1"),
        manual::command_page(date).into_bytes(),
    ))
    .chain(
        completions
            .into_iter()
            .map(|(path, script)| (path.to_owned(), script)),
    )
    .collect()
}

fn script(generator: impl Generator) -> Vec<u8> {
    let mut script = Vec::new();
    generate(generator, &mut Arguments::command(), "mlisp", &mut script);
    script
}
