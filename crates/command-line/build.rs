// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Lays out what `mlisp` installs besides its program in the directory that `MLISP_SHARE_DIR`
//! names, as the share directory of a prefix holds it, so that a package copies it whole into
//! place: the manual pages and the shell completions.  `.cargo/config.toml` names
//! `target/share` for every build in the repository, and a build without the variable lays out
//! nothing.  A relative `MLISP_SHARE_DIR` goes from the directory of this crate.
//!
//! The manual pages are dated by `SOURCE_DATE_EPOCH`, which reproducible builds set, or else by
//! the day of the build.  scdoc renders mlisp.toml(5), and a build that cannot run scdoc leaves
//! that page out with a warning, so that building `mlisp` needs nothing but Cargo.

// Modules of the program that the build compiles as well, which keep their own modules where
// the program finds them
#[path = "src"]
mod source {
    // Command line, of which the build reads only the definition
    #[expect(dead_code)]
    pub mod arguments;
    pub mod share;
}

use std::{
    env,
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    process::Command,
};

use time::OffsetDateTime;

use source::share;

fn main() {
    ["MLISP_SHARE_DIR", "SOURCE_DATE_EPOCH"]
        .iter()
        .for_each(|variable| println!("cargo::rerun-if-env-changed={variable}"));
    let Some(share) = env::var_os("MLISP_SHARE_DIR").filter(|share| !share.is_empty()) else {
        return;
    };
    let share = Path::new(&share);
    let date = date();
    if let Err(error) = share::files(&date)
        .into_iter()
        .try_for_each(|(path, contents)| write(&share.join(path), contents))
    {
        println!("cargo::error=cannot write the manual page and the completions: {error}");
    }
    share::SCDOC.iter().for_each(|(name, source)| {
        let page = share.join(share::page_path(name));
        match scdoc(source, &page) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                // Another PATH, such as that of the development shell, may hold scdoc
                println!("cargo::rerun-if-env-changed=PATH");
                println!(
                    "cargo::warning=scdoc is not installed, so {} is left out",
                    page.display()
                );
            }
            Err(error) => println!("cargo::error=cannot render {name}: {error}"),
        }
    });
}

fn write(file: &Path, contents: impl AsRef<[u8]>) -> io::Result<()> {
    fs::create_dir_all(file.parent().expect("a file goes in a directory"))?;
    fs::write(file, contents)
}

fn out_dir() -> PathBuf {
    env::var_os("OUT_DIR")
        .expect("cargo names the output directory")
        .into()
}

/// Returns the day of `SOURCE_DATE_EPOCH`, or else today, written YYYY-MM-DD.
fn date() -> String {
    let time = env::var_os("SOURCE_DATE_EPOCH").map_or_else(OffsetDateTime::now_utc, |seconds| {
        seconds
            .to_str()
            .and_then(|seconds| seconds.parse().ok())
            .and_then(|seconds| OffsetDateTime::from_unix_timestamp(seconds).ok())
            .expect("SOURCE_DATE_EPOCH holds a time in seconds since 1970")
    });
    time.date().to_string()
}

/// Renders a page with scdoc, which dates it as [`date`] does.  The source reaches scdoc
/// through a file, so that the build need not feed scdoc while it reads what scdoc writes, and
/// the page is written only once scdoc has rendered all of it, so that a failure leaves no page
/// behind.  A missing scdoc is an error of the kind `NotFound`.
fn scdoc(source: &str, page: &Path) -> io::Result<()> {
    let input = out_dir()
        .join(page.file_name().expect("a page is a file"))
        .with_added_extension("scd");
    fs::write(&input, source)?;
    let output = Command::new("scdoc").stdin(File::open(&input)?).output()?;
    if output.status.success() {
        write(page, output.stdout)
    } else {
        let reason = String::from_utf8_lossy(&output.stderr);
        Err(io::Error::other(format!("scdoc failed: {}", reason.trim())))
    }
}
