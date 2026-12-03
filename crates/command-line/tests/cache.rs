// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The cache of compiled modules under `build/`, as `mlisp` keeps it on disk: a second run
//! reads an unchanged import's files without writing them again, an edit that keeps a
//! module's interface rewrites only that module's files, a damaged file is compiled again, and
//! a project whose directory cannot be written runs as if there were no cache.

#![cfg(unix)]

mod common;

use std::{
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
};

use common::{mlisp, shown};

/// A project in a fresh temporary directory, removed when the test ends.
struct Project(PathBuf);

impl Project {
    fn new(name: &str) -> Self {
        let directory =
            std::env::temp_dir().join(format!("mlisp-cache-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).expect("the project directory can be made");
        [
            (
                "mlisp.toml",
                "[package]\nname = \"cached\"\nversion = \"0.1.0\"\n",
            ),
            (
                "main.mlisp",
                "Helper = import \"./helper\"\nmain = Helper.twice 21\n",
            ),
            (
                "helper.mlisp",
                "twice : Integer → Integer\ntwice x = x + x\n",
            ),
        ]
        .iter()
        .for_each(|(name, text)| {
            std::fs::write(directory.join(name), text).expect("a project file can be written")
        });
        Self(directory)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.path(name), text).expect("a project file can be written");
    }

    /// Runs the project's main module and returns what it printed, checking it succeeded.
    fn run(&self) -> String {
        let output = mlisp()
            .current_dir(&self.0)
            .arg("run")
            .arg("main.mlisp")
            .output()
            .expect("mlisp runs");
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{}",
            shown(&output)
        );
        String::from_utf8_lossy(&output.stdout).into_owned()
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(0o755));
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The inode of a file, which a file renamed into place changes.
fn inode(path: &Path) -> u64 {
    std::fs::metadata(path)
        .unwrap_or_else(|error| panic!("{} is missing: {error}", path.display()))
        .ino()
}

#[test]
fn a_second_run_reads_an_unchanged_import_from_the_cache() {
    let project = Project::new("warm");
    assert_eq!(project.run(), "42\n");
    let interface = project.path("build/helper.interface");
    let code = project.path("build/helper.code");
    let prelude = project.path("build/bundled/standard/prelude.interface");
    let before = [inode(&interface), inode(&code), inode(&prelude)];
    assert_eq!(project.run(), "42\n");
    assert_eq!(
        [inode(&interface), inode(&code), inode(&prelude)],
        before,
        "an unchanged module was written again"
    );
    std::fs::write(
        project.path("helper.mlisp"),
        "twice : Integer → Integer\ntwice x = 2 * x + 1\n",
    )
    .expect("the import can be edited");
    assert_eq!(project.run(), "43\n");
    assert_ne!(
        inode(&interface),
        before[0],
        "the edited module was not compiled"
    );
    assert_eq!(inode(&prelude), before[2]);
}

#[test]
fn an_edit_that_keeps_the_interface_leaves_the_importers_files_alone() {
    let project = Project::new("cutoff");
    project.write(
        "main.mlisp",
        "Middle = import \"./middle\"\nmain = Middle.value\n",
    );
    project.write(
        "middle.mlisp",
        "Helper = import \"./helper\"\nvalue = Helper.twice 21\n",
    );
    assert_eq!(project.run(), "42\n");
    let helper = project.path("build/helper.interface");
    let middle = [
        project.path("build/middle.interface"),
        project.path("build/middle.code"),
    ];
    let before = (inode(&helper), middle.each_ref().map(|path| inode(path)));
    project.write(
        "helper.mlisp",
        "-- One more than before\ntwice : Integer → Integer\ntwice x = 2 * x + 1\n",
    );
    // The importer's cached code runs against the new definition
    assert_eq!(project.run(), "43\n");
    assert_ne!(
        inode(&helper),
        before.0,
        "the edited module was not compiled"
    );
    assert_eq!(
        middle.each_ref().map(|path| inode(path)),
        before.1,
        "an importer that sees no change was compiled again"
    );
}

#[test]
fn a_damaged_interface_is_compiled_again() {
    let project = Project::new("damaged");
    assert_eq!(project.run(), "42\n");
    let interface = project.path("build/helper.interface");
    let bytes = std::fs::read(&interface).expect("the interface was written");
    std::fs::write(&interface, &bytes[..bytes.len() / 3]).expect("the interface can be cut");
    assert_eq!(project.run(), "42\n");
    assert_eq!(
        std::fs::read(&interface).expect("the interface was written again"),
        bytes
    );
}

#[test]
fn a_project_that_cannot_be_written_runs_without_a_cache() {
    let project = Project::new("read-only");
    std::fs::set_permissions(&project.0, std::fs::Permissions::from_mode(0o555))
        .expect("the project can be made read-only");
    // A process that may write anywhere, such as one run by root, writes the cache anyway
    if std::fs::create_dir(project.path("probe")).is_ok() {
        return;
    }
    assert_eq!(project.run(), "42\n");
    assert!(!project.path("build").exists());
}
