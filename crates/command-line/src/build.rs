// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Native executables for `mlisp build`.  Each module's LLVM IR is compiled to an object file
//! of its own, cached under the project's `build` directory next to the IR it was compiled
//! from, and the objects are linked with the runtime library.
//!
//! A module's object is reused when the IR in the cache is the IR the driver gives now and was
//! compiled by the same `clang` with the same flags.  The IR names the other modules only
//! through their symbols, so a module whose own code and imports did not change gives the same
//! IR, and a change to a function's body in one module recompiles that module alone.

use std::{
    ffi::OsString,
    path::{Path, PathBuf},
    process::Command,
};

use meta_lisp_driver::{NativeModule, NativeProgram};

/// The flags every module is compiled with.
const COMPILE_FLAGS: &[&str] = &["-x", "ir", "-O2", "-Wno-override-module", "-c"];

/// The libraries the runtime needs from the system.
const SYSTEM_LIBRARIES: &[&str] = &["-lm", "-lpthread", "-ldl"];

/// The runtime library native programs link against: `MLISP_RUNTIME`, or the archive next to
/// this executable, or in the `lib` directory beside the one that holds it.
fn runtime_library() -> Result<PathBuf, String> {
    let name = "libmeta_lisp_runtime.a";
    if let Some(path) = std::env::var_os("MLISP_RUNTIME") {
        return Ok(PathBuf::from(path));
    }
    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    let directory = executable
        .parent()
        .map(Path::to_path_buf)
        .unwrap_or_default();
    [
        directory.join(name),
        directory.join("..").join("lib").join(name),
    ]
    .into_iter()
    .find(|candidate| candidate.is_file())
    .ok_or_else(|| {
        format!(
            "cannot find {name} next to {}; build the workspace, or set MLISP_RUNTIME",
            executable.display()
        )
    })
}

/// A path with `.partial-` and this process's identifier after it, for a file that is renamed
/// into place once it is complete, so that a build that stops halfway or runs beside another
/// leaves no half-written file in the cache.
fn partial(path: &Path) -> PathBuf {
    let mut text = path.as_os_str().to_owned();
    text.push(format!(".partial-{}", std::process::id()));
    PathBuf::from(text)
}

/// Writes a file of the cache under its partial name and renames it into place, making its
/// directory first.  A file that cannot be written leaves no partial file behind.
pub fn write_into_place(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    if let Some(directory) = path.parent() {
        std::fs::create_dir_all(directory)?;
    }
    let partial = partial(path);
    std::fs::write(&partial, bytes)
        .and_then(|()| std::fs::rename(&partial, path))
        .inspect_err(|_| {
            let _ = std::fs::remove_file(&partial);
        })
}

fn failed(clang: &OsString, output: &std::process::Output) -> String {
    format!(
        "{} failed:\n{}",
        clang.to_string_lossy(),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// The C compiler that compiles IR and links: `clang`, or the compiler `MLISP_CLANG` names.
struct Compiler {
    clang: OsString,
}

impl Compiler {
    fn from_environment() -> Self {
        Self {
            clang: std::env::var_os("MLISP_CLANG").unwrap_or_else(|| "clang".into()),
        }
    }

    fn run(&self, command: Command) -> Result<(), String> {
        let mut command = command;
        let output = command
            .output()
            .map_err(|error| format!("cannot run {}: {error}", self.clang.to_string_lossy()))?;
        if output.status.success() {
            Ok(())
        } else {
            Err(failed(&self.clang, &output))
        }
    }

    /// The text kept in the cache for a module: a line that names the compiler and its flags,
    /// then the module's IR, so that another compiler or other flags compile it again.
    fn cached_text(&self, module: &NativeModule) -> String {
        format!(
            "; Compiled by {} {}\n{}",
            self.clang.to_string_lossy(),
            COMPILE_FLAGS.join(" "),
            module.code
        )
    }

    /// The object file of a module, compiled again unless the cache holds one compiled from
    /// the same text.  The IR is removed first and written last, after the object is in
    /// place, so an IR file in the cache always describes the object beside it.
    fn object(&self, module: &NativeModule, build: &Path) -> Result<PathBuf, String> {
        let source = build.join(module.file("ll"));
        let object = build.join(module.file("o"));
        let text = self.cached_text(module);
        let cached = std::fs::read_to_string(&source).is_ok_and(|cached| cached == text);
        if cached && object.is_file() {
            return Ok(object);
        }
        let cannot = |action: &str, path: &Path, error: std::io::Error| {
            format!("cannot {action} {}: {error}", path.display())
        };
        if let Some(directory) = source.parent() {
            std::fs::create_dir_all(directory)
                .map_err(|error| cannot("create", directory, error))?;
        }
        match std::fs::remove_file(&source) {
            Err(error) if error.kind() != std::io::ErrorKind::NotFound => {
                return Err(cannot("remove", &source, error));
            }
            _ => {}
        }
        let (partial_source, partial_object) = (partial(&source), partial(&object));
        std::fs::write(&partial_source, &text)
            .map_err(|error| cannot("write", &partial_source, error))?;
        let mut command = Command::new(&self.clang);
        command
            .args(COMPILE_FLAGS)
            .arg("-o")
            .arg(&partial_object)
            .arg(&partial_source);
        let compiled = self.run(command);
        if compiled.is_err() {
            // Neither file is worth keeping once the compiler has failed
            let _ = std::fs::remove_file(&partial_source);
            let _ = std::fs::remove_file(&partial_object);
        }
        compiled?;
        std::fs::rename(&partial_object, &object)
            .map_err(|error| cannot("write", &object, error))?;
        std::fs::rename(&partial_source, &source)
            .map_err(|error| cannot("write", &source, error))?;
        Ok(object)
    }

    fn link(&self, objects: &[PathBuf], runtime: &Path, output: &Path) -> Result<(), String> {
        let mut command = Command::new(&self.clang);
        command
            .arg("-o")
            .arg(output)
            .args(objects)
            .arg(runtime)
            .args(SYSTEM_LIBRARIES);
        self.run(command)
    }
}

/// Compiles a program's modules into objects cached under `build`, compiling only those whose
/// IR changed, and links them with the runtime library into an executable.
pub fn executable(program: &NativeProgram, build: &Path, output: &Path) -> Result<(), String> {
    let runtime = runtime_library()?;
    let compiler = Compiler::from_environment();
    let objects = program
        .modules
        .iter()
        .chain([&program.entry])
        .map(|module| compiler.object(module, build))
        .collect::<Result<Vec<_>, _>>()?;
    compiler.link(&objects, &runtime, output)
}
