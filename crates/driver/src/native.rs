// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Native code for `mlisp build`: each module of a program lowered and printed as LLVM IR on
//! its own, with the place under `build/` where its compiled files are cached, and the entry
//! module that runs the program.  The driver touches no file; the command-line tool compiles
//! the IR and keeps the cache.

use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
};

use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_expander::ModuleExports;
use meta_lisp_kernel::{ModuleId, Target};
use meta_lisp_lowering::{BUNDLED_PACKAGE, ModuleName, ModuleSymbols, lower_module};
use meta_lisp_resolver::ResolvedModule;
use meta_lisp_tree::NotationBinding;

use crate::{NATIVE_STACK, Session, bundled, normalized};

/// The package of a project whose manifest names none.
const UNNAMED_PACKAGE: &str = "program";

/// One module's LLVM IR, and the place of its cached files under the `build` directory,
/// without an extension: `source/score` for `source/score.mlisp`, and `bundled/standard/list`
/// for a module of the bundled library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeModule {
    pub cache: PathBuf,
    pub code: String,
}

/// A path with `.` and an extension after it, which keeps any `.` the path already holds.
pub(crate) fn extended(path: &Path, extension: &str) -> PathBuf {
    let mut text = path.as_os_str().to_owned();
    text.push(".");
    text.push(extension);
    PathBuf::from(text)
}

impl NativeModule {
    /// The cached file of the module with an extension, such as `source/score.o`.
    pub fn file(&self, extension: &str) -> PathBuf {
        extended(&self.cache, extension)
    }
}

/// A program as native code: its modules in the order they are initialized, the main module
/// last, and the entry module that initializes them and prints `main`.
#[derive(Clone, Debug)]
pub struct NativeProgram {
    pub modules: Vec<NativeModule>,
    pub entry: NativeModule,
}

impl NativeProgram {
    /// The main module, whose IR `mlisp build --emit-llvm` writes.
    pub fn main(&self) -> &NativeModule {
        self.modules.last().unwrap_or(&self.entry)
    }
}

/// The definitions a module exports.
fn exported(exports: &ModuleExports) -> BTreeSet<meta_lisp_kernel::VariableId> {
    exports
        .values
        .iter()
        .filter_map(|(_, target)| match target {
            Target::Variable(id) => Some(*id),
            _ => None,
        })
        .collect()
}

/// Whether a module exports syntax rules or macros, whose expansions in an importer may name
/// the definitions it hides.
fn shares_hidden(exports: &ModuleExports) -> bool {
    exports
        .notation
        .iter()
        .any(|binding| matches!(binding, NotationBinding::Rule(_)))
        || exports
            .values
            .iter()
            .any(|(_, target)| matches!(target, Target::Macro { .. }))
}

/// A path's components as text, without the extension of the last one.
fn parts(path: &Path) -> Vec<String> {
    path.with_extension("")
        .components()
        .filter_map(|component| match component {
            std::path::Component::Normal(part) => Some(part.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect()
}

impl Session<'_> {
    /// The program whose main module is in a file, as LLVM IR for `mlisp build`: one IR module
    /// per module of the program, and the entry module.  The file is checked but not run; the
    /// modules it imports are compiled as usual, since reading it needs their notation and
    /// macros.
    pub fn native(&self, path: &Path) -> Outcome<NativeProgram> {
        let (id, origin) = self.file_origin(path);
        let source = self.read(&origin, None)?;
        let starting = self.starting_for(&id, &origin)?;
        let main = self.checked(id, source, &starting)?;
        let imports = main
            .expanded
            .imports
            .iter()
            .try_fold(Vec::new(), |order, import| {
                self.initialization_order(import, order)
            })?;
        let imported = imports
            .iter()
            .map(|loaded| (loaded.resolved(), loaded.exports().clone()))
            .collect::<Vec<_>>();
        let modules = imported
            .iter()
            .map(|(resolved, exports)| (resolved, &**exports))
            .chain([(&main.resolved, &main.expanded.exports)])
            .collect::<Vec<_>>();
        // A module's code nests one level for each of its top-level definitions, and lowering
        // and code generation walk it recursively, so they run with room for deep nesting
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(NATIVE_STACK)
                .spawn_scoped(scope, || self.native_modules(&modules))
                .map_err(|error| {
                    Box::new(Diagnostic::error(
                        "internal",
                        format!("the native compiler's thread could not start: {error}"),
                    ))
                })?
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        })
    }

    /// The IR of a program's modules, in the order they are initialized, and of its entry.
    fn native_modules(
        &self,
        modules: &[(&ResolvedModule, &ModuleExports)],
    ) -> Outcome<NativeProgram> {
        let places = modules
            .iter()
            .map(|(resolved, _)| self.native_place(&resolved.id))
            .collect::<Vec<_>>();
        let symbols = modules
            .iter()
            .zip(&places)
            .map(|((resolved, exports), (name, _))| {
                ModuleSymbols::new(resolved, name)
                    .exporting(&exported(exports))
                    .sharing_hidden(shares_hidden(exports))
            })
            .collect::<Vec<_>>();
        let native = modules
            .iter()
            .zip(&places)
            .enumerate()
            .map(|(index, ((resolved, _), (_, cache)))| {
                let earlier = symbols[..index].iter().collect::<Vec<_>>();
                let lowered = lower_module(resolved, &symbols[index], &earlier)?;
                Ok(NativeModule {
                    cache: cache.clone(),
                    code: meta_lisp_code_generation::generate(&lowered)?,
                })
            })
            .collect::<Outcome<Vec<_>>>()?;
        let prefixes = symbols
            .iter()
            .map(ModuleSymbols::prefix)
            .collect::<Vec<_>>();
        let main_cache = places
            .last()
            .map(|(_, cache)| cache.clone())
            .unwrap_or_default();
        let entry = NativeModule {
            cache: extended(&main_cache, "entry"),
            code: meta_lisp_code_generation::generate_entry(
                &prefixes,
                prefixes.len().saturating_sub(1),
            ),
        };
        Ok(NativeProgram {
            modules: native,
            entry,
        })
    }

    /// The name that a module's symbols are built from, and the place of its cached files
    /// under `build/`.  A file of the project is named by its path from the manifest's
    /// directory, and a file outside it by its whole path, cached under `external/`.
    pub(crate) fn native_place(&self, id: &ModuleId) -> (ModuleName, PathBuf) {
        if bundled(id).is_some() {
            let path = id.split('/').collect::<Vec<_>>();
            return (
                ModuleName::new(BUNDLED_PACKAGE, path.iter().copied()),
                Path::new("bundled").join(&**id),
            );
        }
        let package = self.manifest.name.as_deref().unwrap_or(UNNAMED_PACKAGE);
        let file = Path::new(&**id);
        let (path, cache) = match file.strip_prefix(normalized(&self.root)) {
            Ok(relative) => (parts(relative), PathBuf::new()),
            Err(_) => (parts(file), PathBuf::from("external")),
        };
        let cache = path.iter().fold(cache, |cache, part| cache.join(part));
        (ModuleName::new(package, path), cache)
    }
}
