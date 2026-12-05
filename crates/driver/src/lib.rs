// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The driver: the manifest, module paths, the cache of compiled modules, and the pipeline
//! from source text to a value.  It reads source text through `Sources`, so the command-line
//! tool owns the file system and tests can compile programs held in memory.
//!
//! A session that keeps a cache loads each imported module from its interface and code files
//! under `build/` when they are still valid, and compiles it from source otherwise; the files
//! a command names are always compiled from source.  A module is valid while its source and
//! what it can observe of the modules it was compiled against stay the same, so an edit that
//! changes no interface recompiles only the edited module.
//!
//! Modules compile in parallel.  Imports are discovered while a module is read, so a thread
//! that needs a module another thread is compiling waits for it, and a wait that would close a
//! cycle is reported as an import cycle instead of a deadlock.

mod cache;
mod manifest;
mod modules;
mod native;

use std::{
    hash::Hash,
    path::{Component, Path, PathBuf},
    sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError},
};

use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_evaluator::{Abort, CallSite, Context, Environment, Stopped, Value, run, run_groups};
use meta_lisp_expander::{
    ExpandedModule, MacroCall, ModuleExports, ModuleLoader, Starting, expand_module, kernel_exports,
};
use meta_lisp_kernel::{BindingTable, Identifier, ModuleId, Resolution, Target};
use meta_lisp_patterns::{Universe, check_module, module_data};
use meta_lisp_printer::{convert, format};
use meta_lisp_resolver::{Group, ResolvedModule, Term, resolve_module};
use meta_lisp_tree::{NotationScope, Symbol};
use meta_lisp_types::{
    Environment as TypeEnvironment, ModuleTypes, check_module as check_types, kernel_environment,
};
use rayon::prelude::*;

pub use cache::{Cache, CacheFile, CacheReport};
pub use manifest::{ExpansionLimits, Manifest, PreludeChoice};
pub use meta_lisp_printer::Surface;
pub use native::{NativeModule, NativeProgram};

use crate::{
    cache::{CacheState, Code, Digest, Interface, digest},
    modules::{Claim, Modules},
};

/// The module that kernel names come from, which a module may import but which has no code.
const KERNEL: &str = meta_lisp_kernel::KERNEL_MODULE;

/// Where source text comes from.
pub trait Sources: Sync {
    fn read(&self, path: &Path) -> Option<String>;
}

/// Where diagnostics place the modules of the bundled library, which have no file.
const LIBRARY_SOURCES: &str = "<library>/";

/// Library modules that ship inside the tool.
const BUNDLED: &[(&str, &str)] = &[
    (
        "standard/boolean",
        include_str!("../../../library/standard/boolean.mlisp"),
    ),
    (
        "standard/notation",
        include_str!("../../../library/standard/notation.mlisp"),
    ),
    (
        "standard/prelude",
        include_str!("../../../library/standard/prelude.mlisp"),
    ),
    (
        "standard/packages",
        include_str!("../../../library/standard/packages.mlisp"),
    ),
    (
        "standard/float",
        include_str!("../../../library/standard/float.mlisp"),
    ),
    (
        "standard/syntax",
        include_str!("../../../library/standard/syntax.mlisp"),
    ),
    (
        "standard/form",
        include_str!("../../../library/standard/form.mlisp"),
    ),
    (
        "standard/symbols",
        include_str!("../../../library/standard/symbols.mlisp"),
    ),
    (
        "lisp/variadic",
        include_str!("../../../library/lisp/variadic.mlisp"),
    ),
    (
        "lisp/notation",
        include_str!("../../../library/lisp/notation.mlisp"),
    ),
    (
        "lisp/lisp",
        include_str!("../../../library/lisp/lisp.mlisp"),
    ),
];

/// The stack that compiling a program needs room for.  Reading, expansion, checking, lowering
/// and code generation walk a program's trees recursively, so each level of nesting in the
/// source takes a few kilobytes of stack, and the few megabytes of a main thread hold only
/// about 2,000 levels.  The memory is reserved, not used, until the nesting needs it.
pub const STACK: usize = 1 << 30;

/// Runs `work` on a thread with a stack of [`STACK`] bytes and returns its result, or the error
/// of a system that cannot start such a thread.  A panic in `work` continues in the caller.
///
/// # Errors
///
/// The error says why the thread could not start.
pub fn with_large_stack<T: Send>(work: impl FnOnce() -> T + Send) -> std::io::Result<T> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, work)
            .map(|thread| {
                thread
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
    })
}

/// The starting scope of a project with `prelude = "lisp"`: the standard prelude's values with
/// the Lisp layer's notation, and the bundled packages by name.  It is not a module of its own.
const LISP_PRELUDE: &str = "lisp/prelude";

/// The starting scope of the Lisp layer itself: the kernel and the standard prelude's values.
const LISP_STARTING: &str = "lisp/starting";

/// The starting scope of a project with `prelude = "standard"`: the standard prelude's values
/// and notation, with the shorthand spellings of its symbols and the bundled packages by name.
const STANDARD_STARTING: &str = "standard/starting";

/// The starting scope of a module of the bundled library written in the standard surface, such
/// as the Lisp layer's variadic operators: the standard starting scope without the packages,
/// which import the Lisp layer and so cannot be in scope while it is compiled.
const LIBRARY_STARTING: &str = "standard/library-starting";

/// The modules a combined starting scope is made of, or `None` for a module.
fn combined_parts(id: &str) -> Option<&'static [&'static str]> {
    match id {
        LISP_PRELUDE => Some(&[
            "standard/prelude",
            "standard/notation",
            "lisp/notation",
            "standard/symbols",
            "standard/packages",
        ]),
        LISP_STARTING => Some(&["standard/prelude"]),
        LIBRARY_STARTING => Some(&["standard/prelude", "standard/notation", "standard/symbols"]),
        STANDARD_STARTING => Some(&[
            "standard/prelude",
            "standard/notation",
            "standard/symbols",
            "standard/packages",
        ]),
        _ => None,
    }
}

/// A module that has been read, resolved and checked, but not evaluated.
struct Checked {
    expanded: ExpandedModule,
    resolved: ResolvedModule,
    types: ModuleTypes,
    /// What checking added to the type environment the module started from
    added_types: TypeEnvironment,
    /// The warnings about the module from every stage
    warnings: Vec<Diagnostic>,
}

/// A module compiled from source, with what its cached files hold.
struct Compilation {
    compiled: Arc<CompiledModule>,
    interface: Interface,
    code: Code,
}

/// The identifier and origin of a module of the bundled library, by its name.
fn library_origin(name: &str) -> Outcome<(ModuleId, Origin)> {
    BUNDLED
        .iter()
        .find(|(path, _)| *path == name)
        .map(|(path, _)| (Symbol::from(*path), Origin::Bundled(path)))
        .ok_or_else(|| {
            Box::new(
                Diagnostic::error(
                    "missing-module",
                    format!("the library has no module `{name}`"),
                )
                .with_note(format!(
                    "its modules are {}",
                    BUNDLED
                        .iter()
                        .map(|(path, _)| format!("`{path}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )),
            )
        })
}

fn bundled(name: &str) -> Option<&'static str> {
    BUNDLED
        .iter()
        .find(|(path, _)| *path == name)
        .map(|(_, text)| *text)
}

/// A module after every stage.
#[derive(Debug)]
pub struct CompiledModule {
    pub expanded: ExpandedModule,
    pub resolved: ResolvedModule,
    pub types: ModuleTypes,
    pub exports: Arc<ModuleExports>,
    pub value: Value,
}

/// The result of compiling one module, shared by everything that imports it.
pub type Compiled = Result<Arc<CompiledModule>, Box<Diagnostic>>;

/// A module that has been read, resolved and checked, but not run.
#[derive(Debug)]
pub struct CheckedModule {
    pub expanded: ExpandedModule,
    pub resolved: ResolvedModule,
    pub types: ModuleTypes,
}

/// A module as a session keeps it for its importers, compiled from source or loaded from the
/// cache.  Its exports hold the table its importers resolve against.
pub(crate) struct LoadedModule {
    interface: Interface,
    code: Code,
    /// The module's own top-level bindings as one table, which the tables of its importers are
    /// made from
    table: meta_lisp_kernel::BindingTable,
    /// The hash of what importers can observe of the module's interface, which their keys
    /// record, or `None` when the session keeps no cache or the module could not be encoded
    observable: Option<Digest>,
    /// The hash of the code that the module's macros can run, its own and that of every
    /// module it imports, which the keys of the modules that ran its macros record
    reachable_code: Option<Digest>,
    /// The modules it imports and those they import, each once and in the order a program
    /// initializes them, whose own tables begin the table its importers resolve against
    included: Vec<ModuleId>,
    /// Every stage of a module compiled from source by this session
    compiled: Option<Arc<CompiledModule>>,
}

impl LoadedModule {
    fn id(&self) -> &ModuleId {
        &self.interface.exports.id
    }

    fn exports(&self) -> &Arc<ModuleExports> {
        &self.interface.exports
    }

    /// The module's resolved terms, as lowering and the pattern checker read them, with the
    /// table its exports hold, which resolves every name its terms were resolved from.
    fn resolved(&self) -> ResolvedModule {
        ResolvedModule {
            id: self.id().clone(),
            groups: self.code.groups.clone(),
            body: self.code.body.clone(),
            bindings: self.interface.exports.bindings.clone(),
        }
    }
}

/// A module as importers see it, or the reason it could not be compiled.
pub(crate) type Loaded = Result<Arc<LoadedModule>, Box<Diagnostic>>;

/// Where a module's text comes from.
#[derive(Clone)]
enum Origin {
    Bundled(&'static str),
    File(PathBuf),
}

/// One compilation: the project's settings and every module compiled so far.
pub struct Session<'sources> {
    root: PathBuf,
    manifest: Manifest,
    sources: &'sources dyn Sources,
    modules: Mutex<Modules>,
    finished: Condvar,
    runtime: Mutex<Context>,
    /// Constructors of every data type compiled so far
    universe: Mutex<Universe>,
    /// Types of everything compiled so far
    types: Mutex<TypeEnvironment>,
    /// Warnings about every module checked so far
    warnings: Mutex<Vec<Diagnostic>>,
    /// Where compiled modules are read from, when the session keeps a cache
    cache: Option<&'sources dyn Cache>,
    caching: Mutex<CacheState>,
    /// The starting scopes made of several modules, by name, each made once
    combined: Mutex<std::collections::HashMap<String, Arc<ModuleExports>>>,
}

/// A fault of the driver itself.
pub(crate) fn internal(message: String) -> Box<Diagnostic> {
    Box::new(Diagnostic::error("internal", message))
}

fn abort_diagnostic(abort: Abort) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::error("abort", format!("evaluation aborted: {}", abort.message))
            .at_optional(abort.span),
    )
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A path with `.` and `..` components folded away, without touching the file system.
fn normalized(path: &Path) -> PathBuf {
    path.components()
        .fold(PathBuf::new(), |normal, component| match component {
            Component::ParentDir => normal.parent().map(Path::to_path_buf).unwrap_or(normal),
            Component::CurDir => normal,
            other => normal.join(other),
        })
}

fn module_id(path: &Path) -> ModuleId {
    Symbol::from(path.to_string_lossy().as_ref())
}

/// The relative import path from the module in one file to the module in another, as
/// `./helpers` or `../library/helpers`, with `/` between its parts on every system, or `None`
/// when no relative path leads there, as from one drive to another.
fn relative_import(importer: &Path, module: &Path) -> Option<String> {
    let directory = importer.parent()?.components().collect::<Vec<_>>();
    let target = module.with_extension("");
    let target = target.components().collect::<Vec<_>>();
    let shared = directory
        .iter()
        .zip(&target)
        .take_while(|(first, second)| first == second)
        .count();
    let parts = target[shared..]
        .iter()
        .map(|component| match component {
            Component::Normal(part) => part.to_str().map(str::to_owned),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    (shared > 0 && !parts.is_empty()).then(|| {
        let up = directory.len() - shared;
        let prefix = if up == 0 {
            "./".to_owned()
        } else {
            "../".repeat(up)
        };
        prefix + &parts.join("/")
    })
}

impl<'sources> Session<'sources> {
    pub fn new(
        root: impl Into<PathBuf>,
        manifest: Manifest,
        sources: &'sources dyn Sources,
    ) -> Self {
        Self {
            // Module paths are normalized, so the root must be too for paths to be shown
            // relative to it
            root: normalized(&root.into()),
            manifest,
            sources,
            modules: Mutex::new(Modules::default()),
            finished: Condvar::new(),
            runtime: Mutex::new(Context::default()),
            universe: Mutex::new(Universe::kernel()),
            types: Mutex::new(kernel_environment()),
            warnings: Mutex::new(Vec::new()),
            cache: None,
            caching: Mutex::new(CacheState::default()),
            combined: Mutex::new(std::collections::HashMap::new()),
        }
    }

    /// The session that loads imported modules from the cache when their files are still
    /// valid, and produces the files of every module it compiles from source.
    pub fn with_cache(self, cache: &'sources dyn Cache) -> Self {
        Self {
            cache: Some(cache),
            ..self
        }
    }

    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    /// The cache files of every module compiled from source so far, which the command-line
    /// tool writes under `build/`.  A session without a cache produces none.
    pub fn cache_files(&self) -> Vec<CacheFile> {
        self.caching().written.clone()
    }

    /// Which modules came from the cache and which were compiled from source.
    pub fn cache_report(&self) -> CacheReport {
        let report = self.caching().report.clone();
        let sorted = |modules: Vec<ModuleId>| {
            let mut sorted = modules;
            sorted.sort();
            sorted
        };
        CacheReport {
            loaded: sorted(report.loaded),
            compiled: sorted(report.compiled),
        }
    }

    fn caching(&self) -> MutexGuard<'_, CacheState> {
        lock(&self.caching)
    }

    /// The warnings about every module checked so far, by file and position.
    pub fn warnings(&self) -> Vec<Diagnostic> {
        let warnings = lock(&self.warnings).clone();
        let mut sorted = warnings;
        sorted.sort_by_key(|warning| {
            warning
                .span
                .as_ref()
                .map(|span| (span.source().path().to_owned(), span.start()))
        });
        sorted
    }

    /// Compiles, checks and evaluates the module in a file, from source whatever the cache
    /// holds.
    pub fn compile_file(&self, path: &Path) -> Compiled {
        let (id, origin) = self.file_origin(path);
        self.caching().from_source.insert(id.clone());
        let loaded = self.module(&id, origin.clone(), None, None)?;
        match &loaded.compiled {
            Some(compiled) => Ok(compiled.clone()),
            // Loaded from the cache before, as an import, so compiled again for its stages
            None => {
                let source = self.read(&origin, None)?;
                let starting = self.starting_for(&id, &origin)?;
                self.compile(id, source, &starting)
                    .map(|compilation| compilation.compiled)
            }
        }
    }

    /// Reads, expands, resolves and checks the module in a file without running it, as an
    /// editor checks a file after each change.  The modules it imports are compiled and run as
    /// usual, since reading it needs their notation and their macros.
    pub fn check_file(&self, path: &Path) -> Outcome<CheckedModule> {
        let (id, origin) = self.file_origin(path);
        self.caching().from_source.insert(id.clone());
        let source = self.read(&origin, None)?;
        let starting = self.starting_for(&id, &origin)?;
        self.checked(id, source, &starting)
            .map(|checked| CheckedModule {
                expanded: checked.expanded,
                resolved: checked.resolved,
                types: checked.types,
            })
    }

    /// The notation that the module in a file reads its first line with, which is that of
    /// the prelude it starts in, as an editor needs it to read a file that does not check.
    pub fn starting_notation(&self, path: &Path) -> Outcome<NotationScope> {
        let (id, origin) = self.file_origin(path);
        self.starting_for(&id, &origin)
            .map(|starting| meta_lisp_expander::starting_notation(&starting))
    }

    /// The name that diagnostics give the source file at a path: the path relative to the
    /// project's root, or the whole path for a file outside the project.
    pub fn source_name(&self, path: &Path) -> String {
        self.display_path(&normalized(&self.root.join(path)))
    }

    /// The path of the source file that diagnostics give a name, the reverse of
    /// [`Session::source_name`], or `None` for a module of the bundled library, which has no
    /// file.
    pub fn source_path(&self, name: &str) -> Option<PathBuf> {
        (!name.starts_with(LIBRARY_SOURCES)).then(|| self.root.join(name))
    }

    /// Expands the module in a file without checking or evaluating it, as `mlisp expand` and
    /// surface conversion need.  The modules it imports are compiled as usual, since reading
    /// it needs their notation and their macros.
    pub fn expand_file(&self, path: &Path) -> Outcome<ExpandedModule> {
        let (id, origin) = self.file_origin(path);
        let source = self.read(&origin, None)?;
        self.expand_source(&id, &origin, source)
    }

    /// Expands a module of the bundled library, such as `standard/prelude`, as `mlisp expand
    /// --library` prints it.
    pub fn expand_library(&self, name: &str) -> Outcome<ExpandedModule> {
        let (id, origin) = library_origin(name)?;
        let source = self.read(&origin, None)?;
        self.expand_source(&id, &origin, source)
    }

    /// The module in a file as explicitly typed kernel terms, as `mlisp expand --typed` prints
    /// them.  The file is resolved and type checked but not run; the modules it imports are
    /// compiled as usual.
    pub fn typed_file(&self, path: &Path) -> Outcome<String> {
        let (id, origin) = self.file_origin(path);
        self.typed(id, &origin)
    }

    /// A module of the bundled library as explicitly typed kernel terms.
    pub fn typed_library(&self, name: &str) -> Outcome<String> {
        let (id, origin) = library_origin(name)?;
        self.typed(id, &origin)
    }

    fn typed(&self, id: ModuleId, origin: &Origin) -> Outcome<String> {
        let source = self.read(origin, None)?;
        let starting = self.starting_for(&id, origin)?;
        let checked = self.checked(id, source, &starting)?;
        Ok(checked.types.elaboration.certificate())
    }

    /// The modules to initialize before a program's main module: `order` with a module and the
    /// modules it imports, every import before its importer.
    fn initialization_order(
        &self,
        id: &ModuleId,
        order: Vec<Arc<LoadedModule>>,
    ) -> Outcome<Vec<Arc<LoadedModule>>> {
        if &**id == KERNEL || order.iter().any(|loaded| loaded.id() == id) {
            return Ok(order);
        }
        if let Some(parts) = combined_parts(id) {
            return parts.iter().try_fold(order, |order, part| {
                self.initialization_order(&Symbol::from(*part), order)
            });
        }
        let loaded = match lock(&self.modules).done(id).cloned() {
            Some(loaded) => loaded?,
            None => {
                return Err(Box::new(Diagnostic::error(
                    "internal",
                    format!("the module `{id}` was imported but never compiled"),
                )));
            }
        };
        let order = loaded
            .interface
            .imports
            .iter()
            .try_fold(order, |order, import| {
                self.initialization_order(import, order)
            })?;
        Ok(order.into_iter().chain([loaded]).collect())
    }

    /// A file printed in a surface, for a project whose prelude reads that surface.
    pub fn convert_file(&self, path: &Path, surface: Surface) -> Outcome<String> {
        convert(&self.expand_file(path)?, surface)
    }

    /// A file formatted in the surface its project's prelude reads.
    pub fn format_file(&self, path: &Path) -> Outcome<String> {
        let (id, origin) = self.file_origin(path);
        self.formatted(&id, &origin, self.own_surface()?)
    }

    fn file_origin(&self, path: &Path) -> (ModuleId, Origin) {
        let path = normalized(&self.root.join(path));
        (module_id(&path), Origin::File(path))
    }

    fn expand_source(
        &self,
        id: &ModuleId,
        origin: &Origin,
        source: Arc<SourceFile>,
    ) -> Outcome<ExpandedModule> {
        let starting = self.starting_for(id, origin)?;
        expand_module(id.clone(), source, &starting, self)
    }

    /// The surface the project's prelude reads, which formatting keeps.
    fn own_surface(&self) -> Outcome<Surface> {
        match self.manifest.prelude {
            PreludeChoice::Standard => Ok(Surface::Standard),
            PreludeChoice::Lisp => Ok(Surface::Lisp),
            PreludeChoice::None | PreludeChoice::Path(_) => Err(Box::new(
                Diagnostic::error(
                    "no-surface",
                    "formatting needs a project whose prelude is \"standard\" or \"lisp\"",
                )
                .with_note("a project with its own prelude has no surface the formatter knows"),
            )),
        }
    }

    /// A module formatted in a surface.  The result is expanded again and must give the same
    /// kernel terms as the module, so formatting never changes what a module means; a
    /// difference is a fault of the formatter, reported instead of written.
    fn formatted(&self, id: &ModuleId, origin: &Origin, surface: Surface) -> Outcome<String> {
        self.formatted_source(id, origin, self.read(origin, None)?, surface)
    }

    fn formatted_source(
        &self,
        id: &ModuleId,
        origin: &Origin,
        source: Arc<SourceFile>,
        surface: Surface,
    ) -> Outcome<String> {
        let expanded = self.expand_source(id, origin, source.clone())?;
        let text = format(&expanded, surface, self.manifest.format)?;
        let fault = |detail: String| {
            Box::new(
                Diagnostic::error(
                    "format-fault",
                    format!(
                        "formatting `{}` would change it, so it was left alone",
                        source.path()
                    ),
                )
                .with_note(detail)
                .with_hint("this is a fault of the formatter; please report it with the file"),
            )
        };
        let again = self
            .expand_source(id, origin, SourceFile::new(source.path(), text.as_str()))
            .map_err(|diagnostic| {
                fault(format!(
                    "the formatted text does not read: {}",
                    diagnostic.message
                ))
            })?;
        if kernel_terms(&again) == kernel_terms(&expanded) {
            Ok(text)
        } else {
            Err(fault(
                "the formatted text expands to different kernel terms".to_owned(),
            ))
        }
    }

    /// Compiles several files in parallel, each from source.  The prelude is compiled once,
    /// before them.
    pub fn compile_files(&self, paths: &[PathBuf]) -> Vec<(PathBuf, Compiled)> {
        // Every file is named before any is compiled, so that none is loaded from the cache
        // as an import of another
        self.caching()
            .from_source
            .extend(paths.iter().map(|path| self.file_origin(path).0));
        match self.user_starting() {
            Err(error) => paths
                .iter()
                .map(|path| (path.clone(), Err(error.clone())))
                .collect(),
            Ok(_) => paths
                .par_iter()
                .map(|path| (path.clone(), self.compile_file(path)))
                .collect(),
        }
    }

    /// Compiles a module that is not on disk, such as a test program.
    pub fn compile_text(&self, name: &str, text: &str) -> Compiled {
        let starting = self.user_starting()?;
        self.compile(Symbol::from(name), SourceFile::new(name, text), &starting)
            .map(|compilation| compilation.compiled)
    }

    fn display_path(&self, path: &Path) -> String {
        path.strip_prefix(&self.root)
            .unwrap_or(path)
            .to_string_lossy()
            .into_owned()
    }

    fn prelude_origin(&self) -> Option<(ModuleId, Origin)> {
        match &self.manifest.prelude {
            PreludeChoice::None => None,
            PreludeChoice::Standard | PreludeChoice::Lisp => Some((
                Symbol::from("standard/prelude"),
                Origin::Bundled("standard/prelude"),
            )),
            PreludeChoice::Path(path) => {
                let path = normalized(&self.root.join(path));
                Some((module_id(&path), Origin::File(path)))
            }
        }
    }

    fn bundled_module(&self, name: &'static str) -> Loaded {
        self.module(&Symbol::from(name), Origin::Bundled(name), None, None)
    }

    /// The exports of a starting scope made of several modules, by its name.  Every module
    /// that starts in it asks for it, so it is made once and kept, since joining the tables of
    /// its modules takes time in proportion to their size.
    fn combined_starting(&self, id: &str) -> Outcome<Arc<ModuleExports>> {
        let kept = lock(&self.combined).get(id).cloned();
        match kept {
            Some(exports) => Ok(exports),
            // Made without the lock held, since making it can compile the modules it is
            // made of
            None => {
                let exports = self.make_combined_starting(id)?;
                Ok(lock(&self.combined)
                    .entry(id.to_owned())
                    .or_insert(exports)
                    .clone())
            }
        }
    }

    fn make_combined_starting(&self, id: &str) -> Outcome<Arc<ModuleExports>> {
        match id {
            STANDARD_STARTING | LIBRARY_STARTING => {
                let standard = self.bundled_module("standard/prelude")?;
                let notation = self.bundled_module("standard/notation")?;
                let symbols = self.bundled_module("standard/symbols")?;
                let packages = match id {
                    STANDARD_STARTING => Some(self.bundled_module("standard/packages")?),
                    _ => None,
                };
                let parts = [standard.exports(), notation.exports(), symbols.exports()]
                    .into_iter()
                    .chain(packages.as_ref().map(|packages| packages.exports()))
                    .map(AsRef::as_ref)
                    .collect::<Vec<_>>();
                Ok(Arc::new(combined(
                    id,
                    &parts,
                    notation
                        .exports()
                        .notation
                        .iter()
                        .chain(&standard.exports().notation)
                        .cloned()
                        .chain(symbol_aliases(symbols.exports()))
                        .collect(),
                )))
            }
            LISP_PRELUDE => {
                let standard = self.bundled_module("standard/prelude")?;
                let notation = self.bundled_module("standard/notation")?;
                let lisp = self.bundled_module("lisp/notation")?;
                let symbols = self.bundled_module("standard/symbols")?;
                let packages = self.bundled_module("standard/packages")?;
                // The standard notation comes first, as when a standard-surface file opens
                // the Lisp layer: the layer hides its tokens and rules, and its fixities stay
                // with their spellings for surface conversion
                Ok(Arc::new(combined(
                    LISP_PRELUDE,
                    &[
                        standard.exports(),
                        notation.exports(),
                        lisp.exports(),
                        symbols.exports(),
                        packages.exports(),
                    ],
                    notation
                        .exports()
                        .notation
                        .iter()
                        .chain(&standard.exports().notation)
                        .chain(&lisp.exports().notation)
                        .cloned()
                        .chain(symbol_aliases(symbols.exports()))
                        .collect(),
                )))
            }
            LISP_STARTING => {
                let standard = self.bundled_module("standard/prelude")?;
                Ok(Arc::new(combined(
                    LISP_STARTING,
                    &[&kernel_exports(), standard.exports()],
                    Vec::new(),
                )))
            }
            other => Err(internal(format!("`{other}` is not a starting scope"))),
        }
    }

    /// The exports of a module or starting scope by its identifier, as the bindings that open
    /// it are made again from, or `None` when it is not compiled.
    fn exports_by_id(&self, id: &ModuleId) -> Option<Arc<ModuleExports>> {
        match &**id {
            KERNEL => Some(Arc::new(kernel_exports())),
            combined if combined_parts(combined).is_some() => self.combined_starting(combined).ok(),
            _ => lock(&self.modules)
                .done(id)?
                .as_ref()
                .ok()
                .map(|loaded| loaded.exports().clone()),
        }
    }

    /// The standard prelude with the shorthand spellings of its symbols, which a module of
    /// the standard surface starts in.
    fn standard_starting(&self) -> Outcome<Starting> {
        self.combined_starting(STANDARD_STARTING)
            .map(Starting::Prelude)
    }

    /// The starting scope of the project's own modules.
    fn user_starting(&self) -> Outcome<Starting> {
        match (&self.manifest.prelude, self.prelude_origin()) {
            (_, None) => Ok(Starting::Kernel),
            (PreludeChoice::Standard, _) => self.standard_starting(),
            (PreludeChoice::Lisp, _) => self.combined_starting(LISP_PRELUDE).map(Starting::Prelude),
            (_, Some((id, origin))) => self
                .module(&id, origin, None, None)
                .map(|prelude| Starting::Prelude(prelude.exports().clone())),
        }
    }

    /// The starting scope of a module: the kernel for the prelude and the bundled library,
    /// with the standard values as well for the Lisp layer, and the prelude for everything
    /// else.
    fn starting_for(&self, id: &ModuleId, origin: &Origin) -> Outcome<Starting> {
        let is_prelude = self
            .prelude_origin()
            .is_some_and(|(prelude, _)| prelude == *id);
        match origin {
            Origin::Bundled("lisp/notation") => {
                self.combined_starting(LISP_STARTING).map(Starting::Prelude)
            }
            // The variadic operators are written in the standard surface
            Origin::Bundled("lisp/variadic") => self
                .combined_starting(LIBRARY_STARTING)
                .map(Starting::Prelude),
            Origin::Bundled(_) => Ok(Starting::Kernel),
            Origin::File(_) if is_prelude => Ok(Starting::Kernel),
            Origin::File(_) => self.user_starting(),
        }
    }

    /// The compiled module, compiling it first unless it is done or another thread is
    /// compiling it, in which case this thread waits.
    fn module(
        &self,
        id: &ModuleId,
        origin: Origin,
        importer: Option<&ModuleId>,
        span: Option<Span>,
    ) -> Loaded {
        let claim = {
            let mut guard = lock(&self.modules);
            if guard.must_wait(id, importer) {
                if let Some(waiter) = importer {
                    guard.start_waiting(waiter, id, span.as_ref());
                }
                guard = self
                    .finished
                    .wait_while(guard, |modules| modules.must_wait(id, importer))
                    .unwrap_or_else(PoisonError::into_inner);
                if let Some(waiter) = importer {
                    guard.stop_waiting(waiter);
                }
            }
            guard.claim(id, importer, span.as_ref())
        };
        match claim {
            Claim::Done(compiled) => compiled,
            Claim::Cycle(cycle) => Err(Box::new(
                cycle
                    .iter()
                    .fold(
                        Diagnostic::error("import-cycle", "these imports form a cycle")
                            .at_optional(span),
                        |diagnostic, (module, import)| {
                            diagnostic.with_note(match import {
                                Some(import) => format!(
                                    "{}, line {}: {}",
                                    import.source().path(),
                                    import.location().line,
                                    import.text()
                                ),
                                None => format!("{module} imports the next module"),
                            })
                        },
                    )
                    .with_note(
                        "a file cannot be read until the notation of every module it opens is \
                         known, so imports cannot form a cycle",
                    )
                    .with_hint(
                        "move what these files share into a new file that each of them imports",
                    ),
            )),
            Claim::Compile => {
                let loaded = self.load_or_compile(id, &origin, span);
                lock(&self.modules).finish(id, loaded.clone());
                self.finished.notify_all();
                loaded
            }
        }
    }

    /// A module loaded from the cache when its files there are still valid, and compiled
    /// from source otherwise.
    fn load_or_compile(&self, id: &ModuleId, origin: &Origin, span: Option<Span>) -> Loaded {
        let source = self.read(origin, span)?;
        let starting = self.starting_for(id, origin)?;
        let cached = self
            .cache
            .filter(|_| !self.caching().from_source.contains(id))
            .and_then(|cache| self.cached(cache, id, &source, &starting));
        match cached {
            Some(cached) => self.install(id, cached),
            None => self.compile_and_keep(id, source, &starting),
        }
    }

    /// A module's source text, which `span`, the import that names the module, is blamed for
    /// when it cannot be read.
    fn read(&self, origin: &Origin, span: Option<Span>) -> Outcome<Arc<SourceFile>> {
        let (display, text) = match origin {
            Origin::Bundled(name) => (
                format!("{LIBRARY_SOURCES}{name}.mlisp"),
                bundled(name).map(str::to_owned),
            ),
            Origin::File(path) => (self.display_path(path), self.sources.read(path)),
        };
        let text = text.ok_or_else(|| {
            Box::new(
                Diagnostic::error("missing-module", format!("cannot read `{display}`"))
                    .at_optional(span),
            )
        })?;
        let source = SourceFile::new(display, text);
        if self.cache.is_some() {
            self.caching().sources.insert(
                source.path().to_owned(),
                (digest(source.text().as_bytes()), source.clone()),
            );
        }
        Ok(source)
    }

    fn compile(
        &self,
        id: ModuleId,
        source: Arc<SourceFile>,
        starting: &Starting,
    ) -> Outcome<Compilation> {
        let Checked {
            expanded,
            resolved,
            types,
            added_types,
            warnings,
        } = self.checked(id.clone(), source, starting)?;
        let value = self.evaluate(&id, &resolved.groups, &resolved.body)?;
        let exports = Arc::new(expanded.exports.clone());
        let interface = Interface {
            exports: exports.clone(),
            bindings: expanded.module_bindings.clone(),
            imports: expanded.imports.clone(),
            types: added_types,
            record: types.record.clone(),
            warnings,
        };
        let code = Code::of(&resolved);
        Ok(Compilation {
            compiled: Arc::new(CompiledModule {
                expanded,
                resolved,
                types,
                exports,
                value,
            }),
            interface,
            code,
        })
    }

    /// Runs a module's code, adding its top-level definitions to the globals that macros and
    /// later modules see, and returns its value.
    fn evaluate(&self, id: &ModuleId, groups: &[Group], body: &Term) -> Outcome<Value> {
        let context = lock(&self.runtime).clone();
        let environment =
            run_groups(groups, Environment::new(), &context).map_err(abort_diagnostic)?;
        let value = run(body, environment.clone(), &context).map_err(abort_diagnostic)?;
        let mut runtime = lock(&self.runtime);
        let modules = runtime.modules.update(id.clone(), value.clone());
        let globals = runtime.globals.clone().union(environment);
        *runtime = Context {
            modules,
            globals,
            call_site: None,
            deepest_continuation: runtime.deepest_continuation.clone(),
        };
        Ok(value)
    }

    /// A module read, resolved, type checked and checked for missing and unreachable clauses.
    fn checked(
        &self,
        id: ModuleId,
        source: Arc<SourceFile>,
        starting: &Starting,
    ) -> Outcome<Checked> {
        let expanded = expand_module(id.clone(), source, starting, self)?;
        let resolved = resolve_module(id.clone(), &expanded.body, &expanded.exports.bindings)?;
        let known_types = lock(&self.types).clone();
        // Checked terms carry the delays and forces of laziness, which every later stage reads
        let (types, resolved) = check_types(&resolved, &expanded.exports.values, &known_types)?;
        let added_types = added_types(&types.environment, &known_types);
        {
            let mut environment = lock(&self.types);
            *environment = environment
                .union(&types.environment)
                .with_module(id.clone(), types.record.clone());
        }
        let universe = lock(&self.universe).with_data(&module_data(&resolved));
        let (errors, warnings): (Vec<_>, Vec<_>) = check_module(&resolved, &universe)
            .into_iter()
            .partition(Diagnostic::is_error);
        if let Some(problem) = errors.into_iter().next() {
            return Err(Box::new(problem));
        }
        *lock(&self.universe) = universe;
        let warnings = expanded
            .warnings
            .iter()
            .cloned()
            .chain(warnings)
            .collect::<Vec<_>>();
        lock(&self.warnings).extend(warnings.iter().cloned());
        Ok(Checked {
            expanded,
            resolved,
            types,
            added_types,
            warnings,
        })
    }

    /// The module an import path names from a module, compiled or loaded first if need be.
    fn import(&self, path: &str, importer: &ModuleId, span: Option<Span>) -> Loaded {
        // A module named by its identifier, as an `open` of a bound import names it
        let finished = lock(&self.modules).done(&Symbol::from(path)).cloned();
        if let Some(loaded) = finished {
            return loaded;
        }
        let (id, origin) = self.locate(path, importer).ok_or_else(|| {
            Box::new(
                Diagnostic::error("missing-module", format!("no module `{path}` can be found"))
                    .at_optional(span.clone()),
            )
        })?;
        self.module(&id, origin, Some(importer), span)
    }

    /// Where an import path leads from a module.
    fn locate(&self, path: &str, importer: &ModuleId) -> Option<(ModuleId, Origin)> {
        let with_extension = format!("{path}.mlisp");
        if path.starts_with("./") || path.starts_with("../") {
            let directory = Path::new(&**importer)
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_else(|| self.root.clone());
            let file = normalized(&directory.join(&with_extension));
            return Some((module_id(&file), Origin::File(file)));
        }
        if let Some(name) = BUNDLED
            .iter()
            .map(|(name, _)| *name)
            .find(|name| *name == path)
        {
            return Some((Symbol::from(name), Origin::Bundled(name)));
        }
        self.manifest
            .source_directories
            .iter()
            .map(|directory| normalized(&self.root.join(directory).join(&with_extension)))
            .find(|file| self.sources.read(file).is_some())
            .map(|file| (module_id(&file), Origin::File(file)))
    }
}

impl ModuleLoader for Session<'_> {
    fn load(
        &self,
        path: &str,
        importer: &ModuleId,
        span: Option<Span>,
    ) -> Outcome<Arc<ModuleExports>> {
        if path == KERNEL {
            return Ok(Arc::new(kernel_exports()));
        }
        let loaded = self.import(path, importer, span)?;
        if self.cache.is_some() {
            let load = (path.to_owned(), loaded.id().clone());
            let mut caching = self.caching();
            let loads = caching.loads.entry(importer.clone()).or_default();
            if !loads.contains(&load) {
                loads.push(load);
            }
        }
        Ok(loaded.exports().clone())
    }

    fn run_macro(
        &self,
        importer: &ModuleId,
        module: &ModuleId,
        function: meta_lisp_kernel::VariableId,
        call: MacroCall,
        span: Option<Span>,
    ) -> Outcome<meta_lisp_tree::Syntax> {
        // What the macro builds depends on the code it runs, which the importer's cache key
        // must therefore cover
        if self.cache.is_some() {
            let mut caching = self.caching();
            let ran = caching.macros.entry(importer.clone()).or_default();
            if !ran.contains(module) {
                ran.push(module.clone());
            }
        }
        let defining = lock(&self.modules).done(module).cloned();
        let scopes = match defining {
            Some(Ok(loaded)) => loaded.exports().final_scopes.clone(),
            _ => meta_lisp_tree::ScopeSet::empty(),
        };
        let context = Context {
            call_site: Some(Arc::new(CallBindings {
                bindings: call.bindings.clone(),
                defining: scopes.clone(),
            })),
            ..lock(&self.runtime).clone()
        };
        let function = context.globals.get(&function).ok_or_else(|| {
            Box::new(
                Diagnostic::error("internal", "the macro's function has no value")
                    .at_optional(span.clone()),
            )
        })?;
        // The context and the fixed arguments come first, and the rest as one list
        let rest = call.rest.map(|trees| {
            trees.into_iter().rev().fold(
                Value::kernel(meta_lisp_kernel::KernelConstructor::Nil, Vec::new()),
                |list, tree| {
                    Value::kernel(
                        meta_lisp_kernel::KernelConstructor::Cons,
                        vec![Value::Syntax(tree), list],
                    )
                },
            )
        });
        let arguments = call
            .context
            .into_iter()
            .chain(call.fixed)
            .map(Value::Syntax)
            .chain(rest)
            .collect();
        match meta_lisp_evaluator::apply_value(
            function,
            arguments,
            &context,
            self.manifest.expansion.steps,
        ) {
            // Names a macro builds from text resolve where the macro is defined
            Ok(Value::Syntax(tree)) => Ok(tree.with_scopes_where_missing(&scopes)),
            Ok(other) => Err(Box::new(
                Diagnostic::error(
                    "macro-result",
                    format!("a macro must build a syntax tree, but this one returned {other}"),
                )
                .at_optional(span),
            )),
            Err(Stopped::Aborted(abort)) => Err(Box::new(
                Diagnostic::error("macro-abort", format!("a macro aborted: {}", abort.message))
                    .at_optional(span.or(abort.span)),
            )),
            Err(Stopped::OutOfSteps(steps)) => Err(Box::new(
                Diagnostic::error(
                    "expansion-limit",
                    format!("a macro ran for {steps} evaluator steps without finishing"),
                )
                .at_optional(span)
                .with_hint(
                    "raise or turn off `step-limit` in the `[expansion]` table of mlisp.toml",
                ),
            )),
        }
    }

    fn is_bundled(&self, module: &ModuleId) -> bool {
        bundled(module).is_some()
    }

    fn import_path(&self, module: &ModuleId, importer: &ModuleId) -> Symbol {
        match bundled(module) {
            Some(_) => module.clone(),
            None => relative_import(Path::new(&**importer), Path::new(&**module))
                .map_or_else(|| module.clone(), |path| Symbol::from(path.as_str())),
        }
    }

    fn depth_limit(&self) -> Option<usize> {
        self.manifest.expansion.depth
    }
}

/// What checking a module added to the type environment it started from: every entry that is
/// new or different.
fn added_types(after: &TypeEnvironment, before: &TypeEnvironment) -> TypeEnvironment {
    fn added<K, V>(after: &imbl::HashMap<K, V>, before: &imbl::HashMap<K, V>) -> imbl::HashMap<K, V>
    where
        K: Hash + Eq + Clone,
        V: PartialEq + Clone,
    {
        after
            .iter()
            .filter(|(key, value)| before.get(*key) != Some(*value))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect()
    }
    TypeEnvironment {
        values: added(&after.values, &before.values),
        constructors: added(&after.constructors, &before.constructors),
        admission: added(&after.admission, &before.admission),
        arities: added(&after.arities, &before.arities),
        modules: added(&after.modules, &before.modules),
    }
}

/// The scope at a macro call, which the bindings there describe.  A name that the macro built
/// from text carries no scopes yet; it resolves with those of the top level of the macro's
/// module, as it will in the macro's result.
#[derive(Debug)]
struct CallBindings {
    bindings: BindingTable,
    defining: meta_lisp_tree::ScopeSet,
}

impl CallBindings {
    /// What a name refers to at the call: `Ok` with its binding's target, or `Err` with its
    /// spelling when it is unbound.  A tree that is not a name, and an ambiguous name, refer
    /// to nothing.
    fn meaning(&self, name: &meta_lisp_tree::Syntax) -> Option<Result<Target, Symbol>> {
        let spelling = name.as_name()?;
        let scopes = if name.scopes.is_empty() {
            self.defining.clone()
        } else {
            name.scopes.clone()
        };
        match self
            .bindings
            .resolve(&Identifier::new(spelling.clone(), scopes, None))
        {
            Resolution::Found(binding) if binding.target != Target::Hidden => {
                Some(Ok(binding.target.clone()))
            }
            Resolution::Found(_) | Resolution::Unbound => Some(Err(spelling.clone())),
            Resolution::Ambiguous(_) => None,
        }
    }
}

impl CallSite for CallBindings {
    fn is_bound(&self, name: &meta_lisp_tree::Syntax) -> bool {
        matches!(self.meaning(name), Some(Ok(_)))
    }

    fn is_constructor(&self, name: &meta_lisp_tree::Syntax) -> bool {
        matches!(self.meaning(name), Some(Ok(Target::Constructor(_))))
    }

    /// Names that resolve to bindings with the same target are the same binding, so an alias
    /// means what it names, and two unbound names are the same when they are spelled alike.
    fn same_binding(
        &self,
        first: &meta_lisp_tree::Syntax,
        second: &meta_lisp_tree::Syntax,
    ) -> bool {
        match (self.meaning(first), self.meaning(second)) {
            (Some(first), Some(second)) => first == second,
            _ => false,
        }
    }
}

/// Several modules' values, types and bindings as one, with the given notation, as the
/// starting scope of a surface that sits on another library's values.
/// The shorthand spellings that the symbols module declares, without the comment marker it
/// uses for its own text.
fn symbol_aliases(
    symbols: &ModuleExports,
) -> impl Iterator<Item = meta_lisp_tree::NotationBinding> + '_ {
    symbols.notation.iter().filter_map(|binding| match binding {
        meta_lisp_tree::NotationBinding::Token(rule @ meta_lisp_tree::TokenRule::Alias(..)) => {
            Some(meta_lisp_tree::NotationBinding::Token(rule.clone()))
        }
        _ => None,
    })
}

fn combined(
    id: &str,
    parts: &[&ModuleExports],
    notation: Vec<meta_lisp_tree::NotationBinding>,
) -> ModuleExports {
    ModuleExports {
        id: Symbol::from(id),
        values: parts
            .iter()
            .flat_map(|part| part.values.iter().cloned())
            .collect(),
        types: parts
            .iter()
            .flat_map(|part| part.types.iter().cloned())
            .collect(),
        notation,
        bindings: parts
            .iter()
            .fold(meta_lisp_kernel::BindingTable::new(), |bindings, part| {
                bindings.union(&part.bindings)
            }),
        final_scopes: meta_lisp_tree::ScopeSet::empty(),
    }
}

/// The value a program shows: its `main` field when the module is a record that has one.
pub fn main_value(value: &Value) -> Value {
    match value {
        Value::Record(record) => record.get("main").cloned().unwrap_or_else(|| value.clone()),
        other => other.clone(),
    }
}

/// An expanded module's kernel terms, as `mlisp expand` prints them.
pub fn kernel_terms(expanded: &ExpandedModule) -> String {
    expanded.body.to_string()
}

#[cfg(test)]
mod tests;
