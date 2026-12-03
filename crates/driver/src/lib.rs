// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The driver: the manifest, module paths, the cache of compiled modules, and the pipeline
//! from source text to a value.  It reads source text through `Sources`, so the command-line
//! tool owns the file system and tests can compile programs held in memory.
//!
//! Modules compile in parallel.  Imports are discovered while a module is read, so a thread
//! that needs a module another thread is compiling waits for it, and a wait that would close a
//! cycle is reported as an import cycle instead of a deadlock.

mod manifest;
mod modules;
mod native;

use std::{
    path::{Component, Path, PathBuf},
    sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError},
};

use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_evaluator::{Abort, Context, Environment, Stopped, Value, run, run_groups};
use meta_lisp_expander::{
    ExpandedModule, MacroCall, ModuleExports, ModuleLoader, Starting, expand_module, kernel_exports,
};
use meta_lisp_kernel::ModuleId;
use meta_lisp_patterns::{Universe, check_module, module_data};
use meta_lisp_printer::{convert, format};
use meta_lisp_resolver::{LazyTable, ResolvedModule, resolve_module};
use meta_lisp_tree::Symbol;
use meta_lisp_types::{
    Environment as TypeEnvironment, ModuleTypes, check_module as check_types, kernel_environment,
};
use rayon::prelude::*;

pub use manifest::{ExpansionLimits, Manifest, PreludeChoice};
pub use meta_lisp_printer::Surface;
pub use native::{NativeModule, NativeProgram};

use crate::modules::{Claim, Modules};

/// Where source text comes from.
pub trait Sources: Sync {
    fn read(&self, path: &Path) -> Option<String>;
}

/// Library modules that ship inside the tool.
const BUNDLED: &[(&str, &str)] = &[
    (
        "standard/prelude",
        include_str!("../../../library/standard/prelude.mlisp"),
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
];

/// The stack of the thread that lowers a program and generates its code.
const NATIVE_STACK: usize = 1 << 30;

/// The starting scope of a project with `prelude = "lisp"`: the standard prelude's values with
/// the Lisp layer's notation.  It is not a module of its own.
const LISP_PRELUDE: &str = "lisp/prelude";

/// The starting scope of the Lisp layer itself: the kernel and the standard prelude's values.
const LISP_STARTING: &str = "lisp/starting";

/// The starting scope of a project with `prelude = "standard"`: the standard prelude with the
/// shorthand spellings of its symbols.
const STANDARD_STARTING: &str = "standard/starting";

/// The modules a combined starting scope is made of, or `None` for a module.
fn combined_parts(id: &str) -> Option<&'static [&'static str]> {
    match id {
        LISP_PRELUDE => Some(&["standard/prelude", "lisp/notation", "standard/symbols"]),
        LISP_STARTING => Some(&["standard/prelude"]),
        STANDARD_STARTING => Some(&["standard/prelude", "standard/symbols"]),
        _ => None,
    }
}

/// A module that has been read, resolved and checked, but not evaluated.
struct Checked {
    expanded: ExpandedModule,
    resolved: ResolvedModule,
    types: ModuleTypes,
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
    /// Lazy parameters of every function compiled so far
    lazy: Mutex<LazyTable>,
    /// Constructors of every data type compiled so far
    universe: Mutex<Universe>,
    /// Types of everything compiled so far
    types: Mutex<TypeEnvironment>,
    /// Warnings about every module checked so far
    warnings: Mutex<Vec<Diagnostic>>,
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

impl<'sources> Session<'sources> {
    pub fn new(
        root: impl Into<PathBuf>,
        manifest: Manifest,
        sources: &'sources dyn Sources,
    ) -> Self {
        Self {
            root: root.into(),
            manifest,
            sources,
            modules: Mutex::new(Modules::default()),
            finished: Condvar::new(),
            runtime: Mutex::new(Context::default()),
            lazy: Mutex::new(LazyTable::new()),
            universe: Mutex::new(Universe::kernel()),
            types: Mutex::new(kernel_environment()),
            warnings: Mutex::new(Vec::new()),
        }
    }

    pub fn manifest(&self) -> &Manifest {
        &self.manifest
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

    /// Compiles, checks and evaluates the module in a file.
    pub fn compile_file(&self, path: &Path) -> Compiled {
        let path = normalized(&self.root.join(path));
        self.module(&module_id(&path), Origin::File(path), None, None)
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
        order: Vec<Arc<CompiledModule>>,
    ) -> Outcome<Vec<Arc<CompiledModule>>> {
        if order.iter().any(|compiled| compiled.expanded.id == *id) {
            return Ok(order);
        }
        if let Some(parts) = combined_parts(id) {
            return parts.iter().try_fold(order, |order, part| {
                self.initialization_order(&Symbol::from(*part), order)
            });
        }
        let compiled = match lock(&self.modules).done(id).cloned() {
            Some(compiled) => compiled?,
            None => {
                return Err(Box::new(Diagnostic::error(
                    "internal",
                    format!("the module `{id}` was imported but never compiled"),
                )));
            }
        };
        let order = compiled
            .expanded
            .imports
            .iter()
            .try_fold(order, |order, import| {
                self.initialization_order(import, order)
            })?;
        Ok(order.into_iter().chain([compiled]).collect())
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

    /// Compiles several files in parallel.  The prelude is compiled once, before them.
    pub fn compile_files(&self, paths: &[PathBuf]) -> Vec<(PathBuf, Compiled)> {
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

    fn bundled_module(&self, name: &'static str) -> Compiled {
        self.module(&Symbol::from(name), Origin::Bundled(name), None, None)
    }

    /// The standard prelude with the shorthand spellings of its symbols, which a module of
    /// the standard surface starts in.
    fn standard_starting(&self) -> Outcome<Starting> {
        let standard = self.bundled_module("standard/prelude")?;
        let symbols = self.bundled_module("standard/symbols")?;
        Ok(Starting::Prelude(Arc::new(combined(
            STANDARD_STARTING,
            &[&standard.exports, &symbols.exports],
            standard
                .exports
                .notation
                .iter()
                .cloned()
                .chain(symbol_aliases(&symbols.exports))
                .collect(),
        ))))
    }

    /// The starting scope of the project's own modules.
    fn user_starting(&self) -> Outcome<Starting> {
        match (&self.manifest.prelude, self.prelude_origin()) {
            (_, None) => Ok(Starting::Kernel),
            (PreludeChoice::Standard, _) => self.standard_starting(),
            (PreludeChoice::Lisp, _) => {
                let standard = self.bundled_module("standard/prelude")?;
                let lisp = self.bundled_module("lisp/notation")?;
                let symbols = self.bundled_module("standard/symbols")?;
                // The standard notation comes first, as when a standard-surface file opens
                // the Lisp layer: the layer hides its tokens and rules, and its fixities stay
                // with their spellings for surface conversion
                Ok(Starting::Prelude(Arc::new(combined(
                    LISP_PRELUDE,
                    &[&standard.exports, &lisp.exports, &symbols.exports],
                    standard
                        .exports
                        .notation
                        .iter()
                        .chain(&lisp.exports.notation)
                        .cloned()
                        .chain(symbol_aliases(&symbols.exports))
                        .collect(),
                ))))
            }
            (_, Some((id, origin))) => self
                .module(&id, origin, None, None)
                .map(|prelude| Starting::Prelude(prelude.exports.clone())),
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
                let standard = self.bundled_module("standard/prelude")?;
                Ok(Starting::Prelude(Arc::new(combined(
                    LISP_STARTING,
                    &[&kernel_exports(), &standard.exports],
                    Vec::new(),
                ))))
            }
            // The variadic operators are written in the standard surface
            Origin::Bundled("lisp/variadic") => self.standard_starting(),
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
    ) -> Compiled {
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
                let compiled = self.read_and_compile(id, &origin, span);
                lock(&self.modules).finish(id, compiled.clone());
                self.finished.notify_all();
                compiled
            }
        }
    }

    fn read_and_compile(&self, id: &ModuleId, origin: &Origin, span: Option<Span>) -> Compiled {
        let source = self.read(origin, span)?;
        let starting = self.starting_for(id, origin)?;
        self.compile(id.clone(), source, &starting)
    }

    /// A module's source text, which `span`, the import that names the module, is blamed for
    /// when it cannot be read.
    fn read(&self, origin: &Origin, span: Option<Span>) -> Outcome<Arc<SourceFile>> {
        let (display, text) = match origin {
            Origin::Bundled(name) => (
                format!("<library>/{name}.mlisp"),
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
        Ok(SourceFile::new(display, text))
    }

    fn compile(&self, id: ModuleId, source: Arc<SourceFile>, starting: &Starting) -> Compiled {
        let Checked {
            expanded,
            resolved,
            types,
        } = self.checked(id.clone(), source, starting)?;
        let context = lock(&self.runtime).clone();
        let environment =
            run_groups(&resolved.groups, Environment::new(), &context).map_err(abort_diagnostic)?;
        let value = run(&resolved.body, environment.clone(), &context).map_err(abort_diagnostic)?;
        {
            let mut runtime = lock(&self.runtime);
            let modules = runtime.modules.update(id.clone(), value.clone());
            let globals = runtime.globals.clone().union(environment);
            *runtime = Context { modules, globals };
        }
        let exports = Arc::new(expanded.exports.clone());
        Ok(Arc::new(CompiledModule {
            expanded,
            resolved,
            types,
            exports,
            value,
        }))
    }

    /// A module read, resolved, type checked and checked for missing and unreachable clauses.
    fn checked(
        &self,
        id: ModuleId,
        source: Arc<SourceFile>,
        starting: &Starting,
    ) -> Outcome<Checked> {
        let expanded = expand_module(id.clone(), source, starting, self)?;
        let known_lazy = lock(&self.lazy).clone();
        let resolved = resolve_module(
            id.clone(),
            &expanded.body,
            &expanded.exports.bindings,
            &known_lazy,
        )?;
        {
            let mut lazy = lock(&self.lazy);
            *lazy = lazy.clone().union(resolved.lazy.clone());
        }
        let known_types = lock(&self.types).clone();
        let types = check_types(&resolved, &expanded.exports.values, &known_types)?;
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
        lock(&self.warnings).extend(expanded.warnings.iter().cloned().chain(warnings));
        Ok(Checked {
            expanded,
            resolved,
            types,
        })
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
        if path == "kernel" {
            return Ok(Arc::new(kernel_exports()));
        }
        // A module named by its identifier, as an `open` of a bound import names it
        let finished = lock(&self.modules).done(&Symbol::from(path)).cloned();
        if let Some(compiled) = finished {
            return compiled.map(|compiled| compiled.exports.clone());
        }
        let (id, origin) = self.locate(path, importer).ok_or_else(|| {
            Box::new(
                Diagnostic::error("missing-module", format!("no module `{path}` can be found"))
                    .at_optional(span.clone()),
            )
        })?;
        self.module(&id, origin, Some(importer), span)
            .map(|compiled| compiled.exports.clone())
    }

    fn run_macro(
        &self,
        module: &ModuleId,
        function: meta_lisp_kernel::VariableId,
        call: MacroCall,
        span: Option<Span>,
    ) -> Outcome<meta_lisp_tree::Syntax> {
        let context = lock(&self.runtime).clone();
        let defining = lock(&self.modules).done(module).cloned();
        let scopes = match defining {
            Some(Ok(compiled)) => compiled.exports.final_scopes.clone(),
            _ => meta_lisp_tree::ScopeSet::empty(),
        };
        let function = context.globals.get(&function).cloned().ok_or_else(|| {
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
            Ok(Value::Syntax(tree)) => Ok(with_scopes_where_missing(&tree, &scopes)),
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

    fn depth_limit(&self) -> Option<usize> {
        self.manifest.expansion.depth
    }
}

/// The tree with every name that carries no scopes given these.
fn with_scopes_where_missing(
    tree: &meta_lisp_tree::Syntax,
    scopes: &meta_lisp_tree::ScopeSet,
) -> meta_lisp_tree::Syntax {
    use meta_lisp_tree::SyntaxKind;
    match &tree.kind {
        SyntaxKind::Name(_) if tree.scopes.is_empty() => meta_lisp_tree::Syntax {
            scopes: scopes.clone(),
            ..tree.clone()
        },
        SyntaxKind::Group(items) => meta_lisp_tree::Syntax {
            kind: SyntaxKind::Group(
                items
                    .iter()
                    .map(|item| with_scopes_where_missing(item, scopes))
                    .collect(),
            ),
            ..tree.clone()
        },
        _ => tree.clone(),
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
