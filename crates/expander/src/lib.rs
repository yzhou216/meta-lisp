// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The expander.  It drives the reader and the notation parser one line at a time, applies the
//! block rule, reads kernel forms out of the resulting `Syntax`, and keeps the binding table
//! and the notation scope up to date as binding lines take effect.  Its output is a module of
//! kernel terms, with every binding the expander could determine already in the table.

mod forms;
mod steps;

use std::{hash::Hash, sync::Arc};

use imbl::Vector;
use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_kernel::{
    Binding, BindingTable, ConstructorInfo, Expression, KernelConstructor, KernelForm, KernelType,
    ModuleId, Primitive, Target, TypeTarget,
};
use meta_lisp_tree::{NotationBinding, NotationScope, Scope, ScopeSet, Symbol};
use serde::{Deserialize, Serialize};

/// Compiles imported modules.  The driver implements it, so that the expander never touches
/// the file system and imports can be cached and compiled in parallel.
pub trait ModuleLoader: Sync {
    /// The exports of the module that `path` names, imported from `importer`.
    fn load(
        &self,
        path: &str,
        importer: &ModuleId,
        span: Option<Span>,
    ) -> Outcome<Arc<ModuleExports>>;

    /// Runs a macro: applies the function, defined at the top level of a compiled module, to
    /// the arguments of a call, and returns the tree it builds.
    fn run_macro(
        &self,
        module: &ModuleId,
        function: meta_lisp_kernel::VariableId,
        call: MacroCall,
        span: Option<Span>,
    ) -> Outcome<meta_lisp_tree::Syntax>;

    /// How many nested expansions one chain may go through, or `None` for no limit.
    fn depth_limit(&self) -> Option<usize>;

    /// Whether a module is part of the library that ships with the compiler, whose macros the
    /// printers know how to print.
    fn is_bundled(&self, _module: &ModuleId) -> bool {
        false
    }
}

/// The arguments of a macro call, as the macro's shape takes them.
#[derive(Clone, Debug)]
pub struct MacroCall {
    /// The call's head, whose scopes are those of the call site, for a macro that takes a
    /// `Context`
    pub context: Option<meta_lisp_tree::Syntax>,
    /// One tree for each `Syntax` parameter
    pub fixed: Vec<meta_lisp_tree::Syntax>,
    /// The remaining trees, for a macro with a final `List Syntax` parameter
    pub rest: Option<Vec<meta_lisp_tree::Syntax>>,
}

/// What another module needs from a compiled module in order to expand code that uses it.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct ModuleExports {
    pub id: ModuleId,
    pub values: Vec<(Symbol, Target)>,
    pub types: Vec<(Symbol, TypeTarget)>,
    pub notation: Vec<NotationBinding>,
    /// Every binding of the module, which templates from it resolve against
    pub bindings: BindingTable,
    /// The scopes at the end of the module, where its top-level names are all visible
    pub final_scopes: ScopeSet,
}

/// How a module's outermost scope starts.
#[derive(Clone, Debug)]
pub enum Starting {
    /// The prelude's starting scope: kernel names, no notation
    Kernel,
    /// A prelude's exports opened as the outermost scope
    Prelude(Arc<ModuleExports>),
}

/// A module expanded into kernel terms.
#[derive(Clone, Debug)]
pub struct ExpandedModule {
    pub id: ModuleId,
    pub source: Arc<SourceFile>,
    pub body: Expression,
    pub exports: ModuleExports,
    pub imports: Vec<ModuleId>,
    /// Whether the file ends in a binding, so that its value is the record the expander built
    pub ends_in_binding: bool,
    /// The notation the module starts in, which surface conversion reads fixities from
    pub notation: Arc<NotationScope>,
    /// Where the module calls macros.  A printer cannot print an expansion in place of its
    /// call, since the expansion's names mean what they meant in the macro's module.
    pub macro_calls: Vec<Span>,
    /// Problems worth reporting that did not stop the module from expanding
    pub warnings: Vec<Diagnostic>,
}

/// A place in the program, hashed, which names the scopes and variables made there: a module,
/// a line of a block, a part of an expression, or a definition by its block and name.  The same
/// program always gets the same paths, so expansion needs no counter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Path(u64);

impl Path {
    pub(crate) fn named(origin: impl Hash) -> Self {
        Self(scope_hash(origin))
    }

    pub(crate) fn child(self, label: impl Hash) -> Self {
        Self(scope_hash((self.0, label)))
    }

    pub(crate) fn scope(self, kind: &str) -> Scope {
        Scope::named((kind, self.0))
    }

    pub(crate) fn variable(self) -> meta_lisp_kernel::VariableId {
        meta_lisp_kernel::VariableId(scope_hash(("variable", self.0)))
    }

    pub(crate) fn hash(self) -> u64 {
        self.0
    }
}

fn scope_hash(origin: impl Hash) -> u64 {
    use std::hash::{DefaultHasher, Hasher};
    let mut hasher = DefaultHasher::new();
    origin.hash(&mut hasher);
    hasher.finish()
}

/// Everything the expander tracks while it reads a module.  Bindings and imports grow as
/// expansion goes on; notation is scoped, so a block restores its caller's notation.
#[derive(Clone, Debug)]
pub(crate) struct State {
    pub(crate) bindings: BindingTable,
    pub(crate) notation: Arc<NotationScope>,
    pub(crate) imports: Vector<ModuleId>,
    /// Where the calls expanded so far of macros outside the bundled library are, which the
    /// printers keep as written
    pub(crate) macro_calls: Vector<Span>,
    /// Problems worth reporting that do not stop the module from compiling
    pub(crate) warnings: Vector<Diagnostic>,
}

impl State {
    /// This state with one more macro call recorded.
    pub(crate) fn with_macro_call(self, span: Option<&Span>) -> State {
        State {
            macro_calls: self.macro_calls.clone() + span.into_iter().cloned().collect(),
            ..self
        }
    }
}

/// The module that kernel names come from, which `import "kernel"` returns.
/// The name of the hidden function that a macro definition binds, which runs the macro.
pub fn macro_function_name(macro_name: &str) -> String {
    format!("{MACRO_FUNCTION}{macro_name}")
}

/// Whether a definition is the hidden function of a macro, which only the expander calls.
pub fn is_macro_function(name: &str) -> bool {
    name.starts_with(MACRO_FUNCTION)
}

const MACRO_FUNCTION: &str = "%macro:";

pub fn kernel_exports() -> ModuleExports {
    let forms = KernelForm::ALL
        .into_iter()
        .map(|form| (Symbol::from(form.name()), Target::Form(form)));
    let primitives = Primitive::ALL
        .into_iter()
        .map(|primitive| (Symbol::from(primitive.name()), Target::Primitive(primitive)));
    let records = [KernelType::Integer, KernelType::Float, KernelType::String]
        .into_iter()
        .map(|record| (Symbol::from(record.name()), Target::PrimitiveRecord(record)));
    let constructors = KernelConstructor::ALL.into_iter().map(|constructor| {
        (
            Symbol::from(constructor.name()),
            Target::Constructor(Arc::new(ConstructorInfo::kernel(constructor))),
        )
    });
    let types = KernelType::ALL
        .into_iter()
        .map(|kernel| (Symbol::from(kernel.name()), TypeTarget::Kernel(kernel)))
        .collect();
    ModuleExports {
        id: Symbol::from("kernel"),
        values: forms
            .chain(primitives)
            .chain(records)
            .chain(constructors)
            .collect(),
        types,
        notation: Vec::new(),
        bindings: BindingTable::new(),
        final_scopes: ScopeSet::empty(),
    }
}

/// Binds a module's exports with the given scopes, as `open` and the starting scope do.
pub(crate) fn bind_exports(
    bindings: &BindingTable,
    exports: &ModuleExports,
    scopes: &ScopeSet,
    span: Option<Span>,
) -> BindingTable {
    let with_values = exports.values.iter().fold(
        bindings.union(&exports.bindings),
        |table, (name, target)| {
            table.bind(
                name,
                Binding {
                    scopes: scopes.clone(),
                    target: target.clone(),
                    span: span.clone(),
                },
            )
        },
    );
    exports
        .types
        .iter()
        .fold(with_values, |table, (name, target)| {
            table.bind_type(
                name,
                Binding {
                    scopes: scopes.clone(),
                    target: target.clone(),
                    span: span.clone(),
                },
            )
        })
}

/// Expands a module.
pub fn expand_module(
    id: ModuleId,
    source: Arc<SourceFile>,
    starting: &Starting,
    loader: &dyn ModuleLoader,
) -> Outcome<ExpandedModule> {
    let root = Scope::named(("module", &*id));
    let root_scopes = ScopeSet::of(root);
    let state = match starting {
        Starting::Kernel => State {
            bindings: bind_exports(&BindingTable::new(), &kernel_exports(), &root_scopes, None),
            notation: Arc::new(NotationScope::starting()),
            imports: Vector::new(),
            macro_calls: Vector::new(),
            warnings: Vector::new(),
        },
        Starting::Prelude(prelude) => State {
            bindings: bind_exports(&BindingTable::new(), prelude, &root_scopes, None),
            notation: Arc::new(NotationScope::starting().apply_all(&prelude.notation)),
            imports: Vector::unit(prelude.id.clone()),
            macro_calls: Vector::new(),
            warnings: Vector::new(),
        },
    };
    let module = forms::Module {
        id: id.clone(),
        source: source.clone(),
        loader,
    };
    let notation = state.notation.clone();
    let (body, exports, ends_in_binding, state) = module.file(root_scopes, state)?;
    Ok(ExpandedModule {
        id,
        source,
        body,
        exports,
        imports: state.imports.into_iter().collect(),
        ends_in_binding,
        notation,
        macro_calls: state.macro_calls.into_iter().collect(),
        warnings: state.warnings.into_iter().collect(),
    })
}
