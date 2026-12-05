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
    Binding, BindingTable, Expression, KERNEL_MODULE, KernelType, ModuleId, Target, TypeTarget,
    kernel_values,
};
pub use meta_lisp_kernel::{is_macro_function, macro_function_name};
use meta_lisp_tree::{NotationBinding, NotationScope, Scope, ScopeSet, Symbol, Syntax, SyntaxRule};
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

    /// Runs a macro for a call in `importer`: applies the function, defined at the top level
    /// of a compiled module, to the arguments of the call, and returns the tree it builds.
    fn run_macro(
        &self,
        importer: &ModuleId,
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

    /// The path that an import in `importer` names `module` by, for a module that the importer
    /// reaches through a name its starting scope binds, which `mlisp expand` prints as an import.
    fn import_path(&self, module: &ModuleId, _importer: &ModuleId) -> Symbol {
        module.clone()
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
    /// The bindings at the call, which a `Context` answers from
    pub bindings: BindingTable,
}

/// A call of a procedural macro and the tree it expanded to, which tooling shows in place of
/// the call, since substitution holds only for the expansion.  The call's span tells the calls
/// of one macro apart, and the expansion of a call of the program's own macro is located at its
/// call: the kernel term that the expansion's tree becomes has the call's span, while the terms
/// inside it keep the places of the trees they come from.  So a printer finds the expansion of
/// each call among a module's terms, and prints the call in its place.
#[derive(Clone, Debug)]
pub struct Expansion {
    /// The whole call
    pub call: Span,
    /// The tree at the head of the call, which names the macro, such as `debug` or the
    /// projection that `Debugging.debug` reads as
    pub head: Syntax,
    /// The trees the macro received as its arguments, with an indented block read into the tree
    /// of its line, or the block form of its lines
    pub arguments: Vec<Syntax>,
    /// The tree the call expanded to, once no macro is left at its head
    pub result: Syntax,
    /// Whether the macro is one of the bundled library's, whose expansions the printers know how
    /// to print, rather than one of the program's
    pub bundled: bool,
}

/// A use of a syntax rule that the program defines, rather than one of the bundled library's.
/// The rule's template gives what it builds the span of the whole use, so the kernel term that
/// the template's outermost group becomes has that span, and a printer finds it there.
#[derive(Clone, Debug)]
pub struct RuleUse {
    /// The line that uses the rule
    pub line: Span,
    /// The use itself
    pub span: Span,
    pub rule: Arc<SyntaxRule>,
}

/// What another module needs from a compiled module in order to expand code that uses it.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct ModuleExports {
    pub id: ModuleId,
    pub values: Vec<(Symbol, Target)>,
    pub types: Vec<(Symbol, TypeTarget)>,
    pub notation: Vec<NotationBinding>,
    /// Every binding that trees from the module's templates and macros resolve against: its
    /// own and those of the modules it imports.  The cache leaves it out, since the driver makes
    /// it again from each module's top-level bindings when the module is loaded.
    #[serde(skip)]
    pub bindings: BindingTable,
    /// The scopes at the end of the module, where its top-level names are all visible
    pub final_scopes: ScopeSet,
}

/// One binding that a module makes at its top level, as its interface keeps it.  An importer's
/// table is made from these, so a name that an imported template introduces resolves where the
/// template was written, even to a definition its module hides.  The exports that an `open` or
/// the starting scope binds are kept as the module they come from, so the interface holds
/// nothing of that module but its name, and the table made from it holds that module's exports
/// as they are when the table is made.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ModuleBinding {
    Value(Symbol, Binding<Target>),
    Type(Symbol, Binding<TypeTarget>),
    /// Every export of a module, bound with these scopes
    Exports {
        module: ModuleId,
        scopes: ScopeSet,
        span: Option<Span>,
    },
}

/// The table of a module's top-level bindings, made from them in the order the module made
/// them, with the exports of each module they name as `exports_of` gives them.  It is `None`
/// when `exports_of` has no exports for one of those modules.
pub fn module_table(
    bindings: &[ModuleBinding],
    exports_of: &dyn Fn(&ModuleId) -> Option<Arc<ModuleExports>>,
) -> Option<BindingTable> {
    bindings
        .iter()
        .try_fold(BindingTable::new(), |table, binding| match binding {
            ModuleBinding::Value(name, binding) => Some(table.bind(name, binding.clone())),
            ModuleBinding::Type(name, binding) => Some(table.bind_type(name, binding.clone())),
            ModuleBinding::Exports {
                module,
                scopes,
                span,
            } => Some(exported_bindings(
                &table,
                &*exports_of(module)?,
                scopes,
                span.clone(),
            )),
        })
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
    /// The bindings the module makes at its top level, in order, which its interface keeps
    pub module_bindings: Vec<ModuleBinding>,
    /// Every macro call the module makes, those of the bundled library's macros included, with
    /// what it expanded to, in the order the calls were expanded.  A printer cannot print the
    /// expansion of a call of the program's own macro, since the expansion's names mean what
    /// they meant in the macro's module, so it prints the call.
    pub expansions: Vec<Expansion>,
    /// The uses of the program's own syntax rules, which a printer prints by their rules, since
    /// what a template builds means what it meant where the rule was defined
    pub rule_uses: Vec<RuleUse>,
    /// The stretches of the module's text that the reader read, each with the notation it was
    /// read with, in the order they were read
    pub readings: Vec<Reading>,
    /// Problems worth reporting that did not stop the module from expanding
    pub warnings: Vec<Diagnostic>,
}

impl ExpandedModule {
    /// The calls of the program's own macros, rather than the bundled library's.
    pub fn program_calls(&self) -> impl Iterator<Item = &Expansion> {
        self.expansions
            .iter()
            .filter(|expansion| !expansion.bundled)
    }

    /// Whether the module starts in the prelude's starting scope, as every module of a project
    /// with `prelude = "none"` does, so that it names the kernel's forms and primitives without
    /// importing them.
    pub fn starts_in_kernel(&self) -> bool {
        matches!(
            self.module_bindings.first(),
            Some(ModuleBinding::Exports { module, span: None, .. }) if **module == *KERNEL_MODULE
        )
    }
}

/// A stretch of text and the notation the reader read it with.  Notation changes from one
/// line to the next, and a block or a group can be read with notation of its own, so a tool
/// that reads a module's text again, as an editor's highlighting does, takes the token rules
/// of each stretch from here.  A line's stretch runs from its first token to the end of the
/// physical line where its last token ends, so it holds a comment after the line but not the
/// lines indented under it, which are stretches of their own; a group that the expander reads
/// later, as the body of a local open, is a stretch inside its line's.
#[derive(Clone, Debug)]
pub struct Reading {
    pub span: Span,
    pub notation: Arc<NotationScope>,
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
    /// The macro calls expanded so far, with what each expanded to
    pub(crate) expansions: Vector<Expansion>,
    /// The uses read so far of syntax rules of the program
    pub(crate) rule_uses: Vector<RuleUse>,
    /// The stretches of text read so far, with the notation each was read with
    pub(crate) readings: Vector<Reading>,
    /// Problems worth reporting that do not stop the module from compiling
    pub(crate) warnings: Vector<Diagnostic>,
    /// The bindings made so far at the top level of the module, which its interface keeps
    pub(crate) module_bindings: Vector<ModuleBinding>,
    /// How many blocks and `%let` forms enclose what is being expanded, so 0 at the top level
    /// of the module.  A binding made inside one is local, and the interface does not keep it.
    pub(crate) nesting: usize,
}

impl State {
    /// This state with one more binding recorded for the interface, when it is made at the top
    /// level of the module.
    pub(crate) fn with_module_binding(self, binding: ModuleBinding) -> State {
        match self.nesting {
            0 => {
                // Pushed onto the list this state owns, where joining two lists would copy
                // the end of a long one at every binding
                let mut module_bindings = self.module_bindings;
                module_bindings.push_back(binding);
                State {
                    module_bindings,
                    ..self
                }
            }
            _ => self,
        }
    }

    /// The state for expanding a block or a `%let` inside what this state expands.
    pub(crate) fn nested(self) -> State {
        State {
            nesting: self.nesting + 1,
            ..self
        }
    }

    /// This state with one more expanded macro call recorded, when the call has a place in
    /// the source.  `received` is the call as the macro received it, its head and its arguments.
    pub(crate) fn with_expansion(
        self,
        call: &Syntax,
        received: &[Syntax],
        result: &Syntax,
        bundled: bool,
    ) -> State {
        let expansion =
            call.span
                .clone()
                .zip(received.split_first())
                .map(|(call, (head, arguments))| Expansion {
                    call,
                    head: head.clone(),
                    arguments: arguments.to_vec(),
                    result: result.clone(),
                    bundled,
                });
        State {
            expansions: self.expansions.clone() + expansion.into_iter().collect(),
            ..self
        }
    }

    /// This state with the uses of the program's syntax rules on a line recorded, when the line
    /// has a place in the source.
    pub(crate) fn with_rule_uses(
        self,
        line: Option<&Span>,
        uses: impl IntoIterator<Item = (Span, Arc<SyntaxRule>)>,
    ) -> State {
        let recorded = match line {
            Some(line) => uses
                .into_iter()
                .map(|(span, rule)| RuleUse {
                    line: line.clone(),
                    span,
                    rule,
                })
                .collect::<Vector<_>>(),
            None => Vector::new(),
        };
        State {
            rule_uses: self.rule_uses.clone() + recorded,
            ..self
        }
    }

    /// This state with a stretch of text recorded as read with the notation in this state,
    /// when the text was read from a file.
    pub(crate) fn with_reading(self, span: Option<Span>) -> State {
        let reading = span.map(|span| Reading {
            span,
            notation: self.notation.clone(),
        });
        State {
            readings: self.readings.clone() + reading.into_iter().collect(),
            ..self
        }
    }
}

/// The module that kernel names come from, which `import "kernel"` returns.
pub fn kernel_exports() -> ModuleExports {
    let types = KernelType::ALL
        .into_iter()
        .map(|kernel| (Symbol::from(kernel.name()), TypeTarget::Kernel(kernel)))
        .collect();
    ModuleExports {
        id: Symbol::from(KERNEL_MODULE),
        values: kernel_values(),
        types,
        notation: Vec::new(),
        bindings: BindingTable::new(),
        final_scopes: ScopeSet::empty(),
    }
}

/// Binds a module's exports with the given scopes, as `open` and the starting scope do, after
/// the module's own table, which the trees its templates and macros build resolve against.
pub(crate) fn bind_exports(
    bindings: &BindingTable,
    exports: &ModuleExports,
    scopes: &ScopeSet,
    span: Option<Span>,
) -> BindingTable {
    exported_bindings(&bindings.union(&exports.bindings), exports, scopes, span)
}

/// The table with a module's exports bound with the given scopes.
fn exported_bindings(
    bindings: &BindingTable,
    exports: &ModuleExports,
    scopes: &ScopeSet,
    span: Option<Span>,
) -> BindingTable {
    let with_values = exports
        .values
        .iter()
        .fold(bindings.clone(), |table, (name, target)| {
            table.bind(
                name,
                Binding {
                    scopes: scopes.clone(),
                    target: target.clone(),
                    span: span.clone(),
                },
            )
        });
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

/// The notation a module reads its first line with: that of the prelude it starts in, or the
/// kernel's starting notation.
pub fn starting_notation(starting: &Starting) -> NotationScope {
    match starting {
        Starting::Kernel => NotationScope::starting(),
        Starting::Prelude(prelude) => NotationScope::starting().apply_all(&prelude.notation),
    }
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
    let starting_exports = match starting {
        Starting::Kernel => Arc::new(kernel_exports()),
        Starting::Prelude(prelude) => prelude.clone(),
    };
    let state = State {
        bindings: bind_exports(&BindingTable::new(), &starting_exports, &root_scopes, None),
        notation: Arc::new(starting_notation(starting)),
        imports: match starting {
            Starting::Kernel => Vector::new(),
            Starting::Prelude(prelude) => Vector::unit(prelude.id.clone()),
        },
        expansions: Vector::new(),
        rule_uses: Vector::new(),
        readings: Vector::new(),
        warnings: Vector::new(),
        module_bindings: Vector::unit(ModuleBinding::Exports {
            module: starting_exports.id.clone(),
            scopes: root_scopes.clone(),
            span: None,
        }),
        nesting: 0,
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
        module_bindings: state.module_bindings.into_iter().collect(),
        expansions: state.expansions.into_iter().collect(),
        rule_uses: state.rule_uses.into_iter().collect(),
        readings: state.readings.into_iter().collect(),
        warnings: state.warnings.into_iter().collect(),
    })
}
