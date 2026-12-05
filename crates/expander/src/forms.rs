// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Reading kernel forms out of `Syntax`: blocks and their steps, binding fragments,
//! expressions, patterns and types.

use std::{ops::ControlFlow, sync::Arc};

use imbl::Vector;
use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_kernel::{
    AliasDefinition, Binding, BindingTable, Clause, ConstructorDeclaration, ConstructorId,
    ConstructorInfo, DataDeclaration, Expression, Fragment, Guard, Identifier, KernelConstructor,
    KernelForm, Literal, MacroShape, ModuleId, Pattern, Resolution, Target, TypeId, TypeSyntax,
    TypeTarget, VariableId,
};
use meta_lisp_notation::{Context, parse_expression, parse_pieces};
use meta_lisp_reader::read_group;
use meta_lisp_tree::{
    Associativity, BlockReference, Fixity, Level, MixfixElement, NotationBinding, NotationScope,
    Scope, ScopeSet, Symbol, Syntax, SyntaxKind, SyntaxRule, TokenRule, mixfix_elements,
};

use crate::{
    MacroCall, ModuleBinding, ModuleExports, ModuleLoader, Path, State, bind_exports,
    steps::{NextLine, Source, has_more, next_line},
};

/// What a macro parameter receives, as its written annotation says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MacroParameter {
    /// `(context : Context)`, the call site
    Context,
    /// `(parameter : Syntax)`, or a parameter without an annotation: one argument
    Syntax,
    /// `(rest : List Syntax)`, the remaining arguments
    Rest,
}

fn macro_parameter(parameter: &Syntax) -> MacroParameter {
    match parameter.as_group() {
        Some([head, _, annotation]) if head.is_name("%annotate") => match annotation.as_group() {
            _ if annotation.is_name("Context") => MacroParameter::Context,
            Some([list, element]) if list.is_name("List") && element.is_name("Syntax") => {
                MacroParameter::Rest
            }
            _ => MacroParameter::Syntax,
        },
        _ => MacroParameter::Syntax,
    }
}

/// The arguments a macro takes, read from the annotations of its function's parameters.  The
/// function is `(%lambda (%clause (parameter ...) body))`, as the `macro` rule writes it; a
/// `Context` can only come first and a `List Syntax` only last.
fn macro_shape(function: &Syntax) -> Option<MacroShape> {
    let [lambda, clause] = function.as_group()? else {
        return None;
    };
    let [head, parameters, ..] = clause.as_group()? else {
        return None;
    };
    if !lambda.is_name("%lambda") || !head.is_name("%clause") {
        return None;
    }
    // Parentheses around one pattern only group it, so `((%annotate rest (List Syntax)))`
    // reads as the one annotated pattern
    let kinds = match parameters.as_group()? {
        [head, ..] if head.is_name("%annotate") => vec![macro_parameter(parameters)],
        items => items.iter().map(macro_parameter).collect::<Vec<_>>(),
    };
    let last = kinds.len().saturating_sub(1);
    let placed = kinds.iter().enumerate().all(|(index, kind)| match kind {
        MacroParameter::Context => index == 0,
        MacroParameter::Rest => index == last,
        MacroParameter::Syntax => true,
    });
    placed.then(|| MacroShape {
        context: kinds.first() == Some(&MacroParameter::Context),
        fixed: kinds
            .iter()
            .filter(|kind| **kind == MacroParameter::Syntax)
            .count(),
        rest: kinds.last() == Some(&MacroParameter::Rest),
    })
}

pub(crate) struct Module<'loader> {
    pub(crate) id: ModuleId,
    pub(crate) source: Arc<SourceFile>,
    pub(crate) loader: &'loader dyn ModuleLoader,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum BlockKind {
    /// A file, which may end in a binding
    File,
    /// An indented block, which may end in a binding and is then a nested module
    Nested,
    /// The fragments and body of a `%let`, with the body's place in the source.  A step
    /// written after the body, as a `where` writes its bindings, could not apply to it, since
    /// notation applies only to the text after it.
    Let { body: Option<Span> },
}

/// The names that a block's lines define in one namespace, each once, in the order of their
/// last definitions.
fn latest(defined: &[Defined], values: bool) -> Vec<Symbol> {
    // Walking back from the end meets each name's last definition first
    let mut seen = std::collections::HashSet::new();
    let backwards: Vec<Symbol> = defined
        .iter()
        .rev()
        .filter_map(|defined| match (defined, values) {
            (Defined::Value(name), true) | (Defined::Type(name), false) => Some(name.clone()),
            _ => None,
        })
        .filter(|name| seen.insert(name.clone()))
        .collect();
    backwards.into_iter().rev().collect()
}

/// The values that a block's lines define and that are still visible at its end, where names
/// have `scopes`, with what each refers to.  They are what a file exports, and the fields of a
/// block that ends in a binding.
fn visible_values(
    defined: &[Defined],
    bindings: &BindingTable,
    scopes: &ScopeSet,
) -> Vec<(Symbol, Target)> {
    latest(defined, true)
        .into_iter()
        .filter_map(|name| {
            match bindings.resolve(&Identifier::new(name.clone(), scopes.clone(), None)) {
                Resolution::Found(binding) if binding.target != Target::Hidden => {
                    Some((name, binding.target.clone()))
                }
                _ => None,
            }
        })
        .collect()
}

/// The types that a block's lines define and that are still visible at its end.
fn visible_types(
    defined: &[Defined],
    bindings: &BindingTable,
    scopes: &ScopeSet,
) -> Vec<(Symbol, TypeTarget)> {
    latest(defined, false)
        .into_iter()
        .filter_map(|name| {
            match bindings.resolve_type(&Identifier::new(name.clone(), scopes.clone(), None)) {
                Resolution::Found(binding) if !matches!(binding.target, TypeTarget::Hidden) => {
                    Some((name, binding.target.clone()))
                }
                _ => None,
            }
        })
        .collect()
}

/// The record of the values that a block leaves visible, which is the value of a block that
/// ends in a binding.  Kernel forms and macros have no value, so the record leaves them out;
/// opening the module still brings them in.  The record has no span, which tells it apart from
/// one the program writes.
fn bindings_record(values: &[(Symbol, Target)], scopes: &ScopeSet) -> Expression {
    Expression::Record {
        fields: values
            .iter()
            .filter(|(_, target)| !matches!(target, Target::Form(_) | Target::Macro { .. }))
            .map(|(name, _)| {
                let label = Identifier::new(name.clone(), ScopeSet::empty(), None);
                let reference = Identifier::new(name.clone(), scopes.clone(), None);
                (label, Expression::Name(reference))
            })
            .collect(),
        span: None,
    }
}

/// Whether a span starts after another in the same source.
fn follows(span: &Span, other: &Span) -> bool {
    Arc::ptr_eq(span.source(), other.source()) && span.start() > other.start()
}

/// The error for a step written after the body of its `%let`.
fn step_after_body(form: KernelForm, span: Option<&Span>) -> Box<Diagnostic> {
    let written = span
        .and_then(|span| span.text().split_whitespace().next())
        .unwrap_or(form.name());
    error(
        "misplaced-form",
        format!("`{written}` cannot come after the expression it would apply to"),
        span,
    )
    .map_note(
        "notation applies only to text after it, and the expression of this block comes before it",
    )
    .map_hint("move the declaration above the expression")
}

/// A name that a block defines, which a file exports when it is still visible at the end.
#[derive(Clone, Debug)]
enum Defined {
    Value(Symbol),
    Type(Symbol),
}

struct Steps {
    fragments: Vec<Fragment>,
    body: Option<Expression>,
    added: ScopeSet,
    defined: Vec<Defined>,
    notation: Vec<NotationBinding>,
}

/// How a block names what its lines define: by the block, the kind and name of the
/// definition, and how many earlier definitions in the block share both.  Adding, removing or
/// moving other lines leaves these names alone, so a module's interface names its definitions
/// the same way, and the code of its importers still finds them, until they themselves change.
/// The clauses of one function, which a group defines once, share a name.
#[derive(Clone)]
struct Naming {
    block: Path,
    earlier: imbl::HashMap<(&'static str, Symbol), usize>,
}

impl Naming {
    fn of(block: Path) -> Self {
        Self {
            block,
            earlier: imbl::HashMap::new(),
        }
    }

    /// The path that names the next definition of this kind and name.
    fn path(&self, kind: &'static str, name: &Symbol) -> Path {
        let earlier = self
            .earlier
            .get(&(kind, name.clone()))
            .copied()
            .unwrap_or(0);
        self.block.child((kind, &**name, earlier))
    }

    /// The naming after one more definition of each of the names.
    fn after(&self, kind: &'static str, names: impl IntoIterator<Item = Symbol>) -> Self {
        Self {
            block: self.block,
            earlier: names
                .into_iter()
                .fold(self.earlier.clone(), |earlier, name| {
                    let count = earlier.get(&(kind, name.clone())).copied().unwrap_or(0);
                    earlier.update((kind, name), count + 1)
                }),
        }
    }
}

/// What a binding fragment produced.
struct FragmentOutcome {
    state: State,
    fragment: Option<Fragment>,
    defined: Vec<Defined>,
    notation: Vec<NotationBinding>,
    /// The module an `%open` opened
    opened: Option<ModuleId>,
    /// The step as a kernel form that the kernel's starting scope reads as the same step, when
    /// the form as written does not
    kernel: Option<Syntax>,
}

impl FragmentOutcome {
    fn of(state: State) -> Self {
        Self {
            state,
            fragment: None,
            defined: Vec::new(),
            notation: Vec::new(),
            opened: None,
            kernel: None,
        }
    }
}

/// A fixity as its declaration spells it, such as `infix left 6`.
fn declared(fixity: &Fixity) -> String {
    match fixity.associativity {
        Associativity::Left => format!("infix left {}", fixity.level),
        Associativity::Right => format!("infix right {}", fixity.level),
        Associativity::None => format!("infix {}", fixity.level),
        Associativity::Prefix => format!("prefix {}", fixity.level),
        Associativity::Postfix => format!("postfix {}", fixity.level),
    }
}

/// A warning for each fixity that an `open` brings for a spelling that already has another
/// one in scope.  The opened fixity wins for the rest of the block.
fn fixity_changes(
    current: &NotationScope,
    opened: &[NotationBinding],
    span: Option<&Span>,
) -> Vector<Diagnostic> {
    opened
        .iter()
        .filter_map(|binding| match binding {
            NotationBinding::Fixity(new) => current
                .fixities
                .get(&new.spelling)
                .filter(|old| (old.associativity, old.level) != (new.associativity, new.level))
                .map(|old| {
                    Diagnostic::warning(
                        "open-fixity",
                        format!("open changes the fixity of {}", new.spelling),
                    )
                    .at_optional(span.cloned())
                    .with_note(format!(
                        "{} was {}, and the opened module declares {}, which holds from here to \
                         the end of the block",
                        new.spelling,
                        declared(old),
                        declared(new)
                    ))
                    .with_hint(
                        "open only the names you need, or open the module in one expression, \
                         as in `Module.( ... )`, where its fixity is wanted",
                    )
                }),
            _ => None,
        })
        .collect()
}

fn error(code: &'static str, message: impl Into<String>, span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(Diagnostic::error(code, message).at_optional(span.cloned()))
}

fn identifier(syntax: &Syntax) -> Option<Identifier> {
    syntax
        .as_name()
        .map(|name| Identifier::new(name.clone(), syntax.scopes.clone(), syntax.span.clone()))
}

fn require_name(syntax: &Syntax, what: &str) -> Outcome<Identifier> {
    identifier(syntax).ok_or_else(|| {
        error(
            "expected-name",
            format!("expected {what}"),
            syntax.span.as_ref(),
        )
    })
}

fn text_of(syntax: &Syntax) -> Option<&str> {
    match &syntax.kind {
        SyntaxKind::Text(text) => Some(text),
        _ => None,
    }
}

fn group_items(syntax: &Syntax) -> Vec<Syntax> {
    match &syntax.kind {
        SyntaxKind::Group(items) => items.to_vec(),
        _ => vec![syntax.clone()],
    }
}

/// The path an `(%import "path")` form names, as written, which surface conversion prints
/// back; the module's id when the form names none.
fn import_path(syntax: &Syntax, module: &ModuleId) -> Symbol {
    group_items(syntax)
        .get(1)
        .and_then(text_of)
        .map(Symbol::from)
        .unwrap_or_else(|| module.clone())
}

fn pushed<T>(items: Vec<T>, item: T) -> Vec<T> {
    let mut items = items;
    items.push(item);
    items
}

fn kernel_constructor(constructor: KernelConstructor) -> Arc<ConstructorInfo> {
    Arc::new(ConstructorInfo::kernel(constructor))
}

impl Module<'_> {
    /// Expands a file, and computes what it exports.
    pub(crate) fn file(
        &self,
        root: ScopeSet,
        state: State,
    ) -> Outcome<(Expression, ModuleExports, bool, State)> {
        let path = Path::named(("file", &*self.id));
        let (steps, state) = self.steps(
            vec![Source::of_file(&self.source, root.clone())],
            state,
            path,
            BlockKind::File,
        )?;
        let final_scopes = root.union(&steps.added);
        let values = visible_values(&steps.defined, &state.bindings, &final_scopes);
        let types = visible_types(&steps.defined, &state.bindings, &final_scopes);
        let ends_in_binding = steps.body.is_none();
        let body = steps
            .body
            .unwrap_or_else(|| bindings_record(&values, &final_scopes));
        let expression = Expression::Let {
            fragments: steps.fragments.into(),
            body: Arc::new(body),
            span: None,
        };
        let exports = ModuleExports {
            id: self.id.clone(),
            values,
            types,
            notation: steps.notation,
            bindings: state.bindings.clone(),
            final_scopes: final_scopes.clone(),
        };
        Ok((expression, exports, ends_in_binding, state))
    }

    /// Expands the lines of a block, one step at a time.
    fn steps(
        &self,
        sources: Vec<Source>,
        state: State,
        path: Path,
        kind: BlockKind,
    ) -> Outcome<(Steps, State)> {
        let mut sources = sources;
        let mut state = state;
        let mut added = ScopeSet::of(path.scope("let"));
        let mut fragments: Vec<Fragment> = Vec::new();
        let mut defined: Vec<Defined> = Vec::new();
        let mut notation: Vec<NotationBinding> = Vec::new();
        let mut body: Option<Expression> = None;
        // Names the current recursive group defines, to reject duplicates
        let mut group_names: Vec<Symbol> = Vec::new();
        let mut naming = Naming::of(path);
        // How many lines before changed the scopes of the rest of the block, which names the
        // scope the next such line adds
        let mut scope_steps = 0_usize;
        let mut index = 0_usize;
        while let Some(line) = next_line(&sources, &added, &state, &|syntax| {
            self.fragment_form(syntax, &state).is_some()
        })? {
            let is_last = !has_more(&line.rest, &state)?;
            sources = line.rest;
            state = state.with_reading(line.read);
            let line_path = path.child(index);
            index += 1;
            let uses = program_rule_uses(&line.syntax, &state);
            if !uses.is_empty() {
                state =
                    state.with_rule_uses(line.span.as_ref().or(line.syntax.span.as_ref()), uses);
            }
            let calls_macro = self.head_macro(&line.syntax, &state).is_some();
            let program_call = self.is_program_macro(&line.syntax, &state);
            let call_span = line.syntax.span.clone().or_else(|| line.span.clone());
            let (expanded, received) =
                self.expand_macros(line.syntax.clone(), &state, line_path, &[])?;
            if let Some(received) = &received {
                state = state.with_expansion(&line.syntax, received, &expanded, !program_call);
            }
            // The expansion of a call of the program's own macro is located at the call
            let line = NextLine {
                syntax: if program_call {
                    Syntax {
                        span: call_span.clone(),
                        ..expanded
                    }
                } else {
                    expanded
                },
                span: line.span,
                read: None,
                rest: Vec::new(),
            };
            // A macro that expands to a block of bindings on a binding line puts the block's
            // lines into this block, in place of its call, and each line is located at the call
            let ends_file = is_last && kind == BlockKind::File;
            if calls_macro
                && (!is_last || ends_file)
                && let Some(lines) = self.block_of_bindings(&line.syntax, &state, is_last)
            {
                sources = pushed(
                    sources,
                    Source::Syntax {
                        items: lines
                            .into_iter()
                            .map(|line| Syntax {
                                span: call_span.clone(),
                                ..line
                            })
                            .collect(),
                        index: 0,
                    },
                );
                continue;
            }
            match self.fragment_form(&line.syntax, &state) {
                Some(form) => {
                    let line_span = line.span.as_ref().or(line.syntax.span.as_ref());
                    if let BlockKind::Let { body: Some(body) } = &kind
                        && !form.is_value_fragment()
                        && line_span.is_some_and(|span| follows(span, body))
                    {
                        return Err(step_after_body(form, line_span));
                    }
                    let step_scope = path.child(("step", scope_steps)).scope("step");
                    let outcome =
                        self.fragment(form, &line.syntax, state, step_scope, line_path, &naming)?;
                    state = outcome.state;
                    naming = naming.after(
                        "type",
                        outcome.defined.iter().filter_map(|defined| match defined {
                            Defined::Type(name) => Some(name.clone()),
                            Defined::Value(_) => None,
                        }),
                    );
                    if form == KernelForm::Macro {
                        naming = naming.after(
                            "macro",
                            outcome.defined.iter().filter_map(|defined| match defined {
                                Defined::Value(name) => Some(name.clone()),
                                Defined::Type(_) => None,
                            }),
                        );
                    }
                    defined.extend(outcome.defined);
                    notation.extend(outcome.notation);
                    if form.is_value_fragment() {
                        if let Some(fragment) = outcome.fragment {
                            let merged = merge_clauses(&fragments, &fragment);
                            match merged {
                                Some(previous) => {
                                    let last = fragments.len() - 1;
                                    fragments[last] = previous;
                                }
                                None => {
                                    if let Some(name) = defined_name(&fragment)
                                        && group_names.contains(&name)
                                    {
                                        return Err(error(
                                            "duplicate-definition",
                                            format!(
                                                "`{name}` is defined twice in one recursive group"
                                            ),
                                            fragment.span(),
                                        )
                                        .map_note(
                                            "clauses of one function must be on consecutive lines",
                                        ));
                                    }
                                    group_names.extend(defined_name(&fragment));
                                    fragments.push(fragment);
                                }
                            }
                        }
                    } else {
                        naming = naming.after("value", std::mem::take(&mut group_names));
                        scope_steps += 1;
                        added = added.with(step_scope);
                        fragments.push(Fragment::Step {
                            form: Symbol::from(form.name()),
                            syntax: line.syntax.clone(),
                            kernel: outcome.kernel,
                            notation: state.notation.clone(),
                            module: outcome.opened,
                            span: line.span.clone(),
                        });
                        // A macro definition also defines its hidden function, which starts
                        // the recursive group after the step
                        fragments.extend(outcome.fragment);
                    }
                    if is_last && matches!(kind, BlockKind::Let { .. }) {
                        return Err(error(
                            "block-ends-in-binding",
                            "this block ends in a binding, but a block must end in an expression",
                            line.span.as_ref(),
                        ));
                    }
                }
                None => {
                    if !is_last {
                        return Err(error(
                            "expression-before-end",
                            "this line is an expression, but only the last line of a block can be an expression",
                            line.span.as_ref(),
                        )
                        .map_note("a block is a chain of bindings followed by one value; bind this value to a name or move it to the end of the block"));
                    }
                    let (expression, after) = self.expression(&line.syntax, state, line_path)?;
                    state = after;
                    body = Some(match (program_call, &call_span) {
                        (true, Some(call)) => located(expression, call),
                        _ => expression,
                    });
                }
            }
        }
        Ok((
            Steps {
                fragments,
                body,
                added,
                defined,
                notation,
            },
            state,
        ))
    }

    fn resolve_form(&self, syntax: &Syntax, state: &State) -> Option<KernelForm> {
        match self.head_target(syntax, state)? {
            Target::Form(form) => Some(form),
            _ => None,
        }
    }

    /// What the head of a group refers to: a name's binding, or the field of a module known at
    /// compile time that a qualified name such as `Form.clause` projects, since a form or a
    /// macro can be a field of a module as well as a name.
    fn head_target(&self, syntax: &Syntax, state: &State) -> Option<Target> {
        match (identifier(syntax), syntax.as_group()) {
            (Some(name), _) => match state.bindings.resolve(&name) {
                Resolution::Found(binding) => Some(binding.target.clone()),
                _ => None,
            },
            (None, Some([field, module, label])) => {
                let is_field = matches!(
                    identifier(field).map(|field| state.bindings.resolve(&field)),
                    Some(Resolution::Found(Binding {
                        target: Target::Form(KernelForm::Field),
                        ..
                    }))
                );
                let module = match state.bindings.resolve(&identifier(module)?) {
                    Resolution::Found(Binding {
                        target: Target::Module(id),
                        ..
                    }) if is_field => id.clone(),
                    _ => return None,
                };
                let label = label.as_name()?;
                let exports = self
                    .loader
                    .load(&module, &self.id, syntax.span.clone())
                    .ok()?;
                exports
                    .values
                    .iter()
                    .rev()
                    .find(|(name, _)| name == label)
                    .map(|(_, target)| target.clone())
                    .filter(|target| matches!(target, Target::Form(_) | Target::Macro { .. }))
            }
            _ => None,
        }
    }

    fn head_form(&self, syntax: &Syntax, state: &State) -> Option<KernelForm> {
        syntax
            .as_group()
            .and_then(|items| items.first())
            .and_then(|head| self.resolve_form(head, state))
    }

    fn fragment_form(&self, syntax: &Syntax, state: &State) -> Option<KernelForm> {
        self.head_form(syntax, state)
            .filter(|form| form.is_fragment())
    }

    // Binding fragments

    fn fragment(
        &self,
        form: KernelForm,
        syntax: &Syntax,
        state: State,
        step: Scope,
        path: Path,
        naming: &Naming,
    ) -> Outcome<FragmentOutcome> {
        let items = group_items(syntax);
        let span = syntax.span.as_ref();
        match form {
            KernelForm::Define => self.define(&items, span, state, path, naming),
            KernelForm::Signature => match items.as_slice() {
                [_, name, annotation] => {
                    let name = require_name(name, "the name a signature is for")?;
                    let annotation = self.type_syntax(annotation)?;
                    Ok(FragmentOutcome {
                        fragment: Some(Fragment::Signature {
                            name,
                            annotation,
                            span: span.cloned(),
                        }),
                        ..FragmentOutcome::of(state)
                    })
                }
                _ => Err(error(
                    "malformed-signature",
                    "`%signature` takes a name and a type",
                    span,
                )),
            },
            KernelForm::Data => self.data(&items, span, state, naming),
            KernelForm::Open => match items.as_slice() {
                [head, module] => {
                    let kernel = Syntax::group(
                        [
                            Syntax::name(
                                KernelForm::Open.name(),
                                head.span.clone(),
                                head.scopes.clone(),
                            ),
                            self.kernel_module(module, &state),
                        ],
                        span.cloned(),
                    );
                    let (exports, state) = self.static_module(module, state)?;
                    let scopes = self.module_scopes(module, &state).with(step);
                    let bindings = bind_exports(&state.bindings, &exports, &scopes, span.cloned());
                    let changed = fixity_changes(&state.notation, &exports.notation, span);
                    let notation = Arc::new(state.notation.apply_all(&exports.notation));
                    let opened = ModuleBinding::Exports {
                        module: exports.id.clone(),
                        scopes,
                        span: span.cloned(),
                    };
                    Ok(FragmentOutcome {
                        opened: Some(exports.id.clone()),
                        kernel: Some(kernel),
                        ..FragmentOutcome::of(
                            State {
                                bindings,
                                notation,
                                warnings: state.warnings.clone() + changed,
                                ..state
                            }
                            .with_module_binding(opened),
                        )
                    })
                }
                _ => Err(error("malformed-open", "`%open` takes one module", span)),
            },
            KernelForm::Syntax => self.syntax_rule(&items, syntax, state),
            KernelForm::Fixity => self.fixity(&items, span, state),
            KernelForm::Token => self.token(&items, span, state),
            KernelForm::Alias => self.alias(&items, span, state, step, naming),
            KernelForm::Hide => self.hide(&items, span, state, step),
            KernelForm::Mixfix => {
                match items.get(1).and_then(Syntax::as_name).map(|name| &**name) {
                    Some(setting @ ("on" | "off")) => {
                        let binding = NotationBinding::Mixfix(setting == "on");
                        Ok(self.with_notation(state, binding))
                    }
                    _ => Err(error(
                        "malformed-mixfix",
                        "`%mixfix` takes `on` or `off`",
                        span,
                    )),
                }
            }
            KernelForm::Macro => self.macro_definition(&items, span, state, step, path, naming),
            other => Err(error(
                "internal",
                format!("`{}` is not a binding fragment", other.name()),
                span,
            )),
        }
    }

    /// `(%macro name function)`: the function becomes a hidden definition, and the name a
    /// macro that importing modules can call.  The function is a value of the recursive group
    /// after the macro's line, read with the scope of that group, so it can use the helpers
    /// defined below it.
    #[allow(clippy::too_many_arguments)]
    fn macro_definition(
        &self,
        items: &[Syntax],
        span: Option<&Span>,
        state: State,
        step: Scope,
        path: Path,
        naming: &Naming,
    ) -> Outcome<FragmentOutcome> {
        let [_, name, function] = items else {
            return Err(error(
                "malformed-macro",
                "`%macro` takes a name and a function",
                span,
            ));
        };
        let name = require_name(name, "the name of the macro")?;
        let shape = macro_shape(function).ok_or_else(|| {
            error(
                "malformed-macro",
                "a macro is a function of one clause whose parameters are an optional \
                 `(context : Context)`, `Syntax` parameters, and an optional final \
                 `(rest : List Syntax)`",
                span,
            )
        })?;
        let named = naming.path("macro", &name.name);
        let hidden = Identifier::new(
            Symbol::from(crate::macro_function_name(&name.name)),
            name.scopes.with(named.scope("macro")),
            name.span.clone(),
        );
        let (value, state) =
            self.expression(&function.with_scope(step), state, path.child("function"))?;
        let id = named.variable();
        let state = self.bind_value(state, &hidden, Target::Variable(id));
        let state = self.bind_value(
            state,
            &name,
            Target::Macro {
                module: self.id.clone(),
                function: id,
                shape,
            },
        );
        Ok(FragmentOutcome {
            defined: vec![Defined::Value(name.name.clone())],
            fragment: Some(Fragment::Define {
                name: hidden,
                value,
                span: span.cloned(),
            }),
            ..FragmentOutcome::of(state)
        })
    }

    /// The macro a group's head names, if it names one.
    fn head_macro(
        &self,
        syntax: &Syntax,
        state: &State,
    ) -> Option<(ModuleId, meta_lisp_kernel::VariableId, MacroShape)> {
        match self.head_target(syntax.as_group()?.first()?, state)? {
            Target::Macro {
                module,
                function,
                shape,
            } => Some((module, function, shape)),
            _ => None,
        }
    }

    /// Whether a tree calls a macro that the program defines, rather than the bundled library.
    fn is_program_macro(&self, syntax: &Syntax, state: &State) -> bool {
        self.head_macro(syntax, state)
            .is_some_and(|(module, _, _)| !self.loader.is_bundled(&module))
    }

    /// The tree with calls of macros at its head expanded, until its head names no macro, and
    /// the first call as its macro received it, its head and its arguments, when the tree is a
    /// call.  Each expansion is one step of a loop rather than a nested call, so a long chain of
    /// expansions needs no deep stack.  `chain` names the macros already expanded on the way
    /// to this tree, outermost first.
    fn expand_macros(
        &self,
        syntax: Syntax,
        state: &State,
        path: Path,
        chain: &[Symbol],
    ) -> Outcome<(Syntax, Option<Vec<Syntax>>)> {
        let start = (
            syntax,
            chain.iter().cloned().collect::<Vector<Symbol>>(),
            None,
        );
        let finished =
            std::iter::repeat(()).try_fold(start, |(syntax, chain, first), ()| {
                match self.head_macro(&syntax, state) {
                    None => ControlFlow::Break(Ok((syntax, first))),
                    Some((module, function, shape)) => {
                        match self
                            .expand_call(&syntax, &module, function, shape, path, &chain, state)
                        {
                            Ok((received, result)) => {
                                let name = syntax
                                    .head_name()
                                    .cloned()
                                    .unwrap_or_else(|| Symbol::from("a macro"));
                                ControlFlow::Continue((
                                    result,
                                    chain + Vector::unit(name),
                                    first.or(Some(received)),
                                ))
                            }
                            Err(error) => ControlFlow::Break(Err(error)),
                        }
                    }
                }
            });
        finished
            .break_value()
            .expect("an endless fold only stops by breaking")
    }

    /// One expansion of a macro call, and the call as the macro received it, before the
    /// introduction scope.  The macro runs on its arguments with a fresh introduction scope,
    /// which is flipped on its result: names the macro introduces get the scope, and names from
    /// the call lose it, so neither can capture the other.
    #[allow(clippy::too_many_arguments)]
    fn expand_call(
        &self,
        syntax: &Syntax,
        module: &ModuleId,
        function: VariableId,
        shape: MacroShape,
        path: Path,
        chain: &Vector<Symbol>,
        state: &State,
    ) -> Outcome<(Vec<Syntax>, Syntax)> {
        if *module == self.id {
            let head = syntax
                .as_group()
                .and_then(|items| items.first())
                .unwrap_or(syntax);
            let named = head.as_name().map_or_else(
                || "this macro".to_owned(),
                |name| format!("the macro `{name}`"),
            );
            return Err(Box::new(
                Diagnostic::error(
                    "macro-phase",
                    format!("{named} is defined in this module, so it cannot be called here"),
                )
                .at_optional(syntax.span.clone())
                .with_note(
                    "a macro runs while its callers are read, so its module must be compiled first",
                )
                .with_hint("move the macro to a module of its own, and import that module here"),
            ));
        }
        let depth = chain.len();
        if self
            .loader
            .depth_limit()
            .is_some_and(|limit| depth >= limit)
        {
            // The chain, innermost expansion first
            let last = chain
                .iter()
                .rev()
                .take(5)
                .map(|name| format!("`{name}`"))
                .collect::<Vec<_>>()
                .join(", from ");
            return Err(error(
                "expansion-limit",
                format!("macro expansion went {depth} levels deep without finishing"),
                syntax.span.as_ref(),
            )
            .map_note(&format!("the last expansions were {last}"))
            .map_hint("raise or turn off `depth-limit` in the `[expansion]` table of mlisp.toml"));
        }
        let introduction = path.child(("macro", depth)).scope("introduction");
        // An indented group after the call is one argument, the tree of its line, or the block
        // form of its lines; a group of bindings that a rule's `bindings` hole read stays a
        // block, which the macro can put where bindings go
        let received = syntax
            .as_group()
            .expect("a macro call is a group")
            .iter()
            .map(|item| match &item.kind {
                SyntaxKind::Block(block) if !block.bindings_only => {
                    self.quoted_block(block, &item.scopes, &kernel_scopes(state), state)
                }
                _ => Ok(item.clone()),
            })
            .collect::<Outcome<Vec<_>>>()?;
        let items = received
            .iter()
            .map(|item| item.with_scope(introduction))
            .collect::<Vec<_>>();
        let (head, arguments) = items.split_first().expect("a macro call has a head");
        let fits = if shape.rest {
            arguments.len() >= shape.fixed
        } else {
            arguments.len() == shape.fixed
        };
        if !fits {
            return Err(error(
                "macro-arity",
                format!(
                    "`{}` takes {}{} argument{}, but this call gives {}",
                    head.as_name().map_or("this macro", |name| &**name),
                    if shape.rest { "at least " } else { "" },
                    shape.fixed,
                    if shape.fixed == 1 { "" } else { "s" },
                    arguments.len()
                ),
                syntax.span.as_ref(),
            ));
        }
        let call = MacroCall {
            context: shape.context.then(|| head.clone()),
            fixed: arguments[..shape.fixed].to_vec(),
            rest: shape.rest.then(|| arguments[shape.fixed..].to_vec()),
            bindings: state.bindings.clone(),
        };
        let result = self
            .loader
            .run_macro(&self.id, module, function, call, syntax.span.clone())?
            .flip_scope(introduction);
        Ok((received, result))
    }

    fn with_notation(&self, state: State, binding: NotationBinding) -> FragmentOutcome {
        let notation = Arc::new(state.notation.apply(&binding));
        FragmentOutcome {
            notation: vec![binding],
            ..FragmentOutcome::of(State { notation, ..state })
        }
    }

    fn bind_value(&self, state: State, name: &Identifier, target: Target) -> State {
        let binding = Binding {
            scopes: name.scopes.clone(),
            target,
            span: name.span.clone(),
        };
        State {
            bindings: state.bindings.bind(&name.name, binding.clone()),
            ..state
        }
        .with_module_binding(ModuleBinding::Value(name.name.clone(), binding))
    }

    fn bind_type(&self, state: State, name: &Identifier, target: TypeTarget) -> State {
        let binding = Binding {
            scopes: name.scopes.clone(),
            target,
            span: name.span.clone(),
        };
        State {
            bindings: state.bindings.bind_type(&name.name, binding.clone()),
            ..state
        }
        .with_module_binding(ModuleBinding::Type(name.name.clone(), binding))
    }

    /// `(%define name value)`, or the function shape `(%define (name pattern ...) body)` that
    /// definition lines produce, with an optional `%when` guard before the body.
    fn define(
        &self,
        items: &[Syntax],
        span: Option<&Span>,
        state: State,
        path: Path,
        naming: &Naming,
    ) -> Outcome<FragmentOutcome> {
        let (head, operands) = items.get(1).zip(items.get(2..)).ok_or_else(|| {
            error(
                "malformed-define",
                "`%define` takes a name and a value",
                span,
            )
        })?;
        match &head.kind {
            SyntaxKind::Group(left) => {
                let (name, patterns) = left
                    .split_first()
                    .ok_or_else(|| error("malformed-define", "a definition needs a name", span))?;
                let name = require_name(name, "the name being defined")?;
                if self.is_constructor(&name, &state) {
                    return Err(error(
                        "unsupported-destructuring",
                        format!(
                            "`{}` is a constructor; destructuring bindings are not implemented yet",
                            name.name
                        ),
                        span,
                    ));
                }
                if patterns.is_empty() {
                    match operands {
                        [value] => self.define_value(name, value, span, state, path, naming),
                        _ => Err(error(
                            "malformed-define",
                            "a value definition takes one value",
                            span,
                        )),
                    }
                } else {
                    let clause = self.clause_from_parts(patterns, operands, span, &state, path)?;
                    let (clause, state) = clause;
                    let value = Expression::Lambda {
                        clauses: Arc::from([clause]),
                        span: span.cloned(),
                    };
                    Ok(self.defined_value(name, value, span, state, naming))
                }
            }
            _ => match operands {
                [value] => {
                    let name = require_name(head, "the name being defined")?;
                    self.define_value(name, value, span, state, path, naming)
                }
                _ => Err(error(
                    "malformed-define",
                    "`%define` takes a name and a value",
                    span,
                )),
            },
        }
    }

    fn is_constructor(&self, name: &Identifier, state: &State) -> bool {
        matches!(
            state.bindings.resolve(name),
            Resolution::Found(Binding {
                target: Target::Constructor(_),
                ..
            })
        )
    }

    fn define_value(
        &self,
        name: Identifier,
        value: &Syntax,
        span: Option<&Span>,
        state: State,
        path: Path,
        naming: &Naming,
    ) -> Outcome<FragmentOutcome> {
        // A name bound to an import is a module known at compile time
        if self.head_form(value, &state) == Some(KernelForm::Import) {
            let (exports, state) = self.static_module(value, state)?;
            let state = self.bind_value(state, &name, Target::Module(exports.id.clone()));
            let path = import_path(value, &exports.id);
            return Ok(FragmentOutcome {
                defined: vec![Defined::Value(name.name.clone())],
                fragment: Some(Fragment::Module {
                    name,
                    path,
                    span: span.cloned(),
                }),
                ..FragmentOutcome::of(state)
            });
        }
        let (value, state) = self.expression(value, state, path.child("value"))?;
        Ok(self.defined_value(name, value, span, state, naming))
    }

    fn defined_value(
        &self,
        name: Identifier,
        value: Expression,
        span: Option<&Span>,
        state: State,
        naming: &Naming,
    ) -> FragmentOutcome {
        let variable = naming.path("value", &name.name).variable();
        let state = self.bind_value(state, &name, Target::Variable(variable));
        FragmentOutcome {
            defined: vec![Defined::Value(name.name.clone())],
            fragment: Some(Fragment::Define {
                name,
                value,
                span: span.cloned(),
            }),
            ..FragmentOutcome::of(state)
        }
    }

    /// `(%data Name (parameter ...) constructor ...)`.
    fn data(
        &self,
        items: &[Syntax],
        span: Option<&Span>,
        state: State,
        naming: &Naming,
    ) -> Outcome<FragmentOutcome> {
        // `(%data Name (parameter ...) constructor ...)`, or `(%data (Name parameter ...)
        // constructor ...)` as the Lisp surface writes it
        let combined = items
            .get(1)
            .and_then(Syntax::as_group)
            .and_then(|header| header.split_first())
            .map(|(name, parameters)| {
                (
                    name.clone(),
                    Syntax::group(parameters.to_vec(), items[1].span.clone()),
                    items[2..].to_vec(),
                )
            });
        let separate = || match items {
            [_, name, parameters, constructors @ ..] => {
                Some((name.clone(), parameters.clone(), constructors.to_vec()))
            }
            _ => None,
        };
        let Some((name, parameters, constructors)) = combined.or_else(separate) else {
            return Err(error(
                "malformed-data",
                "`%data` takes a name, a group of parameters and constructors",
                span,
            ));
        };
        let (name, parameters, constructors) = (&name, &parameters, constructors.as_slice());
        if constructors.is_empty() {
            return Err(error(
                "malformed-data",
                "a data type needs at least one constructor",
                span,
            ));
        }
        let name = require_name(name, "the name of the data type")?;
        let path = naming.path("type", &name.name);
        let data_scope = path.scope("data");
        let id = TypeId::Declared(path.hash());
        let parameters: Vec<Identifier> = group_items(&parameters.with_scope(data_scope))
            .iter()
            .map(|parameter| require_name(parameter, "a type parameter"))
            .collect::<Outcome<_>>()?;
        let state = self.bind_type(state, &name, TypeTarget::Data(id));
        let state = parameters
            .iter()
            .enumerate()
            .fold(state, |state, (index, parameter)| {
                self.bind_type(
                    state,
                    parameter,
                    TypeTarget::Parameter(VariableId(path.child(("parameter", index)).hash())),
                )
            });
        let declarations: Vec<ConstructorDeclaration> = constructors
            .iter()
            .enumerate()
            .map(|(index, constructor)| {
                let parts = group_items(constructor);
                let (constructor_name, fields) = parts.split_first().ok_or_else(|| {
                    error(
                        "malformed-data",
                        "a constructor needs a name",
                        constructor.span.as_ref(),
                    )
                })?;
                let constructor_name = require_name(constructor_name, "a constructor name")?;
                let fields = fields
                    .iter()
                    .map(|field| self.type_syntax(&field.with_scope(data_scope)))
                    .collect::<Outcome<Vec<_>>>()?;
                let info = Arc::new(ConstructorInfo {
                    id: ConstructorId::Declared(path.child(("constructor", index)).hash()),
                    name: constructor_name.name.clone(),
                    arity: fields.len(),
                    index,
                    data: id,
                });
                Ok(ConstructorDeclaration {
                    info,
                    name: constructor_name,
                    fields: fields.into(),
                })
            })
            .collect::<Outcome<_>>()?;
        let state = declarations.iter().fold(state, |state, declaration| {
            self.bind_value(
                state,
                &declaration.name,
                Target::Constructor(declaration.info.clone()),
            )
        });
        let defined = std::iter::once(Defined::Type(name.name.clone()))
            .chain(
                declarations
                    .iter()
                    .map(|declaration| Defined::Value(declaration.name.name.clone())),
            )
            .collect();
        Ok(FragmentOutcome {
            defined,
            fragment: Some(Fragment::Data(Arc::new(DataDeclaration {
                id,
                name,
                parameters: parameters.into(),
                constructors: declarations.into(),
                span: span.cloned(),
            }))),
            ..FragmentOutcome::of(state)
        })
    }

    /// The exports of a module named by an expression known at compile time: an import, a
    /// name bound to one, or a field of such a module that is a module itself, as
    /// `Lisp.Notation` is.
    fn static_module(&self, syntax: &Syntax, state: State) -> Outcome<(Arc<ModuleExports>, State)> {
        match self.head_form(syntax, &state) {
            Some(KernelForm::Field) => match group_items(syntax).as_slice() {
                [_, record, label] => {
                    let (exports, state) = self.static_module(record, state)?;
                    let label = require_name(label, "a field name")?;
                    let field = exports.values.iter().find(|(name, _)| *name == label.name);
                    match field {
                        Some((_, Target::Module(id))) => {
                            let exports = self.loader.load(id, &self.id, syntax.span.clone())?;
                            Ok((exports, state))
                        }
                        Some(_) => Err(error(
                            "not-a-module",
                            format!(
                                "the field `{}` of `{}` is not a module known at compile time",
                                label.name, exports.id
                            ),
                            syntax.span.as_ref(),
                        )),
                        None => Err(error(
                            "missing-field",
                            format!("the module `{}` has no field `{}`", exports.id, label.name),
                            syntax.span.as_ref(),
                        )),
                    }
                }
                _ => Err(error(
                    "malformed-field",
                    "`%field` takes a record and a field name",
                    syntax.span.as_ref(),
                )),
            },
            Some(KernelForm::Import) => match group_items(syntax).as_slice() {
                [_, path] => {
                    let path = text_of(path).ok_or_else(|| {
                        error(
                            "malformed-import",
                            "`%import` takes a string literal",
                            syntax.span.as_ref(),
                        )
                    })?;
                    let exports = self.loader.load(path, &self.id, syntax.span.clone())?;
                    // The module's bindings come along, so that trees its macros and templates
                    // build resolve where they were written
                    let imports = state.imports.clone() + imbl::Vector::unit(exports.id.clone());
                    let bindings = state.bindings.union(&exports.bindings);
                    Ok((
                        exports,
                        State {
                            imports,
                            bindings,
                            ..state
                        },
                    ))
                }
                _ => Err(error(
                    "malformed-import",
                    "`%import` takes one path",
                    syntax.span.as_ref(),
                )),
            },
            _ => {
                let name = identifier(syntax).ok_or_else(|| {
                    error(
                        "not-a-module",
                        "this is not a module known at compile time; write an import or a name bound to one",
                        syntax.span.as_ref(),
                    )
                })?;
                match state.bindings.resolve(&name) {
                    Resolution::Found(Binding {
                        target: Target::Module(id),
                        ..
                    }) => {
                        let exports = self.loader.load(id, &self.id, syntax.span.clone())?;
                        Ok((exports, state))
                    }
                    _ => Err(error(
                        "not-a-module",
                        format!("`{}` is not a module known at compile time", name.name),
                        syntax.span.as_ref(),
                    )),
                }
            }
        }
    }

    /// A module expression in kernel terms, which the kernel's starting scope reads as the same
    /// module, as `mlisp expand` prints it: `%import` and `%field` by their kernel names, a name
    /// that the module's starting scope binds, such as the prelude's `Float`, as an import of
    /// the module it names, and any other name as written, since the module binds it itself.
    fn kernel_module(&self, syntax: &Syntax, state: &State) -> Syntax {
        let named = |form: KernelForm, head: &Syntax| {
            Syntax::name(form.name(), head.span.clone(), head.scopes.clone())
        };
        match (self.head_form(syntax, state), syntax.as_group()) {
            (Some(KernelForm::Import), Some([head, path])) => Syntax::group(
                [named(KernelForm::Import, head), path.clone()],
                syntax.span.clone(),
            ),
            (Some(KernelForm::Field), Some([head, record, label])) => Syntax::group(
                [
                    named(KernelForm::Field, head),
                    self.kernel_module(record, state),
                    label.clone(),
                ],
                syntax.span.clone(),
            ),
            _ => match identifier(syntax).map(|name| state.bindings.resolve(&name)) {
                Some(Resolution::Found(Binding {
                    target: Target::Module(id),
                    span: None,
                    ..
                })) => Syntax::group(
                    [
                        Syntax::name(KernelForm::Import.name(), None, ScopeSet::empty()),
                        Syntax::new(
                            SyntaxKind::Text(Arc::from(&*self.loader.import_path(id, &self.id))),
                            None,
                            ScopeSet::empty(),
                        ),
                    ],
                    syntax.span.clone(),
                ),
                _ => syntax.clone(),
            },
        }
    }

    /// The scopes that the names an `open` of a module expression brings in get: those of the
    /// expression's first name, or for a field such as `Lisp.Notation`, of the module it is a
    /// field of, since a projection rule's template writes the `%field` around it.
    fn module_scopes(&self, syntax: &Syntax, state: &State) -> ScopeSet {
        match (self.head_form(syntax, state), syntax.as_group()) {
            (Some(KernelForm::Field), Some([_, record, _])) => self.module_scopes(record, state),
            _ => first_name_scopes(syntax),
        }
    }

    /// `(%syntax category [level] (piece ...) template)`.
    fn syntax_rule(
        &self,
        items: &[Syntax],
        syntax: &Syntax,
        state: State,
    ) -> Outcome<FragmentOutcome> {
        let span = syntax.span.as_ref();
        let (category, level, pieces, template) = match items {
            [_, category, pieces, template] => (category, None, pieces, template),
            [_, category, level, pieces, template] => (category, Some(level), pieces, template),
            _ => {
                return Err(error(
                    "malformed-syntax",
                    "`%syntax` takes a category, an optional level, a group of pieces and a template",
                    span,
                ));
            }
        };
        let category = require_name(category, "a category")?;
        let level = match level {
            None => Level::Number(0),
            Some(level) => match &level.kind {
                SyntaxKind::Integer(value) => {
                    Level::Number(u32::try_from(&**value).map_err(|_| {
                        error(
                            "malformed-syntax",
                            "a level must be a small integer",
                            level.span.as_ref(),
                        )
                    })?)
                }
                SyntaxKind::Name(name) if &**name == "application" => Level::Application,
                _ => {
                    return Err(error(
                        "malformed-syntax",
                        "a level is an integer or `application`",
                        level.span.as_ref(),
                    ));
                }
            },
        };
        let pieces = parse_pieces(&group_items(pieces))?;
        if pieces.is_empty() {
            return Err(error(
                "malformed-syntax",
                "a syntax rule needs at least one piece",
                span,
            ));
        }
        let template = self.template(template, &state)?;
        // The template was read with the scopes of the rule's line, which its category carries
        // too; a name that another rule's template put in it has other scopes
        let rule = SyntaxRule {
            category: category.name,
            level,
            pieces: pieces.into(),
            definition_scopes: category.scopes,
            template,
            origin: span.cloned(),
        };
        Ok(self.with_notation(state, NotationBinding::Rule(Arc::new(rule))))
    }

    /// A template, read from its indented block when it has one.
    fn template(&self, template: &Syntax, state: &State) -> Outcome<Syntax> {
        match &template.kind {
            SyntaxKind::Block(block) => {
                let reading = State {
                    notation: block.notation.clone(),
                    ..state.clone()
                };
                let sources = vec![Source::of_block(block, template.scopes.clone())];
                let line = next_line(&sources, &ScopeSet::empty(), &reading, &|syntax| {
                    self.fragment_form(syntax, &reading).is_some()
                })?
                .ok_or_else(|| {
                    error(
                        "malformed-syntax",
                        "a template block is empty",
                        template.span.as_ref(),
                    )
                })?;
                if has_more(&line.rest, &reading)? {
                    return Err(error(
                        "malformed-syntax",
                        "a template must be one expression; continue it on more indented lines",
                        template.span.as_ref(),
                    ));
                }
                Ok(line.syntax)
            }
            _ => Ok(template.clone()),
        }
    }

    /// `(%fixity associativity level name ...)`.
    fn fixity(
        &self,
        items: &[Syntax],
        span: Option<&Span>,
        state: State,
    ) -> Outcome<FragmentOutcome> {
        let [_, associativity, level, names @ ..] = items else {
            return Err(error(
                "malformed-fixity",
                "`%fixity` takes an associativity, a level and names",
                span,
            ));
        };
        let associativity = match associativity.as_name().map(|name| &**name) {
            Some("left") => Associativity::Left,
            Some("right") => Associativity::Right,
            Some("none") => Associativity::None,
            Some("prefix") => Associativity::Prefix,
            Some("postfix") => Associativity::Postfix,
            _ => {
                return Err(error(
                    "malformed-fixity",
                    "an associativity is `left`, `right`, `none`, `prefix` or `postfix`",
                    associativity.span.as_ref(),
                ));
            }
        };
        let level = match &level.kind {
            SyntaxKind::Integer(value) => u32::try_from(&**value).map_err(|_| {
                error(
                    "malformed-fixity",
                    "a level must be a small non-negative integer",
                    level.span.as_ref(),
                )
            })?,
            _ => {
                return Err(error(
                    "malformed-fixity",
                    "a level is an integer literal",
                    level.span.as_ref(),
                ));
            }
        };
        let fixities: Vec<Fixity> = names
            .iter()
            .map(|name| {
                let spelling = require_name(name, "a mixfix name")?.name;
                let elements = mixfix_elements(&spelling).ok_or_else(|| {
                    error(
                        "malformed-fixity",
                        format!("`{spelling}` is not a mixfix name"),
                        name.span.as_ref(),
                    )
                })?;
                let starts_with_hole = matches!(elements.first(), Some(MixfixElement::Hole));
                let ends_with_hole = matches!(elements.last(), Some(MixfixElement::Hole));
                let fits = match associativity {
                    Associativity::Left | Associativity::Right | Associativity::None => {
                        starts_with_hole && ends_with_hole
                    }
                    Associativity::Prefix => !starts_with_hole && ends_with_hole,
                    Associativity::Postfix => starts_with_hole && !ends_with_hole,
                };
                if !fits {
                    return Err(error(
                        "malformed-fixity",
                        format!(
                            "`{spelling}` does not have the shape of a {associativity:?} operator"
                        )
                        .to_lowercase(),
                        name.span.as_ref(),
                    ));
                }
                Ok(Fixity {
                    spelling,
                    associativity,
                    level,
                    elements,
                    origin: name.span.clone(),
                })
            })
            .collect::<Outcome<_>>()?;
        Ok(fixities
            .into_iter()
            .fold(FragmentOutcome::of(state), |outcome, fixity| {
                let next = self.with_notation(outcome.state, NotationBinding::Fixity(fixity));
                FragmentOutcome {
                    notation: outcome.notation.into_iter().chain(next.notation).collect(),
                    ..next
                }
            }))
    }

    /// `(%token kind spelling ...)`.
    fn token(
        &self,
        items: &[Syntax],
        span: Option<&Span>,
        state: State,
    ) -> Outcome<FragmentOutcome> {
        let rules = self.token_rules(items, span)?;
        Ok(rules
            .into_iter()
            .fold(FragmentOutcome::of(state), |outcome, rule| {
                let next = self.with_notation(outcome.state, NotationBinding::Token(rule));
                FragmentOutcome {
                    notation: outcome.notation.into_iter().chain(next.notation).collect(),
                    ..next
                }
            }))
    }

    fn token_rules(&self, items: &[Syntax], span: Option<&Span>) -> Outcome<Vec<TokenRule>> {
        let [_, kind, spellings @ ..] = items else {
            return Err(error(
                "malformed-token",
                "`%token` takes a kind and spellings",
                span,
            ));
        };
        let spellings: Vec<Symbol> = spellings
            .iter()
            .map(|spelling| {
                let text = text_of(spelling)
                    .ok_or_else(|| error("malformed-token", "a token spelling is a string literal", spelling.span.as_ref()))?;
                let valid = !text.is_empty()
                    && !text.chars().any(|character| character.is_whitespace() || matches!(character, '(' | ')' | '"'))
                    && !text.starts_with(|character: char| character.is_ascii_digit());
                if valid {
                    Ok(Symbol::from(text))
                } else {
                    Err(error(
                        "malformed-token",
                        "a token spelling must be non-empty, start with no digit, and hold no whitespace, parentheses or quotation marks",
                        spelling.span.as_ref(),
                    ))
                }
            })
            .collect::<Outcome<_>>()?;
        match (kind.as_name().map(|name| &**name), spellings.as_slice()) {
            (Some("comment"), [marker]) => Ok(vec![TokenRule::Comment(marker.clone())]),
            (Some("comment"), [open, close]) => {
                Ok(vec![TokenRule::BlockComment(open.clone(), close.clone())])
            }
            (Some("delimiter"), delimiters) if !delimiters.is_empty() => Ok(delimiters
                .iter()
                .cloned()
                .map(TokenRule::Delimiter)
                .collect()),
            (Some("bracket"), [open, close]) if open != close => {
                Ok(vec![TokenRule::Bracket(open.clone(), close.clone())])
            }
            (Some("alias"), [from, to]) => Ok(vec![TokenRule::Alias(from.clone(), to.clone())]),
            _ => Err(error(
                "malformed-token",
                "a token rule is `comment` with one or two markers, `delimiter` with spellings, `bracket` with two different spellings, or `alias` with two",
                span,
            )),
        }
    }

    /// `(%alias new existing)` copies a binding; `(%alias (Name parameter ...) type)` declares a
    /// type alias.
    fn alias(
        &self,
        items: &[Syntax],
        span: Option<&Span>,
        state: State,
        step: Scope,
        naming: &Naming,
    ) -> Outcome<FragmentOutcome> {
        let [_, new, existing] = items else {
            return Err(error(
                "malformed-alias",
                "`%alias` takes a new name and an existing one",
                span,
            ));
        };
        match (&new.kind, existing.as_name()) {
            (SyntaxKind::Name(_), Some(_)) => {
                let new_name = require_name(new, "a new name")?;
                let new_name = Identifier {
                    scopes: new_name.scopes.with(step),
                    ..new_name
                };
                let existing_name = require_name(existing, "an existing name")?;
                let value = match state.bindings.resolve(&existing_name) {
                    Resolution::Found(binding) => Some(binding.target.clone()),
                    _ => None,
                };
                let kind = match state.bindings.resolve_type(&existing_name) {
                    Resolution::Found(binding) => Some(binding.target.clone()),
                    _ => None,
                };
                if value.is_none() && kind.is_none() {
                    return Err(error(
                        "unbound-name",
                        format!(
                            "`{}` is not bound, so it cannot be aliased",
                            existing_name.name
                        ),
                        existing.span.as_ref(),
                    ));
                }
                let defined: Vec<Defined> = value
                    .iter()
                    .map(|_| Defined::Value(new_name.name.clone()))
                    .chain(kind.iter().map(|_| Defined::Type(new_name.name.clone())))
                    .collect();
                let state = match value {
                    Some(target) => self.bind_value(state, &new_name, target),
                    None => state,
                };
                let state = match kind {
                    Some(target) => self.bind_type(state, &new_name, target),
                    None => state,
                };
                // The fixity of the spelling comes along when both names have the same shape
                let copied = state
                    .notation
                    .fixities
                    .get(&existing_name.name)
                    .and_then(|fixity| {
                        let elements = mixfix_elements(&new_name.name)?;
                        let same_shape = elements.len() == fixity.elements.len()
                            && elements
                                .iter()
                                .zip(fixity.elements.iter())
                                .all(|(new, old)| {
                                    matches!(
                                        (new, old),
                                        (MixfixElement::Hole, MixfixElement::Hole)
                                            | (MixfixElement::Part(_), MixfixElement::Part(_))
                                    )
                                });
                        same_shape.then(|| Fixity {
                            spelling: new_name.name.clone(),
                            elements,
                            origin: span.cloned(),
                            ..fixity.clone()
                        })
                    });
                let outcome = match copied {
                    Some(fixity) => self.with_notation(state, NotationBinding::Fixity(fixity)),
                    None => FragmentOutcome::of(state),
                };
                Ok(FragmentOutcome { defined, ..outcome })
            }
            _ => {
                // A type alias, possibly with parameters
                let parts = group_items(new);
                let (name, parameters) = parts
                    .split_first()
                    .ok_or_else(|| error("malformed-alias", "a type alias needs a name", span))?;
                let name = require_name(name, "the name of the type alias")?;
                let path = naming.path("type", &name.name);
                let alias_scope = path.scope("alias");
                let name = Identifier {
                    scopes: name.scopes.with(step),
                    ..name
                };
                let parameters: Vec<Identifier> = parameters
                    .iter()
                    .map(|parameter| {
                        require_name(&parameter.with_scope(alias_scope), "a type parameter")
                    })
                    .collect::<Outcome<_>>()?;
                let aliased = self.type_syntax(&existing.with_scope(alias_scope))?;
                let state =
                    parameters
                        .iter()
                        .enumerate()
                        .fold(state, |state, (index, parameter)| {
                            self.bind_type(
                                state,
                                parameter,
                                TypeTarget::Parameter(VariableId(
                                    path.child(("parameter", index)).hash(),
                                )),
                            )
                        });
                let definition = AliasDefinition {
                    parameters: parameters.into(),
                    aliased,
                };
                let state = self.bind_type(state, &name, TypeTarget::Alias(Arc::new(definition)));
                Ok(FragmentOutcome {
                    defined: vec![Defined::Type(name.name.clone())],
                    ..FragmentOutcome::of(state)
                })
            }
        }
    }

    /// `(%hide target ...)`.
    fn hide(
        &self,
        items: &[Syntax],
        span: Option<&Span>,
        state: State,
        step: Scope,
    ) -> Outcome<FragmentOutcome> {
        items[1..]
            .iter()
            .try_fold(FragmentOutcome::of(state), |outcome, target| {
                let state = outcome.state;
                let all = match self.resolve_form(target, &state) {
                    Some(KernelForm::Syntax) => Some(NotationBinding::HideAllRules),
                    Some(KernelForm::Token) => Some(NotationBinding::HideAllTokens),
                    _ => None,
                };
                if let Some(binding) = all {
                    let next = self.with_notation(state, binding);
                    return Ok(FragmentOutcome {
                        notation: outcome.notation.into_iter().chain(next.notation).collect(),
                        defined: outcome.defined,
                        ..next
                    });
                }
                let next = match (&target.kind, self.head_form(target, &state)) {
                    (SyntaxKind::Name(_), _) => {
                        let name = require_name(target, "a name")?;
                        let name = Identifier {
                            scopes: name.scopes.with(step),
                            ..name
                        };
                        let state = self.bind_value(state, &name, Target::Hidden);
                        FragmentOutcome::of(self.bind_type(state, &name, TypeTarget::Hidden))
                    }
                    (SyntaxKind::Text(literal), _) => {
                        let hidden: Vec<NotationBinding> = state
                            .notation
                            .rules
                            .iter()
                            .filter(|rule| {
                                rule.literals()
                                    .iter()
                                    .any(|existing| **existing == **literal)
                            })
                            .map(|rule| NotationBinding::HideRules {
                                category: rule.category.clone(),
                                literals: rule.literals(),
                            })
                            .collect();
                        let notation = Arc::new(state.notation.apply_all(&hidden));
                        FragmentOutcome {
                            notation: hidden,
                            ..FragmentOutcome::of(State { notation, ..state })
                        }
                    }
                    (_, Some(KernelForm::Fixity)) => {
                        let names = group_items(target);
                        let hidden: Vec<NotationBinding> = names[1..]
                            .iter()
                            .map(|name| {
                                require_name(name, "a mixfix name")
                                    .map(|name| NotationBinding::HideFixity(name.name))
                            })
                            .collect::<Outcome<_>>()?;
                        let notation = Arc::new(state.notation.apply_all(&hidden));
                        FragmentOutcome {
                            notation: hidden,
                            ..FragmentOutcome::of(State { notation, ..state })
                        }
                    }
                    (_, Some(KernelForm::Token)) => {
                        let hidden: Vec<NotationBinding> = self
                            .token_rules(&group_items(target), target.span.as_ref())?
                            .into_iter()
                            .map(NotationBinding::HideToken)
                            .collect();
                        let notation = Arc::new(state.notation.apply_all(&hidden));
                        FragmentOutcome {
                            notation: hidden,
                            ..FragmentOutcome::of(State { notation, ..state })
                        }
                    }
                    (_, Some(KernelForm::Syntax)) => {
                        let parts = group_items(target);
                        let [_, category, literals @ ..] = parts.as_slice() else {
                            return Err(error(
                                "malformed-hide",
                                "hiding syntax names a category and literals",
                                target.span.as_ref(),
                            ));
                        };
                        let category = require_name(category, "a category")?.name;
                        let literals = literals
                            .iter()
                            .map(|literal| {
                                text_of(literal).map(Symbol::from).ok_or_else(|| {
                                    error(
                                        "malformed-hide",
                                        "a literal is a string",
                                        literal.span.as_ref(),
                                    )
                                })
                            })
                            .collect::<Outcome<Vec<_>>>()?;
                        let binding = NotationBinding::HideRules { category, literals };
                        self.with_notation(state, binding)
                    }
                    _ => return Err(error("malformed-hide", "`%hide` cannot hide this", span)),
                };
                Ok(FragmentOutcome {
                    notation: outcome.notation.into_iter().chain(next.notation).collect(),
                    defined: outcome.defined.into_iter().chain(next.defined).collect(),
                    ..next
                })
            })
    }

    // Expressions

    pub(crate) fn expression(
        &self,
        syntax: &Syntax,
        state: State,
        path: Path,
    ) -> Outcome<(Expression, State)> {
        let span = syntax.span.clone();
        match &syntax.kind {
            SyntaxKind::Name(_) => {
                let name = require_name(syntax, "a name")?;
                if let Some(form) = self.resolve_form(syntax, &state) {
                    return Err(error(
                        "form-as-value",
                        format!(
                            "`{}` is the kernel form `{}` and has no value",
                            name.name,
                            form.name()
                        ),
                        span.as_ref(),
                    ));
                }
                Ok((Expression::Name(name), state))
            }
            SyntaxKind::Integer(value) => Ok((
                Expression::Literal(Literal::Integer(value.clone()), span),
                state,
            )),
            SyntaxKind::Float(value) => {
                Ok((Expression::Literal(Literal::Float(*value), span), state))
            }
            SyntaxKind::Text(value) => Ok((
                Expression::Literal(Literal::Text(value.clone()), span),
                state,
            )),
            SyntaxKind::Block(block) if block.group => {
                let read = self.read_group(block, &syntax.scopes, &state.notation)?;
                let stretch = Span::new(block.source.clone(), block.start, block.end);
                let uses = program_rule_uses(&read, &state);
                let state = state
                    .with_reading(Some(stretch.clone()))
                    .with_rule_uses(Some(&stretch), uses);
                self.expression(&read, state, path)
            }
            SyntaxKind::Block(block) => {
                if block.bindings_only {
                    return Err(error(
                        "bindings-as-value",
                        "a block of bindings has no value",
                        span.as_ref(),
                    ));
                }
                let reading = State {
                    notation: block.notation.clone(),
                    ..state.clone()
                }
                .nested();
                let (steps, after) = self.steps(
                    vec![Source::of_block(block, syntax.scopes.clone())],
                    reading,
                    path,
                    BlockKind::Nested,
                )?;
                // A block that ends in a binding is a nested module, the record of its bindings
                let body = steps.body.unwrap_or_else(|| {
                    let scopes = syntax.scopes.union(&steps.added);
                    let values = visible_values(&steps.defined, &after.bindings, &scopes);
                    bindings_record(&values, &scopes)
                });
                // A block that binds nothing, such as a right side on a line of its own, is
                // the expression it ends with
                let expression = if steps.fragments.is_empty() {
                    body
                } else {
                    Expression::Let {
                        fragments: steps.fragments.into(),
                        body: Arc::new(body),
                        span,
                    }
                };
                Ok((
                    expression,
                    State {
                        notation: state.notation,
                        nesting: state.nesting,
                        ..after
                    },
                ))
            }
            SyntaxKind::Group(items) => match items.as_ref() {
                [] => Err(error(
                    "empty-group",
                    "an empty group has no value",
                    span.as_ref(),
                )),
                // A group led by a macro is a call, even with no arguments, as `(+)` is.  The
                // expansion of a call of the program's own macro is located at the call.
                _ if self.head_macro(syntax, &state).is_some() => {
                    let program_call = self.is_program_macro(syntax, &state);
                    let (expanded, received) =
                        self.expand_macros(syntax.clone(), &state, path, &[])?;
                    let state = match &received {
                        Some(received) => {
                            state.with_expansion(syntax, received, &expanded, !program_call)
                        }
                        None => state,
                    };
                    let (expression, state) =
                        self.expression(&expanded, state, path.child("expanded"))?;
                    Ok(match (program_call, &span) {
                        (true, Some(call)) => (located(expression, call), state),
                        _ => (expression, state),
                    })
                }
                [single] if self.head_form(syntax, &state).is_none() => {
                    self.expression(single, state, path)
                }
                [head, arguments @ ..] => match self.resolve_form(head, &state) {
                    Some(form) => self.form(form, items, syntax, state, path),
                    None => {
                        let (function, state) = self.expression(head, state, path.child(0))?;
                        let (arguments, state) = self.expressions(arguments, state, path, 1)?;
                        Ok((
                            Expression::Apply {
                                function: Arc::new(function),
                                arguments: arguments.into(),
                                span,
                            },
                            state,
                        ))
                    }
                },
            },
        }
    }

    fn expressions(
        &self,
        items: &[Syntax],
        state: State,
        path: Path,
        offset: usize,
    ) -> Outcome<(Vec<Expression>, State)> {
        items.iter().enumerate().try_fold(
            (Vec::new(), state),
            |(expressions, state), (index, item)| {
                let (expression, state) =
                    self.expression(item, state, path.child(index + offset))?;
                Ok((pushed(expressions, expression), state))
            },
        )
    }

    fn form(
        &self,
        form: KernelForm,
        items: &[Syntax],
        syntax: &Syntax,
        state: State,
        path: Path,
    ) -> Outcome<(Expression, State)> {
        let span = syntax.span.clone();
        match (form, items) {
            (KernelForm::Lambda, [_, clauses @ ..]) if !clauses.is_empty() => {
                let (clauses, state) = clauses.iter().enumerate().try_fold(
                    (Vec::new(), state),
                    |(clauses, state), (index, clause)| {
                        let (clause, state) = self.clause(clause, state, path.child(index))?;
                        Ok::<_, Box<Diagnostic>>((pushed(clauses, clause), state))
                    },
                )?;
                Ok((
                    Expression::Lambda {
                        clauses: clauses.into(),
                        span,
                    },
                    state,
                ))
            }
            (KernelForm::Let, [_, fragments, body]) => {
                // A list of fragments holds forms, so a group led by a name is one fragment,
                // as in `(%let (%open Float) body)`, which a template cannot write with two
                // pairs of parentheses where parentheses only group
                let fragments = match fragments.as_group() {
                    Some([head, ..]) if head.as_name().is_some() => vec![fragments.clone()],
                    _ => group_items(fragments),
                };
                let sources = vec![Source::Syntax {
                    items: fragments.into_iter().chain([body.clone()]).collect(),
                    index: 0,
                }];
                let kind = BlockKind::Let {
                    body: body.span.clone(),
                };
                let (steps, after) = self.steps(sources, state.clone().nested(), path, kind)?;
                let body = steps
                    .body
                    .ok_or_else(|| error("malformed-let", "`%let` needs a body", span.as_ref()))?;
                Ok((
                    Expression::Let {
                        fragments: steps.fragments.into(),
                        body: Arc::new(body),
                        span,
                    },
                    State {
                        notation: state.notation,
                        nesting: state.nesting,
                        ..after
                    },
                ))
            }
            (KernelForm::Record, [_, fields @ ..]) => {
                let (fields, state) = self.fields(fields, state, path)?;
                Ok((
                    Expression::Record {
                        fields: fields.into(),
                        span,
                    },
                    state,
                ))
            }
            (KernelForm::Field, [_, record, label]) => {
                let (record, state) = self.expression(record, state, path.child(0))?;
                let label = require_name(label, "a field name")?;
                Ok((
                    Expression::Field {
                        record: Arc::new(record),
                        label,
                        span,
                    },
                    state,
                ))
            }
            (KernelForm::Update, [_, record, fields @ ..]) if !fields.is_empty() => {
                let (record, state) = self.expression(record, state, path.child(0))?;
                let (fields, state) = self.fields(fields, state, path)?;
                Ok((
                    Expression::Update {
                        record: Arc::new(record),
                        fields: fields.into(),
                        span,
                    },
                    state,
                ))
            }
            (KernelForm::Annotate, [_, expression, annotation]) => {
                let (expression, state) = self.expression(expression, state, path.child(0))?;
                let annotation = self.type_syntax(annotation)?;
                Ok((
                    Expression::Annotate {
                        expression: Arc::new(expression),
                        annotation,
                        span,
                    },
                    state,
                ))
            }
            (KernelForm::Quote, [head, item]) => {
                // Qualified heads such as `Form.quote` have no scopes of their own
                let kernel = match head.as_name() {
                    Some(_) => head.scopes.clone(),
                    None => kernel_scopes(&state),
                };
                let (template, unquoted) = self.unquotes(item, &kernel, &state, 0, Vec::new())?;
                let (splices, state) = unquoted.iter().enumerate().try_fold(
                    (Vec::new(), state),
                    |(splices, state), (index, expression)| {
                        let (expression, state) =
                            self.expression(expression, state, path.child(("splice", index)))?;
                        Ok::<_, Box<Diagnostic>>((pushed(splices, expression), state))
                    },
                )?;
                Ok((
                    Expression::Quote {
                        template,
                        splices: splices.into(),
                        span,
                    },
                    state,
                ))
            }
            (KernelForm::Import, [_, _]) => {
                let (exports, state) = self.static_module(syntax, state)?;
                Ok((
                    Expression::Import {
                        module: exports.id.clone(),
                        path: import_path(syntax, &exports.id),
                        span,
                    },
                    state,
                ))
            }
            (KernelForm::List, [_, elements @ ..]) => {
                let (elements, state) = self.expressions(elements, state, path, 0)?;
                let nil = Expression::Constructor(
                    kernel_constructor(KernelConstructor::Nil),
                    span.clone(),
                );
                let list =
                    elements
                        .into_iter()
                        .rev()
                        .fold(nil, |rest, element| Expression::Apply {
                            function: Arc::new(Expression::Constructor(
                                kernel_constructor(KernelConstructor::Cons),
                                span.clone(),
                            )),
                            arguments: Arc::from([element, rest]),
                            span: span.clone(),
                        });
                Ok((list, state))
            }
            _ => Err(error(
                "misplaced-form",
                format!(
                    "`{}` cannot appear here, or has the wrong number of operands",
                    form.name()
                ),
                span.as_ref(),
            )),
        }
    }

    /// A quoted tree with its own unquotes replaced by `(%splice n)` placeholders, and the
    /// expressions they held.  An unquote inside a nested quote belongs to that quote.  An
    /// indented block is read first, since its unquotes are still text until then; `kernel`
    /// holds the scopes of the `%quote` form, where the kernel's forms are bound.
    fn unquotes(
        &self,
        syntax: &Syntax,
        kernel: &ScopeSet,
        state: &State,
        depth: usize,
        found: Vec<Syntax>,
    ) -> Outcome<(Syntax, Vec<Syntax>)> {
        if let SyntaxKind::Block(block) = &syntax.kind
            && block.group
        {
            let read = self.read_group(block, &syntax.scopes, &block.notation)?;
            return self.unquotes(&read, kernel, state, depth, found);
        }
        if let SyntaxKind::Block(block) = &syntax.kind
            && !block.bindings_only
        {
            let read = self.quoted_block(block, &syntax.scopes, kernel, state)?;
            return self.unquotes(&read, kernel, state, depth, found);
        }
        match (self.head_form(syntax, state), syntax.as_group()) {
            (Some(KernelForm::Unquote), Some([_, inner])) if depth == 0 => {
                let index = found.len();
                let placeholder = Syntax::group(
                    [
                        Syntax::name("%splice", syntax.span.clone(), ScopeSet::empty()),
                        Syntax::new(
                            SyntaxKind::Integer(Arc::new(meta_lisp_tree::Integer::from(index))),
                            syntax.span.clone(),
                            ScopeSet::empty(),
                        ),
                    ],
                    syntax.span.clone(),
                );
                Ok((placeholder, pushed(found, inner.clone())))
            }
            (form, Some(items)) => {
                let depth = match form {
                    Some(KernelForm::Quote) => depth + 1,
                    Some(KernelForm::Unquote) => depth.saturating_sub(1),
                    _ => depth,
                };
                let (items, found) =
                    items
                        .iter()
                        .try_fold((Vec::new(), found), |(items, found), item| {
                            let (item, found) = self.unquotes(item, kernel, state, depth, found)?;
                            Ok::<_, Box<Diagnostic>>((pushed(items, item), found))
                        })?;
                Ok((Syntax::group(items, syntax.span.clone()), found))
            }
            _ => Ok((syntax.clone(), found)),
        }
    }

    /// A parenthesized group that a `deferred` hole left unread, read as one expression with
    /// the given notation: the one in scope where the expander reaches the group, which for
    /// the body of a local open includes the notation of the module it opens.  The group must
    /// end where it ended when its line was read, since the text after it was read then.
    fn read_group(
        &self,
        block: &BlockReference,
        scopes: &ScopeSet,
        notation: &Arc<NotationScope>,
    ) -> Outcome<Syntax> {
        let item = read_group(&block.source, block.start, &notation.tokens)?;
        if item.span().end() != block.end {
            return Err(error(
                "local-open-group",
                "with the notation of the module it opens, this group ends somewhere else",
                Some(&item.span()),
            )
            .map_note("the line was read with the notation before the open, which closed the group at another parenthesis")
            .map_hint("move the text that the notations read differently, such as a comment, out of the group"));
        }
        let context = Context {
            scope: notation.clone(),
            scopes: scopes.clone(),
            source: block.source.clone(),
            macros: None,
        };
        parse_expression(Arc::from([item]), block.end, &context)
    }

    /// A quoted indented block as the form `(%let (line ...) last)` of its lines, which the
    /// expander reads as it would have read the block.  Every line is read with the notation at
    /// the start of the block, so a fixity or rule that a line of a quoted block declares does
    /// not change how the later lines read.
    fn quoted_block(
        &self,
        block: &BlockReference,
        scopes: &ScopeSet,
        kernel: &ScopeSet,
        state: &State,
    ) -> Outcome<Syntax> {
        let reading = State {
            notation: block.notation.clone(),
            ..state.clone()
        };
        let lines = self.block_lines(
            vec![Source::of_block(block, scopes.clone())],
            &reading,
            Vec::new(),
        )?;
        match lines.split_last() {
            Some((last, [])) => Ok(last.clone()),
            Some((last, earlier)) => Ok(Syntax::group(
                [
                    Syntax::name("%let", last.span.clone(), kernel.clone()),
                    Syntax::group(earlier.iter().cloned(), None),
                    last.clone(),
                ],
                None,
            )),
            None => Err(error("malformed-quote", "a quoted block is empty", None)),
        }
    }

    /// The lines of a block form `(%let (line ...) line ...)`, as a quoted block of several
    /// lines builds, where they can stand as lines of the enclosing block: in its middle, or at
    /// the end of a file when the last of them is a binding.
    fn block_of_bindings(&self, syntax: &Syntax, state: &State, last: bool) -> Option<Vec<Syntax>> {
        match (self.head_form(syntax, state), syntax.as_group()) {
            (Some(KernelForm::Let), Some([_, earlier, later @ ..])) if !later.is_empty() => {
                // One fragment of a let stands without a group around it
                let earlier = match self.fragment_form(earlier, state) {
                    Some(_) => vec![earlier.clone()],
                    None => group_items(earlier),
                };
                let lines: Vec<Syntax> = earlier.into_iter().chain(later.iter().cloned()).collect();
                let fits = !last
                    || lines.last().is_some_and(|line| {
                        self.fragment_form(line, state).is_some()
                            || self.head_macro(line, state).is_some()
                    });
                fits.then_some(lines)
            }
            _ => None,
        }
    }

    /// The lines still to read from a block, after those already read.
    fn block_lines(
        &self,
        sources: Vec<Source>,
        reading: &State,
        read: Vec<Syntax>,
    ) -> Outcome<Vec<Syntax>> {
        let line = next_line(&sources, &ScopeSet::empty(), reading, &|syntax| {
            self.fragment_form(syntax, reading).is_some()
        })?;
        match line {
            None => Ok(read),
            Some(line) => self.block_lines(line.rest, reading, pushed(read, line.syntax)),
        }
    }

    fn fields(
        &self,
        fields: &[Syntax],
        state: State,
        path: Path,
    ) -> Outcome<(Vec<(Identifier, Expression)>, State)> {
        let (fields, state) = fields.iter().enumerate().try_fold(
            (Vec::new(), state),
            |(fields, state), (index, field)| match group_items(field).as_slice() {
                [label, value] => {
                    let label = require_name(label, "a field name")?;
                    let (value, state) =
                        self.expression(value, state, path.child(("field", index)))?;
                    Ok::<_, Box<Diagnostic>>((pushed(fields, (label, value)), state))
                }
                _ => Err(error(
                    "malformed-field",
                    "a field is `(name value)`",
                    field.span.as_ref(),
                )),
            },
        )?;
        let duplicate = fields.iter().enumerate().find(|(index, (label, _))| {
            fields[..*index]
                .iter()
                .any(|(earlier, _)| earlier.name == label.name)
        });
        match duplicate {
            Some((_, (label, _))) => Err(error(
                "duplicate-field",
                format!("the field `{}` appears twice", label.name),
                label.span.as_ref(),
            )),
            None => Ok((fields, state)),
        }
    }

    /// `(%clause (pattern ...) [(%when expression pattern)] body)`.
    fn clause(&self, syntax: &Syntax, state: State, path: Path) -> Outcome<(Clause, State)> {
        // Clauses can be macro calls, as `Form.clause` is
        let (syntax, _) = &self.expand_macros(syntax.clone(), &state, path.child("clause"), &[])?;
        let items = group_items(syntax);
        if self.head_form(syntax, &state) != Some(KernelForm::Clause) {
            return Err(error(
                "malformed-lambda",
                "a `%lambda` holds `%clause` forms",
                syntax.span.as_ref(),
            ));
        }
        match items.as_slice() {
            [_, patterns, rest @ ..] if !rest.is_empty() => {
                // Parentheses around one expression only group it, so the reader gives
                // `((%or 1 2))` as `(%or 1 2)`.  A list of patterns led by a pattern form is
                // therefore that one pattern, since a form's name is never a variable.
                let patterns = match self.head_form(patterns, &state) {
                    Some(
                        KernelForm::As | KernelForm::Or | KernelForm::List | KernelForm::Annotate,
                    ) => vec![patterns.clone()],
                    _ => group_items(patterns),
                };
                self.clause_from_parts(&patterns, rest, syntax.span.as_ref(), &state, path)
            }
            _ => Err(error(
                "malformed-clause",
                "`%clause` takes a group of patterns, an optional guard and a body",
                syntax.span.as_ref(),
            )),
        }
    }

    /// A clause from its patterns and the operands after them: an optional guard and a body.
    fn clause_from_parts(
        &self,
        patterns: &[Syntax],
        operands: &[Syntax],
        span: Option<&Span>,
        state: &State,
        path: Path,
    ) -> Outcome<(Clause, State)> {
        let clause_scope = path.scope("clause");
        let patterns: Vec<Pattern> = patterns
            .iter()
            .map(|pattern| self.pattern(&pattern.with_scope(clause_scope), state))
            .collect::<Outcome<_>>()?;
        if patterns.is_empty() {
            return Err(error(
                "malformed-clause",
                "a clause needs at least one pattern",
                span,
            ));
        }
        let (guard, body) = match operands {
            [body] => (None, body),
            [guard, body] if self.head_form(guard, state) == Some(KernelForm::When) => {
                (Some(guard), body)
            }
            _ => {
                return Err(error(
                    "malformed-clause",
                    "a clause takes an optional `%when` guard and a body",
                    span,
                ));
            }
        };
        let (guard, state) = match guard {
            Some(guard) => match group_items(guard).as_slice() {
                [_, expression, pattern] => {
                    let (expression, state) = self.expression(
                        &expression.with_scope(clause_scope),
                        state.clone(),
                        path.child("guard"),
                    )?;
                    let pattern = self.pattern(&pattern.with_scope(clause_scope), &state)?;
                    (
                        Some(Guard {
                            expression,
                            pattern,
                        }),
                        state,
                    )
                }
                _ => {
                    return Err(error(
                        "malformed-guard",
                        "`%when` takes an expression and a pattern",
                        guard.span.as_ref(),
                    ));
                }
            },
            None => (None, state.clone()),
        };
        let (body, state) =
            self.expression(&body.with_scope(clause_scope), state, path.child("body"))?;
        Ok((
            Clause {
                patterns: patterns.into(),
                guard,
                body,
                span: span.cloned(),
            },
            state,
        ))
    }

    fn pattern(&self, syntax: &Syntax, state: &State) -> Outcome<Pattern> {
        let span = syntax.span.clone();
        match &syntax.kind {
            SyntaxKind::Name(name) if &**name == "_" => Ok(Pattern::Wildcard(span)),
            SyntaxKind::Name(_) => Ok(Pattern::Name(require_name(syntax, "a name")?)),
            SyntaxKind::Integer(value) => {
                Ok(Pattern::Literal(Literal::Integer(value.clone()), span))
            }
            SyntaxKind::Float(value) => Ok(Pattern::Literal(Literal::Float(*value), span)),
            SyntaxKind::Text(value) => Ok(Pattern::Literal(Literal::Text(value.clone()), span)),
            SyntaxKind::Block(_) => Err(error(
                "block-as-pattern",
                "an indented block cannot be a pattern",
                span.as_ref(),
            )),
            SyntaxKind::Group(items) => match (self.head_form(syntax, state), items.as_ref()) {
                (Some(KernelForm::As), [_, name, pattern]) => Ok(Pattern::As(
                    require_name(name, "the name an as-pattern binds")?,
                    Arc::new(self.pattern(pattern, state)?),
                )),
                (Some(KernelForm::Or), [_, alternatives @ ..]) if !alternatives.is_empty() => {
                    Ok(Pattern::Or(
                        alternatives
                            .iter()
                            .map(|alternative| self.pattern(alternative, state))
                            .collect::<Outcome<_>>()?,
                        span,
                    ))
                }
                (Some(KernelForm::Annotate), [_, pattern, annotation]) => Ok(Pattern::Annotated(
                    Arc::new(self.pattern(pattern, state)?),
                    self.type_syntax(annotation)?,
                )),
                (Some(KernelForm::List), [_, elements @ ..]) => {
                    let elements = elements
                        .iter()
                        .map(|element| self.pattern(element, state))
                        .collect::<Outcome<Vec<_>>>()?;
                    let nil = Pattern::Constructor(
                        kernel_constructor(KernelConstructor::Nil),
                        Arc::from([]),
                        span.clone(),
                    );
                    Ok(elements.into_iter().rev().fold(nil, |rest, element| {
                        Pattern::Constructor(
                            kernel_constructor(KernelConstructor::Cons),
                            Arc::from([element, rest]),
                            span.clone(),
                        )
                    }))
                }
                (Some(form), _) => Err(error(
                    "misplaced-form",
                    format!("`{}` cannot appear in a pattern", form.name()),
                    span.as_ref(),
                )),
                (None, []) => Err(error(
                    "empty-group",
                    "an empty group is not a pattern",
                    span.as_ref(),
                )),
                (None, items) => Ok(Pattern::Group(
                    items
                        .iter()
                        .map(|item| self.pattern(item, state))
                        .collect::<Outcome<_>>()?,
                    span,
                )),
            },
        }
    }

    fn type_syntax(&self, syntax: &Syntax) -> Outcome<TypeSyntax> {
        let span = syntax.span.clone();
        match &syntax.kind {
            SyntaxKind::Name(_) => Ok(TypeSyntax::Name(require_name(syntax, "a type name")?)),
            SyntaxKind::Group(items) => match items.as_ref() {
                [] => Err(error(
                    "empty-group",
                    "an empty group is not a type",
                    span.as_ref(),
                )),
                [single] => self.type_syntax(single),
                [head, arguments @ ..] if head.is_name("%record") => {
                    let (rest, fields) = match arguments.last() {
                        Some(last) if last.as_name().is_some() => (
                            Some(require_name(last, "a row variable")?),
                            &arguments[..arguments.len() - 1],
                        ),
                        _ => (None, arguments),
                    };
                    let fields = fields
                        .iter()
                        .map(|field| match group_items(field).as_slice() {
                            [label, field_type] => Ok((
                                require_name(label, "a field name")?,
                                self.type_syntax(field_type)?,
                            )),
                            _ => Err(error(
                                "malformed-record-type",
                                "a record type field is `(name type)`",
                                field.span.as_ref(),
                            )),
                        })
                        .collect::<Outcome<Vec<_>>>()?;
                    Ok(TypeSyntax::Record {
                        fields: fields.into(),
                        rest,
                        span,
                    })
                }
                // `%arrow` takes any number of types and nests to the right, so
                // `(%arrow a b c)` is `(%arrow a (%arrow b c))`
                [head, first, rest @ ..] if head.is_name("%arrow") && rest.len() > 1 => {
                    let nested = Syntax::group(
                        std::iter::once(head.clone()).chain(rest.iter().cloned()),
                        span.clone(),
                    );
                    Ok(TypeSyntax::Apply(
                        Arc::new(self.type_syntax(head)?),
                        Arc::from([self.type_syntax(first)?, self.type_syntax(&nested)?]),
                        span,
                    ))
                }
                [head, arguments @ ..] => Ok(TypeSyntax::Apply(
                    Arc::new(self.type_syntax(head)?),
                    arguments
                        .iter()
                        .map(|argument| self.type_syntax(argument))
                        .collect::<Outcome<_>>()?,
                    span,
                )),
            },
            _ => Err(error("malformed-type", "this is not a type", span.as_ref())),
        }
    }
}

/// The uses of the program's own syntax rules that built part of a line, each with its span
/// and its rule, in the order of the line, as the introduction scope of a use on the names that
/// the use's template wrote shows.  A template gives what it builds the span of the whole use,
/// so the introduction scope that a name with that span carries names the use.  A rule whose
/// template builds shared forms, such as `Form.lambda`, leaves no name in the kernel terms,
/// which is why the uses are found before expansion.
fn program_rule_uses(syntax: &Syntax, state: &State) -> Vec<(Span, Arc<SyntaxRule>)> {
    fn found(syntax: &Syntax, rules: &[&Arc<SyntaxRule>]) -> Vec<(Span, Arc<SyntaxRule>)> {
        match &syntax.kind {
            SyntaxKind::Name(_) => syntax
                .span
                .iter()
                .flat_map(|span| {
                    rules
                        .iter()
                        .filter(|rule| syntax.scopes.contains(rule.introduction(span)))
                        .map(|rule| (span.clone(), Arc::clone(rule)))
                })
                .collect(),
            SyntaxKind::Group(items) => items.iter().flat_map(|item| found(item, rules)).collect(),
            _ => Vec::new(),
        }
    }
    let rules = state
        .notation
        .rules
        .iter()
        .filter(|rule| !rule.is_bundled())
        .collect::<Vec<_>>();
    found(syntax, &rules)
        .into_iter()
        .fold(Vec::new(), |uses, (span, rule)| {
            if uses.iter().any(|(seen, other): &(Span, Arc<SyntaxRule>)| {
                *seen == span && Arc::ptr_eq(other, &rule)
            }) {
                uses
            } else {
                uses.into_iter().chain([(span, rule)]).collect()
            }
        })
}

/// An expression located at another place: the term itself, not the terms inside it.
fn located(expression: Expression, place: &Span) -> Expression {
    let span = Some(place.clone());
    match expression {
        Expression::Name(name) => Expression::Name(Identifier { span, ..name }),
        Expression::Literal(literal, _) => Expression::Literal(literal, span),
        Expression::Apply {
            function,
            arguments,
            ..
        } => Expression::Apply {
            function,
            arguments,
            span,
        },
        Expression::Lambda { clauses, .. } => Expression::Lambda { clauses, span },
        Expression::Let {
            fragments, body, ..
        } => Expression::Let {
            fragments,
            body,
            span,
        },
        Expression::Record { fields, .. } => Expression::Record { fields, span },
        Expression::Field { record, label, .. } => Expression::Field {
            record,
            label,
            span,
        },
        Expression::Update { record, fields, .. } => Expression::Update {
            record,
            fields,
            span,
        },
        Expression::Annotate {
            expression,
            annotation,
            ..
        } => Expression::Annotate {
            expression,
            annotation,
            span,
        },
        Expression::Quote {
            template, splices, ..
        } => Expression::Quote {
            template,
            splices,
            span,
        },
        Expression::Import { module, path, .. } => Expression::Import { module, path, span },
        Expression::Constructor(info, _) => Expression::Constructor(info, span),
    }
}

/// The scopes where the kernel's forms are bound, as the block form of a macro's block
/// argument needs for its `%let`.
fn kernel_scopes(state: &State) -> ScopeSet {
    state
        .bindings
        .value_bindings(&Symbol::from(KernelForm::Let.name()))
        .filter(|binding| binding.target == Target::Form(KernelForm::Let))
        .map(|binding| binding.scopes.clone())
        .min_by_key(ScopeSet::len)
        .unwrap_or_default()
}

/// The scopes on the first name of a tree, which `open` gives the names it brings in.
fn first_name_scopes(syntax: &Syntax) -> ScopeSet {
    match &syntax.kind {
        SyntaxKind::Group(items) => items.first().map(first_name_scopes).unwrap_or_default(),
        _ => syntax.scopes.clone(),
    }
}

fn defined_name(fragment: &Fragment) -> Option<Symbol> {
    match fragment {
        Fragment::Define { name, .. } => Some(name.name.clone()),
        _ => None,
    }
}

/// When a definition continues the clauses of the definition right before it, the merged
/// definition.
fn merge_clauses(fragments: &[Fragment], fragment: &Fragment) -> Option<Fragment> {
    match (fragments.last(), fragment) {
        (
            Some(Fragment::Define {
                name: previous_name,
                value:
                    Expression::Lambda {
                        clauses: previous,
                        span,
                        ..
                    },
                span: definition_span,
            }),
            Fragment::Define {
                name,
                value: Expression::Lambda { clauses, .. },
                ..
            },
        ) if previous_name.name == name.name && previous_name.scopes == name.scopes => {
            Some(Fragment::Define {
                name: previous_name.clone(),
                value: Expression::Lambda {
                    clauses: previous.iter().chain(clauses.iter()).cloned().collect(),
                    span: span.clone(),
                },
                span: definition_span.clone(),
            })
        }
        _ => None,
    }
}

trait WithNote {
    fn map_note(self, note: &str) -> Self;
    fn map_hint(self, hint: &str) -> Self;
}

impl WithNote for Box<Diagnostic> {
    fn map_note(self, note: &str) -> Self {
        Box::new((*self).with_note(note))
    }

    fn map_hint(self, hint: &str) -> Self {
        Box::new((*self).with_hint(hint))
    }
}
