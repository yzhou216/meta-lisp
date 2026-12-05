// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Surface conversion: a module's kernel terms printed in the standard surface or the Lisp
//! surface.  Both surfaces expand to the same kernel terms, so printing those terms in another
//! surface keeps the program's meaning.  The output is meant for a project whose prelude
//! matches the target surface.
//!
//! Names are printed by what they refer to.  A name that a surface's own alias or first-part
//! rule settles, such as the Lisp layer's `pair` or `+`, is printed by the operator it stands
//! for, so that the other surface can read it without that alias.
//!
//! Kernel terms do not hold comments, so the printers read them from the source around the
//! terms (see `comments`).  A construct that the target surface cannot write is reported
//! instead of guessed, except when formatting, where it stays as written.

mod comments;
mod lisp;
mod opaque;
mod standard;

use std::{collections::HashMap, sync::Arc};

use comments::{
    Comment, Origin, after_leading, blank_line_before, module_comments, place, rendered,
};
use meta_lisp_diagnostics::{Diagnostic, Outcome, SourceFile, Span};
use meta_lisp_expander::{ExpandedModule, Expansion, is_macro_function, macro_function_name};
use meta_lisp_kernel::{
    BindingTable, Clause, ConstructorId, Expression, Fragment, Guard, Identifier,
    KernelConstructor, Literal, ModuleId, Pattern, Resolution, Target, TypeSyntax, TypeTarget,
};
use meta_lisp_tree::{
    MixfixElement, ScopeSet, Symbol, Syntax, SyntaxKind, SyntaxRule, mixfix_elements,
};
use opaque::{Opaque, replaced};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Surface {
    Standard,
    Lisp,
}

/// Columns a printed line may take before the printers break it
pub(crate) const WIDTH: usize = 96;

/// Bundled module that holds the Lisp surface's notation
pub(crate) const LISP_NOTATION: &str = "lisp/notation";

/// Bundled module that holds the standard surface's notation
const STANDARD_NOTATION: &str = "standard/notation";

/// What the printers are asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// Another surface, so everything is printed from kernel terms
    Convert,
    /// The module's own surface, so a raw kernel form, and a top-level item the printer cannot
    /// write, stays as written
    Format,
}

pub(crate) fn unconvertible(what: &str, span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::error(
            "unconvertible",
            format!("the target surface has no way to write {what} yet"),
        )
        .at_optional(span.cloned()),
    )
}

/// The top-level fragments of a module, and its final expression unless the module ends in a
/// binding.
pub(crate) fn parts(module: &ExpandedModule) -> (Vec<Fragment>, Option<Expression>) {
    match &module.body {
        Expression::Let {
            fragments, body, ..
        } => (
            fragments.to_vec(),
            (!module.ends_in_binding).then(|| (**body).clone()),
        ),
        other => (Vec::new(), Some(other.clone())),
    }
}

/// Whether an expression is the record that a block ending in a binding has as its value,
/// which the expander builds without a span, so that no line of the block wrote it.
pub(crate) fn is_bindings_record(expression: &Expression) -> bool {
    matches!(expression, Expression::Record { span: None, .. })
}

/// The holes and parts of a mixfix operator name, when the name is one.
pub(crate) fn operator(name: &str) -> Option<Vec<MixfixElement>> {
    mixfix_elements(name).map(|elements| elements.to_vec())
}

pub(crate) fn hole_count(elements: &[MixfixElement]) -> usize {
    elements
        .iter()
        .filter(|element| matches!(element, MixfixElement::Hole))
        .count()
}

/// A block that binds nothing, as a definition's right side on lines of its own reads, is the
/// expression it ends with.
pub(crate) fn without_empty_blocks(expression: &Expression) -> &Expression {
    match expression {
        Expression::Let {
            fragments, body, ..
        } if fragments.is_empty() => without_empty_blocks(body),
        other => other,
    }
}

/// The surface whose notation a step opens, when it opens one of the bundled surfaces'
/// notation, as a standard-surface file does with `open Lisp.Notation` to continue in the Lisp
/// surface, whichever expression names the module.
pub(crate) fn opened_surface(opened: Option<&ModuleId>) -> Option<Surface> {
    match opened.map(|module| &**module) {
        Some(LISP_NOTATION) => Some(Surface::Lisp),
        Some(STANDARD_NOTATION) => Some(Surface::Standard),
        _ => None,
    }
}

/// What a printer of `surface` does with a step that opens the notation of a surface: a
/// conversion leaves it out, since the whole output is in one surface, and formatting keeps
/// an open of the other surface's notation inside a block as written, since the lines after
/// it are in that surface.  `None` means that the step is printed as any other open.
pub(crate) fn surface_step(
    surface: Surface,
    opened: Option<&ModuleId>,
    mode: Mode,
    span: Option<&Span>,
) -> Option<Outcome<()>> {
    match (opened_surface(opened), mode) {
        (Some(_), Mode::Convert) => Some(Ok(())),
        (Some(other), Mode::Format) if other != surface => Some(Err(unconvertible(
            "a block that switches to another surface",
            span,
        ))),
        _ => None,
    }
}

/// The patterns of a clause grouped by constructor arity, as the resolver groups them: a
/// constructor with `n` fields takes the next `n` patterns.  A clause's patterns are read one
/// after another, so `| Circle radius =>` holds two patterns until they are grouped.  There is
/// no grouping when a constructor lacks patterns.
pub(crate) fn grouped(bindings: &BindingTable, patterns: &[Pattern]) -> Option<Vec<Pattern>> {
    if patterns.is_empty() {
        return Some(Vec::new());
    }
    let (pattern, rest) = taken(bindings, patterns)?;
    grouped(bindings, rest).map(|rest| std::iter::once(pattern).chain(rest).collect())
}

/// One pattern from the front of a clause's patterns, and the patterns after it.
fn taken<'patterns>(
    bindings: &BindingTable,
    patterns: &'patterns [Pattern],
) -> Option<(Pattern, &'patterns [Pattern])> {
    let (first, rest) = patterns.split_first()?;
    let arity = match first {
        Pattern::Name(name) => match target(bindings, name) {
            Some(Target::Constructor(info)) => info.arity,
            _ => 0,
        },
        _ => 0,
    };
    let (arguments, rest) = (0..arity).try_fold((Vec::new(), rest), |(arguments, rest), _| {
        taken(bindings, rest).map(|(argument, rest)| {
            (
                arguments.into_iter().chain([argument]).collect::<Vec<_>>(),
                rest,
            )
        })
    })?;
    Some(if arguments.is_empty() {
        (first.clone(), rest)
    } else {
        (
            Pattern::Group(
                std::iter::once(first.clone()).chain(arguments).collect(),
                first.span().cloned(),
            ),
            rest,
        )
    })
}

/// Whether a function was written as a name bound to a lambda, as `not = | True => False`
/// is, rather than clause by clause: the lambda starts after its definition does.  A lambda
/// that a definition rule builds from clauses, as the Lisp layer's `define` does, starts where
/// the definition does.
pub(crate) fn written_as_value(
    source: &SourceFile,
    start: Option<usize>,
    lambda: &Expression,
) -> bool {
    match (start, comments::start_in(source, lambda.span())) {
        (Some(start), Some(lambda)) => lambda > start,
        _ => false,
    }
}

/// The module of a local open, `M.(body)`: a block whose only line opens `M`.
pub(crate) fn local_open(fragments: &[Fragment]) -> Option<&Syntax> {
    match fragments {
        [
            Fragment::Step {
                form,
                syntax,
                module: opened,
                ..
            },
        ] if &**form == "%open" => match syntax.as_group() {
            Some([_, module]) if opened_surface(opened.as_ref()).is_none() => Some(module),
            _ => None,
        },
        _ => None,
    }
}

/// Where a span is in the source, when it is in this source file.
fn range_in(source: &SourceFile, span: Option<&Span>) -> Option<std::ops::Range<usize>> {
    span.filter(|span| std::ptr::eq(span.source().as_ref(), source))
        .map(|span| span.start()..span.end())
}

/// Whether a block of the standard surface was written as a local open, `M.(body)`, rather
/// than as lines that open `M` and end in `body`.  The local open rule builds the `open` step
/// from its template, so the step has the span of the whole rule use and covers the body; an
/// `open` line ends before the line after it.
pub(crate) fn written_as_local_open(
    source: &SourceFile,
    fragments: &[Fragment],
    body: &Expression,
) -> bool {
    let step = match fragments {
        [fragment] if local_open(fragments).is_some() => range_in(source, fragment.span()),
        _ => None,
    };
    match (step, comments::start_in(source, body.span())) {
        (Some(step), Some(body)) => step.contains(&body),
        _ => false,
    }
}

/// Whether a block was written as a `where`, which puts its bindings after the expression it
/// ends with, rather than as lines that end in that expression.
pub(crate) fn written_as_where(
    source: &SourceFile,
    fragments: &[Fragment],
    body: &Expression,
) -> bool {
    let first = fragments
        .first()
        .and_then(|fragment| comments::start_in(source, fragment.span()));
    match (comments::start_in(source, body.span()), first) {
        (Some(body), Some(first)) => body < first,
        _ => false,
    }
}

/// Message of the clause that a Lisp `cond` adds after its own clauses
const COND_FALLTHROUGH: &str = "no clause of this cond applies";

/// Whether an expression is the `abort` that a Lisp `cond` falls through to when no
/// condition holds.
pub(crate) fn is_cond_fallthrough(expression: &Expression) -> bool {
    match expression {
        Expression::Apply {
            function,
            arguments,
            ..
        } => {
            matches!(&**function, Expression::Name(name) if &*name.name == "abort")
                && matches!(
                    &arguments[..],
                    [Expression::Literal(Literal::Text(text), _)] if &**text == COND_FALLTHROUGH
                )
        }
        _ => false,
    }
}

/// What a Lisp `cond` holds: a condition and a result for each of its clauses, and the
/// expression it falls through to when no condition holds.
pub(crate) struct Cond<'term> {
    pub(crate) clauses: Vec<(&'term Expression, &'term Expression)>,
    pub(crate) fallthrough: &'term Expression,
}

/// The `cond` that an application is the expansion of, if it is one: a lambda with a clause
/// for each condition, guarded by it, and a last clause that aborts, applied to the empty
/// record.  The `cond` rule builds the lambda and the last clause from its template, so both
/// have the span of the whole application, which a lambda written out as `match-lambda` does
/// not.
pub(crate) fn cond<'term>(
    source: &SourceFile,
    function: &'term Expression,
    arguments: &[Expression],
    span: Option<&Span>,
) -> Option<Cond<'term>> {
    let Expression::Lambda {
        clauses,
        span: lambda_span,
    } = function
    else {
        return None;
    };
    let whole = range_in(source, span)?;
    let built = |part: Option<&Span>| range_in(source, part) == Some(whole.clone());
    let applied_to_empty_record =
        matches!(arguments, [Expression::Record { fields, .. }] if fields.is_empty());
    let (last, guarded) = clauses.split_last()?;
    let aborts = matches!(
        (&last.patterns[..], &last.guard),
        ([Pattern::Wildcard(_)], None)
    ) && is_cond_fallthrough(&last.body);
    let clauses = guarded
        .iter()
        .map(|clause| match (&clause.patterns[..], &clause.guard) {
            ([Pattern::Wildcard(_)], Some(guard))
                if matches!(&guard.pattern, Pattern::Name(name) if &*name.name == "True") =>
            {
                Some((&guard.expression, &clause.body))
            }
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
        .filter(|clauses| {
            !clauses.is_empty()
                && applied_to_empty_record
                && aborts
                && built(lambda_span.as_ref())
                && built(last.span.as_ref())
        })?;
    Some(Cond {
        clauses,
        fallthrough: &last.body,
    })
}

/// Whether a type is the function type `a -> b`, however the surface spelled the arrow.
pub(crate) fn is_arrow(head: &TypeSyntax) -> bool {
    matches!(head, TypeSyntax::Name(name) if matches!(&*name.name, "_→_" | "→" | "%arrow"))
}

/// Names that only the Lisp layer binds, each in the scope that a module starts in, to what
/// the mixfix name or constructor it stands for means there: `-` and `negate` for the
/// prelude's `_-_` and `-_`, `pair` and `Cons` for `_,_` and `_∷_`, and `otherwise` for `True`.
pub(crate) const LISP_LAYER_ALIASES: &[&str] = &["-", "negate", "pair", "Cons", "otherwise"];

/// What a name means in the scope that its module starts in: the first of its bindings that
/// is visible where the identifier is.  A table holds each name's bindings in the order they
/// were made, and those of the starting scope come before the module's own, so a module's
/// definition of the name, or a local open of a module that has it, does not change this.
pub(crate) fn starting_target(bindings: &BindingTable, identifier: &Identifier) -> Option<Target> {
    bindings
        .value_bindings(&identifier.name)
        .find(|binding| binding.scopes.is_subset_of(&identifier.scopes))
        .map(|binding| binding.target.clone())
}

/// The elements of a list pattern that a chain of `%cons` ending in `%nil` matches.  Both
/// surfaces' list patterns, `[a, b]` and `(list a b)`, expand to such a chain.
pub(crate) fn list_patterns(pattern: &Pattern) -> Option<Vec<&Pattern>> {
    match pattern {
        Pattern::Constructor(info, _, _)
            if info.id == ConstructorId::Kernel(KernelConstructor::Nil) =>
        {
            Some(Vec::new())
        }
        Pattern::Constructor(info, arguments, _)
            if info.id == ConstructorId::Kernel(KernelConstructor::Cons) =>
        {
            match &arguments[..] {
                [head, tail] => {
                    list_patterns(tail).map(|rest| std::iter::once(head).chain(rest).collect())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// What a name refers to, through the first-part rule when it is not bound itself.
pub(crate) fn target(bindings: &BindingTable, identifier: &Identifier) -> Option<Target> {
    let found = match bindings.resolve(identifier) {
        Resolution::Unbound => bindings.resolve_by_first_part(identifier),
        other => other,
    };
    match found {
        Resolution::Found(binding) if binding.target != Target::Hidden => {
            Some(binding.target.clone())
        }
        _ => None,
    }
}

/// How the printers spell a name.  Formatting prints a name where the source has it, in the
/// same surface, so the spelling it was written with means the same thing there and is kept.
/// A conversion spells it by `canonical`.
pub(crate) fn spelling(bindings: &BindingTable, identifier: &Identifier, mode: Mode) -> Symbol {
    match mode {
        Mode::Format => identifier.name.clone(),
        Mode::Convert => canonical(bindings, identifier),
    }
}

/// How a name is spelled where the aliases of the surface it was written in may be missing.
/// An operator is spelled by its mixfix name and an alias of a constructor by the
/// constructor's own name, when exactly that spelling refers to the same thing at the same
/// place.  Any other name is spelled as written.
pub(crate) fn canonical(bindings: &BindingTable, identifier: &Identifier) -> Symbol {
    if operator(&identifier.name).is_some() {
        return identifier.name.clone();
    }
    let Some(meaning) = target(bindings, identifier) else {
        return identifier.name.clone();
    };
    let means_the_same = |name: &Symbol| {
        let candidate = Identifier::new(name.clone(), identifier.scopes.clone(), None);
        matches!(
            bindings.resolve(&candidate),
            Resolution::Found(binding) if binding.target == meaning
        )
    };
    let operators: Vec<&Symbol> = bindings
        .value_names()
        .filter(|name| operator(name).is_some() && means_the_same(name))
        .collect();
    // A list constructor named by its kernel spelling, as a module that starts in the kernel's
    // scope names it, takes the spelling of the preludes where nothing else has it
    let prelude_spelling = match &meaning {
        Target::Constructor(info) => list_constructor_spelling(info.id).filter(|spelling| {
            let candidate = Identifier::new(*spelling, identifier.scopes.clone(), None);
            matches!(bindings.resolve(&candidate), Resolution::Unbound)
        }),
        _ => None,
    };
    match (operators.as_slice(), &meaning, prelude_spelling) {
        ([only], _, _) => (*only).clone(),
        (_, Target::Constructor(info), _)
            if !info.name.starts_with('%') && means_the_same(&info.name) =>
        {
            info.name.clone()
        }
        (_, _, Some(spelling)) => Symbol::from(spelling),
        _ => identifier.name.clone(),
    }
}

/// How the bundled preludes spell the kernel's list constructors.
fn list_constructor_spelling(id: ConstructorId) -> Option<&'static str> {
    match id {
        ConstructorId::Kernel(KernelConstructor::Cons) => Some("_∷_"),
        ConstructorId::Kernel(KernelConstructor::Nil) => Some("Nil"),
        _ => None,
    }
}

/// How the printers spell a type name: as written when formatting, and by `canonical_type`
/// in a conversion.
pub(crate) fn type_spelling(
    bindings: &BindingTable,
    identifier: &Identifier,
    mode: Mode,
) -> Symbol {
    match mode {
        Mode::Format => identifier.name.clone(),
        Mode::Convert => canonical_type(bindings, identifier),
    }
}

/// How a type name is spelled where the aliases of the surface it was written in may be
/// missing.  A name that stands for a type operator, as the Lisp layer's `pair` stands for
/// `_,_`, is spelled by that operator when exactly one operator refers to the same type at the
/// same place.  Any other name is spelled as written.
pub(crate) fn canonical_type(bindings: &BindingTable, identifier: &Identifier) -> Symbol {
    let meaning = |name: &Symbol| {
        let candidate = Identifier::new(name.clone(), identifier.scopes.clone(), None);
        match bindings.resolve_type(&candidate) {
            Resolution::Found(binding) if binding.target != TypeTarget::Hidden => {
                Some(binding.target.clone())
            }
            _ => None,
        }
    };
    let operators = meaning(&identifier.name)
        .filter(|_| operator(&identifier.name).is_none())
        .map(|target| {
            bindings
                .type_names()
                .filter(|name| operator(name).is_some() && meaning(name).as_ref() == Some(&target))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    match operators.as_slice() {
        [only] => (*only).clone(),
        _ => identifier.name.clone(),
    }
}

/// Printed top-level items, each on the lines after the one before it, with a blank line
/// between two items where the source has one.
pub(crate) fn joined(items: &[(bool, String)]) -> String {
    items
        .iter()
        .enumerate()
        .map(|(index, (blank, text))| match (index, blank) {
            (0, _) => text.clone(),
            (_, true) => format!("\n\n{text}"),
            (_, false) => format!("\n{text}"),
        })
        .collect::<String>()
        + "\n"
}

/// One top-level item of a module: a fragment, the expression the module ends with, or, in a
/// conversion, a call of one of the program's macros on a line of its own, which stands for
/// the items that it expands to.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Unit<'module> {
    Fragment(&'module Fragment),
    Body(&'module Expression),
    Call(&'module Expansion),
}

impl Unit<'_> {
    /// Where the unit is in the source.  The hidden function of a macro has no place of its
    /// own, so the comments before a macro go with the macro's line.
    fn origin(self, source: &SourceFile) -> Option<Origin> {
        match self {
            Unit::Fragment(Fragment::Define { name, .. }) if is_macro_function(&name.name) => None,
            Unit::Fragment(fragment) => Origin::of_fragment(source, fragment),
            Unit::Body(body) => Origin::of_expression(source, body),
            Unit::Call(expansion) => Some(Origin::new(
                source,
                expansion.call.start(),
                expansion.call.end(),
            )),
        }
    }
}

/// The expressions directly inside an expression, the values of its definitions included.
fn children(expression: &Expression) -> Vec<&Expression> {
    match expression {
        Expression::Apply {
            function,
            arguments,
            ..
        } => std::iter::once(&**function)
            .chain(arguments.iter())
            .collect(),
        Expression::Lambda { clauses, .. } => clauses
            .iter()
            .flat_map(|clause| {
                std::iter::once(&clause.body)
                    .chain(clause.guard.iter().map(|guard| &guard.expression))
            })
            .collect(),
        Expression::Let {
            fragments, body, ..
        } => fragments
            .iter()
            .filter_map(|fragment| match fragment {
                Fragment::Define { value, .. } => Some(value),
                _ => None,
            })
            .chain([&**body])
            .collect(),
        Expression::Record { fields, .. } => fields.iter().map(|(_, value)| value).collect(),
        Expression::Update { record, fields, .. } => std::iter::once(&**record)
            .chain(fields.iter().map(|(_, value)| value))
            .collect(),
        Expression::Field { record, .. } => vec![record],
        Expression::Annotate { expression, .. } => vec![expression],
        Expression::Quote { splices, .. } => splices.iter().collect(),
        Expression::Name(_)
        | Expression::Literal(..)
        | Expression::Import { .. }
        | Expression::Constructor(..) => Vec::new(),
    }
}

/// An expression with each expression directly inside it, the values of its definitions and
/// the conditions of its guards included, replaced by what `each` gives for it.
pub(crate) fn with_children(
    expression: &Expression,
    each: &dyn Fn(&Expression) -> Expression,
) -> Expression {
    let fields = |fields: &[(Identifier, Expression)]| {
        fields
            .iter()
            .map(|(label, value)| (label.clone(), each(value)))
            .collect::<Arc<[_]>>()
    };
    match expression {
        Expression::Apply {
            function,
            arguments,
            span,
        } => Expression::Apply {
            function: Arc::new(each(function)),
            arguments: arguments.iter().map(each).collect(),
            span: span.clone(),
        },
        Expression::Lambda { clauses, span } => Expression::Lambda {
            clauses: clauses
                .iter()
                .map(|clause| Clause {
                    guard: clause.guard.as_ref().map(|guard| Guard {
                        expression: each(&guard.expression),
                        pattern: guard.pattern.clone(),
                    }),
                    body: each(&clause.body),
                    ..clause.clone()
                })
                .collect(),
            span: span.clone(),
        },
        Expression::Let {
            fragments,
            body,
            span,
        } => Expression::Let {
            fragments: fragments
                .iter()
                .map(|fragment| match fragment {
                    Fragment::Define { name, value, span } => Fragment::Define {
                        name: name.clone(),
                        value: each(value),
                        span: span.clone(),
                    },
                    other => other.clone(),
                })
                .collect(),
            body: Arc::new(each(body)),
            span: span.clone(),
        },
        Expression::Record {
            fields: record_fields,
            span,
        } => Expression::Record {
            fields: fields(record_fields),
            span: span.clone(),
        },
        Expression::Update {
            record,
            fields: updated,
            span,
        } => Expression::Update {
            record: Arc::new(each(record)),
            fields: fields(updated),
            span: span.clone(),
        },
        Expression::Field {
            record,
            label,
            span,
        } => Expression::Field {
            record: Arc::new(each(record)),
            label: label.clone(),
            span: span.clone(),
        },
        Expression::Annotate {
            expression: inner,
            annotation,
            span,
        } => Expression::Annotate {
            expression: Arc::new(each(inner)),
            annotation: annotation.clone(),
            span: span.clone(),
        },
        Expression::Quote {
            template,
            splices,
            span,
        } => Expression::Quote {
            template: template.clone(),
            splices: splices.iter().map(each).collect(),
            span: span.clone(),
        },
        Expression::Name(_)
        | Expression::Literal(..)
        | Expression::Import { .. }
        | Expression::Constructor(..) => expression.clone(),
    }
}

/// An expression and every expression inside it.
pub(crate) fn descendants(expression: &Expression) -> Vec<&Expression> {
    std::iter::once(expression)
        .chain(children(expression).into_iter().flat_map(descendants))
        .collect()
}

/// The syntax rules of the program itself that a module could use: those in scope where it
/// starts and after each of its steps, without the library's, which the printers know.
fn program_rules(module: &ExpandedModule) -> Vec<Arc<SyntaxRule>> {
    let (fragments, body) = parts(module);
    let nested = fragments
        .iter()
        .filter_map(|fragment| match fragment {
            Fragment::Define { value, .. } => Some(value),
            _ => None,
        })
        .chain(body.iter())
        .flat_map(descendants)
        .flat_map(|expression| match expression {
            Expression::Let { fragments, .. } => fragments.iter().collect::<Vec<_>>(),
            _ => Vec::new(),
        });
    let notations =
        std::iter::once(&module.notation).chain(fragments.iter().chain(nested).filter_map(
            |fragment| match fragment {
                Fragment::Step { notation, .. } => Some(notation),
                _ => None,
            },
        ));
    let rules = notations
        .flat_map(|notation| notation.rules.iter().cloned())
        .filter(|rule| !rule.is_bundled())
        .collect::<Vec<_>>();
    rules
        .iter()
        .enumerate()
        .filter(|(index, rule)| {
            !rules[..*index]
                .iter()
                .any(|earlier| Arc::ptr_eq(earlier, rule))
        })
        .map(|(_, rule)| rule.clone())
        .collect()
}

/// A program rule that introduced a name the expression refers to, if one did.  Printing the
/// expansion in place of the rule's syntax would change what the name means.
fn introducing_rule(expression: &Expression, rules: &[Arc<SyntaxRule>]) -> Option<Arc<SyntaxRule>> {
    descendants(expression)
        .into_iter()
        .find_map(|expression| match expression {
            Expression::Name(name) => name.span.as_ref().and_then(|span| {
                rules
                    .iter()
                    .find(|rule| name.scopes.contains(rule.introduction(span)))
                    .cloned()
            }),
            _ => None,
        })
}

fn line_start(text: &str, offset: usize) -> usize {
    text[..offset].rfind('\n').map_or(0, |newline| newline + 1)
}

/// The source of a top-level item as written, with the comments before it: from the start of
/// its first line to the comments before the next item, without trailing whitespace.
fn verbatim(
    source: &SourceFile,
    origins: &[Option<Origin>],
    leading: &[Vec<Comment>],
    trailing: &[Comment],
    index: usize,
) -> Option<String> {
    let text = source.text();
    let first = leading[index]
        .first()
        .map_or(origins[index]?.start, |comment| comment.start);
    let start = line_start(text, first);
    let end = origins
        .iter()
        .zip(leading)
        .skip(index + 1)
        .find_map(|(origin, leading)| {
            origin.map(|origin| {
                leading
                    .first()
                    .map_or(origin.start, |comment| comment.start)
            })
        })
        .or_else(|| trailing.first().map(|comment| comment.start))
        .map_or(text.len(), |end| line_start(text, end));
    // The printers write LF line endings, so text kept as written does too
    Some(text[start..end].trim_end().replace("\r\n", "\n"))
}

/// The top-level loop that both printers share.  It places the module's comments among its
/// items, prints each item with the printer in effect where it is, and joins the items.
/// `print` writes one item with the comments inside it, or nothing for an item the target
/// surface leaves out; `after` gives the printer for what follows a fragment.
pub(crate) fn print_module<P: Clone>(
    module: &ExpandedModule,
    surface: Surface,
    mode: Mode,
    opaque: &[Opaque],
    printer: P,
    after: impl Fn(&P, &Fragment) -> P,
    print: impl Fn(&P, Unit, &[Comment]) -> Outcome<Option<String>>,
) -> Outcome<String> {
    let marker = match surface {
        Surface::Standard => "--",
        Surface::Lisp => ";",
    };
    let source = &*module.source;
    let (fragments, body) = parts(module);
    // A conversion prints the program's own macro calls and rule uses as written, so the terms
    // they expanded to stand for them
    let (fragments, body) = match mode {
        Mode::Format => (fragments, body),
        Mode::Convert => (
            fragments
                .iter()
                .map(|fragment| match fragment {
                    Fragment::Define { name, value, span } => Fragment::Define {
                        name: name.clone(),
                        value: replaced(value, opaque),
                        span: span.clone(),
                    },
                    other => other.clone(),
                })
                .collect(),
            body.map(|body| replaced(&body, opaque)),
        ),
    };
    let units = fragments
        .iter()
        .map(Unit::Fragment)
        .chain(body.iter().map(Unit::Body))
        .collect::<Vec<_>>();
    // The items that one macro call expands to, as a call on a line of its own can expand to
    // several, are that call: the first stands at the call, and the others leave nothing
    let expansion_at = |origin: &Origin| {
        module.program_calls().find(|expansion| {
            let call = &expansion.call;
            call.source().path() == source.path()
                && (call.start()..call.end().max(call.start() + 1)).contains(&origin.start)
        })
    };
    let call_at = |origin: &Origin| expansion_at(origin).map(|expansion| &expansion.call);
    let (origins, repeated): (Vec<Option<Origin>>, Vec<bool>) = units
        .iter()
        .scan(None::<usize>, |previous_call, unit| {
            let origin = unit.origin(source);
            let call = origin.as_ref().and_then(call_at).map(Span::start);
            let repeated = call.is_some() && call == *previous_call;
            *previous_call = call;
            Some(match (origin, call) {
                _ if repeated => (None, true),
                (Some(origin), Some(start)) if start < origin.start => {
                    (Some(Origin::new(source, start, start)), false)
                }
                (origin, _) => (origin, false),
            })
        })
        .unzip();
    let placed = place(&module_comments(module, &fragments)?, &origins);
    let as_written =
        |index: usize| verbatim(source, &origins, &placed.leading, &placed.trailing, index);
    let is_raw = |index: usize| {
        origins[index].is_some_and(|origin| {
            source.text()[line_start(source.text(), origin.start)..]
                .trim_start()
                .starts_with("(%")
        })
    };
    // Where an item is: from its first token up to the next item
    let extent = |index: usize| {
        let end = origins[index + 1..]
            .iter()
            .flatten()
            .next()
            .map_or(source.text().len(), |next| next.start);
        origins[index].map(|origin| origin.start..end)
    };
    let within = |index: usize, span: &Span| {
        span.source().path() == source.path()
            && extent(index).is_some_and(|extent| extent.contains(&span.start()))
    };
    // The first macro call within an item.  An expansion cannot stand in for its call, since
    // its names mean what they meant in the macro's module.
    let macro_call = |index: usize| {
        extent(index)?;
        module
            .program_calls()
            .map(|expansion| &expansion.call)
            .find(|call| within(index, call))
    };
    // A syntax rule of the program, rather than one of the library's that the printers know,
    // which built part of an item and introduced a name there
    let rules = program_rules(module);
    let rule_name = |index: usize| match units[index] {
        Unit::Fragment(Fragment::Define { value, .. }) => introducing_rule(value, &rules),
        Unit::Body(body) => introducing_rule(body, &rules),
        Unit::Fragment(_) | Unit::Call(_) => None,
    };
    // A line that uses a syntax rule of the program, which a rule that builds shared forms
    // shows only by the names of its use before expansion
    let rule_use = |index: usize| {
        extent(index)?;
        module
            .rule_uses
            .iter()
            .map(|used| &used.line)
            .find(|line| within(index, line))
    };
    // In a conversion, the call that an item stands for, when its first term is located at a
    // call of one of the program's macros on a line of its own
    let stands_at = |index: usize| origins[index].as_ref().and_then(expansion_at);
    // A conversion prints a call or a use that a placeholder stands for, the call an item
    // stands for, and anything inside a call it prints
    let printed_call = |index: usize, span: &Span| {
        stands_at(index).is_some_and(|expansion| opaque::same_place(&expansion.call, span))
            || opaque.iter().any(|node| {
                node.term.is_some()
                    && matches!(node.written, opaque::Written::Call(_))
                    && opaque::same_place(node.span(), span)
            })
    };
    let inside_printed_call = |index: usize, span: &Span| {
        module.program_calls().any(|expansion| {
            let call = &expansion.call;
            printed_call(index, call)
                && call.source().path() == span.source().path()
                && call.start() <= span.start()
                && span.end() <= call.end()
        })
    };
    // The first call of the program's macros within an item that a conversion cannot print,
    // since the item's terms hold its expansion at no place the expander located
    let unprinted_call = |index: usize| {
        extent(index)?;
        module
            .program_calls()
            .map(|expansion| &expansion.call)
            .find(|call| {
                within(index, call)
                    && !printed_call(index, call)
                    && !inside_printed_call(index, call)
            })
    };
    // The first use of the program's syntax rules within an item that a conversion cannot
    // print, since the item's terms hold no term with its span
    let unprinted_rule_use = |index: usize| {
        extent(index)?;
        module.rule_uses.iter().find(|used| {
            within(index, &used.span)
                && !inside_printed_call(index, &used.span)
                && !opaque.iter().any(|node| {
                    node.term.is_some()
                        && matches!(node.written, opaque::Written::Rule(_))
                        && opaque::same_place(node.span(), &used.span)
                })
        })
    };
    // An item follows a blank line where the source has one before it or its comments
    let separated = |index: usize, first: Option<usize>| {
        first
            .or(origins[index].map(|origin| origin.start))
            .is_none_or(|first| blank_line_before(source, first))
    };
    // Formatting a file that goes on in the other surface keeps the rest of it as written
    let switches_surface = |unit: &Unit| {
        matches!(unit, Unit::Fragment(Fragment::Step { form, module, .. })
            if &**form == "%open"
                && opened_surface(module.as_ref()).is_some_and(|opened| opened != surface))
    };
    let initial = (printer, false, Vec::<(bool, String)>::new());
    let (_, switched, items) = units.iter().enumerate().try_fold(
        initial,
        |(printer, switched, items), (index, unit)| -> Outcome<_> {
            let switched = switched || (mode == Mode::Format && switches_surface(unit));
            // The hidden function of a macro is printed as the macro's own line, and the items
            // after the first that a macro call expands to as the call
            if repeated[index]
                || matches!(unit, Unit::Fragment(Fragment::Define { name, .. }) if is_macro_function(&name.name))
            {
                return Ok((printer, switched, items));
            }
            // Text kept as written already holds the comments before it
            let (printed, written) = match mode {
                Mode::Format
                    if switched
                        || is_raw(index)
                        || macro_call(index).is_some()
                        || rule_name(index).is_some()
                        || rule_use(index).is_some() =>
                {
                    (as_written(index), true)
                }
                Mode::Format => match print(&printer, *unit, &placed.inner[index]) {
                    Ok(printed) => (printed, false),
                    Err(_) => (as_written(index), true),
                },
                Mode::Convert => match (unprinted_call(index), rule_name(index)) {
                    (Some(call), _) => {
                        return Err(Box::new(
                            Diagnostic::error(
                                "convert-macro",
                                "conversion cannot print a macro call in another surface yet",
                            )
                            .at(call.clone()),
                        ));
                    }
                    (None, Some(rule)) => {
                        return Err(Box::new(
                            Diagnostic::error(
                                "convert-rule",
                                format!(
                                    "conversion cannot print what a syntax rule of `{}` builds in \
                                     another surface yet",
                                    rule.origin
                                        .as_ref()
                                        .map_or("the program", |origin| origin.source().path())
                                ),
                            )
                            .at_optional(origins[index].map(|origin| {
                                Span::new(module.source.clone(), origin.start, origin.start)
                            })),
                        ));
                    }
                    (None, None) if unprinted_rule_use(index).is_some() => {
                        return Err(Box::new(
                            Diagnostic::error(
                                "convert-rule",
                                "conversion cannot print what a syntax rule of the program builds \
                                 in another surface yet",
                            )
                            .at_optional(unprinted_rule_use(index).map(|used| used.span.clone())),
                        ));
                    }
                    (None, None) => {
                        let unit = stands_at(index).map_or(*unit, Unit::Call);
                        (print(&printer, unit, &placed.inner[index])?, false)
                    }
                },
            };
            let fragment = match unit {
                Unit::Fragment(fragment) => Some(*fragment),
                Unit::Body(_) | Unit::Call(_) => None,
            };
            let leading = &placed.leading[index];
            let start = origins[index].map_or(0, |origin| origin.start);
            let blank = separated(index, leading.first().map(|comment| comment.start));
            let item = match printed {
                Some(text) if written => Some((blank, text)),
                Some(text) => Some((
                    blank,
                    after_leading(source, leading, start, text, 0, marker),
                )),
                None if leading.is_empty() => None,
                // The comments before an item that the target leaves out stay where it was
                None => Some((
                    blank,
                    comments::leading_lines(source, leading, start, marker)
                        .join("\n")
                        .trim_end()
                        .to_owned(),
                )),
            };
            let next = match fragment {
                Some(fragment) => after(&printer, fragment),
                None => printer.clone(),
            };
            Ok((next, switched, items.into_iter().chain(item).collect()))
        },
    )?;
    let trailing = (!placed.trailing.is_empty()).then(|| {
        (
            placed
                .trailing
                .first()
                .is_none_or(|comment| blank_line_before(source, comment.start)),
            match (switched, placed.trailing.first()) {
                // After a switch to the other surface, the comments are in its spelling
                (true, Some(first)) => source.text()[line_start(source.text(), first.start)..]
                    .trim_end()
                    .replace("\r\n", "\n"),
                _ => placed
                    .trailing
                    .iter()
                    .flat_map(|comment| rendered(comment, marker))
                    .collect::<Vec<_>>()
                    .join("\n"),
            },
        )
    });
    Ok(joined(
        &items.into_iter().chain(trailing).collect::<Vec<_>>(),
    ))
}

/// Prints a module in a surface.  A module that starts in the prelude's starting scope, as the
/// programs of a project with `prelude = "none"` do, names the kernel's forms and primitives
/// without importing them, and so its output opens the kernel module on its first line.
pub fn convert(module: &ExpandedModule, surface: Surface) -> Outcome<String> {
    let printed = match surface {
        Surface::Lisp => lisp::module(module, Mode::Convert),
        Surface::Standard => standard::module(module, Mode::Convert),
    }?;
    Ok(if module.starts_in_kernel() {
        let opened = match surface {
            Surface::Lisp => "(open (import \"kernel\"))",
            Surface::Standard => "open (import \"kernel\")",
        };
        format!("{opened}\n{printed}")
    } else {
        printed
    })
}

/// The text of every comment of a module, without its marker, in order, each read with the
/// comment markers in effect at the top level where it is.  A conversion writes each of them
/// again, with the target surface's marker.
pub fn comments(module: &ExpandedModule) -> Outcome<Vec<String>> {
    let (fragments, _) = parts(module);
    module_comments(module, &fragments)
        .map(|found| found.into_iter().map(|comment| comment.body).collect())
}

/// The syntax rule that a `%syntax` step defined, from the notation after the step, which holds
/// the rule with the step's form as its origin.
pub(crate) fn defined_rule(
    notation: &meta_lisp_tree::NotationScope,
    span: Option<&Span>,
) -> Option<Arc<SyntaxRule>> {
    let span = span?;
    notation
        .rules
        .iter()
        .rev()
        .find(|rule| {
            rule.origin
                .as_ref()
                .is_some_and(|origin| opaque::same_place(origin, span))
        })
        .cloned()
}

/// Whether a step only tells the reader how the source writes comments: a `%token comment`
/// rule, or a `%hide` of one.  The printers write each comment with the target surface's
/// marker, so a conversion leaves such a step out.
pub(crate) fn is_comment_rule(form: &str, syntax: &Syntax) -> bool {
    let is_comment_token = |syntax: &Syntax| {
        matches!(syntax.as_group(), Some([head, kind, ..])
            if head.is_name("%token") && kind.is_name("comment"))
    };
    match (form, syntax.as_group()) {
        ("%token", _) => is_comment_token(syntax),
        ("%hide", Some([_, hidden @ ..])) => {
            !hidden.is_empty() && hidden.iter().all(is_comment_token)
        }
        _ => false,
    }
}

/// The function of each macro that a module defines at its top level, by the hidden name that
/// the expander binds it to, with each term that a call or a use of the program expanded to
/// replaced by a placeholder for it, as the module's other terms are in a conversion.
pub(crate) fn macro_functions(
    module: &ExpandedModule,
    opaque: &[Opaque],
) -> HashMap<Symbol, Expression> {
    let (fragments, _) = parts(module);
    fragments
        .into_iter()
        .filter_map(|fragment| match fragment {
            Fragment::Define { name, value, .. } if is_macro_function(&name.name) => {
                Some((name.name, replaced(&value, opaque)))
            }
            _ => None,
        })
        .collect()
}

/// What a macro parameter receives, by its annotation: a tree, the call site, or the trees of
/// the remaining arguments.
pub(crate) enum MacroParameter<'pattern> {
    Tree(&'pattern Identifier),
    Context(&'pattern Identifier),
    Rest(&'pattern Identifier),
}

pub(crate) fn macro_parameter(pattern: &Pattern) -> Option<MacroParameter<'_>> {
    match pattern {
        Pattern::Name(name) => Some(MacroParameter::Tree(name)),
        Pattern::Annotated(inner, annotation) => {
            let Pattern::Name(name) = &**inner else {
                return None;
            };
            match annotation {
                TypeSyntax::Name(kind) if matches!(&*kind.name, "Syntax" | "%tree") => {
                    Some(MacroParameter::Tree(name))
                }
                TypeSyntax::Name(kind) if &*kind.name == "Context" => {
                    Some(MacroParameter::Context(name))
                }
                TypeSyntax::Apply(_, arguments, _) if arguments.len() == 1 => {
                    Some(MacroParameter::Rest(name))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The clause of a macro's function: its parameters and its body.
pub(crate) fn macro_clause<'module>(
    macros: &'module HashMap<Symbol, Expression>,
    syntax: &Syntax,
    span: Option<&Span>,
) -> Outcome<(Symbol, &'module Clause)> {
    let name = match syntax.as_group() {
        Some([_, name, ..]) => name.as_name().cloned(),
        _ => None,
    };
    let clause = name
        .as_ref()
        .and_then(|name| macros.get(&Symbol::from(macro_function_name(name))))
        .and_then(|function| match without_empty_blocks(function) {
            Expression::Lambda { clauses, .. } => match &clauses[..] {
                [clause] if clause.guard.is_none() => Some(clause),
                _ => None,
            },
            _ => None,
        });
    name.zip(clause)
        .ok_or_else(|| unconvertible("this macro definition", span))
}

/// The number of the placeholder that a quoted tree is, `(%splice n)`, where the value of the
/// quotation's `n`th unquoted expression goes.
pub(crate) fn splice_index(tree: &Syntax) -> Option<usize> {
    match tree.as_group() {
        Some([head, index]) if head.is_name("%splice") => match &index.kind {
            SyntaxKind::Integer(index) => index.to_string().parse().ok(),
            _ => None,
        },
        _ => None,
    }
}

/// The expression that a quotation unquotes, without the annotation that the surfaces' unquote
/// rules give it, and whether its trees are spliced among the items around it: an annotation
/// that applies a type, as `List Syntax` does, says so.
pub(crate) fn unquoted(expression: &Expression) -> (&Expression, bool) {
    match expression {
        Expression::Annotate {
            expression: inner,
            annotation,
            ..
        } => (
            inner,
            matches!(annotation, TypeSyntax::Apply(_, arguments, _) if arguments.len() == 1),
        ),
        other => (other, false),
    }
}

/// Whether a pattern binds no variable: every name in it is a constructor.
pub(crate) fn binds_nothing(bindings: &BindingTable, pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Name(name) => matches!(target(bindings, name), Some(Target::Constructor(_))),
        Pattern::Wildcard(_) | Pattern::Literal(..) => true,
        Pattern::Group(items, _) | Pattern::Or(items, _) | Pattern::Constructor(_, items, _) => {
            items.iter().all(|item| binds_nothing(bindings, item))
        }
        Pattern::Annotated(inner, _) => binds_nothing(bindings, inner),
        Pattern::As(..) => false,
    }
}

/// Whether the program binds `True` or `False` itself, rather than only through the prelude:
/// a module that starts in the kernel's scope binds them only so, and any other module when the
/// spelling has more than one meaning in it.
pub(crate) fn binds_own_boolean(module: &ExpandedModule) -> bool {
    let bindings = &module.exports.bindings;
    ["True", "False"].iter().any(|name| {
        let targets = bindings
            .value_bindings(&Symbol::from(*name))
            .map(|binding| &binding.target)
            .collect::<Vec<_>>();
        if module.starts_in_kernel() {
            !targets.is_empty()
        } else {
            targets.windows(2).any(|pair| pair[0] != pair[1])
        }
    })
}

/// The condition that a guard which matches a pattern means, as neither surface's guard can
/// match one: a function that gives `True` for what the pattern matches and `False` for
/// anything else, applied to the guard's expression.  It is `None` when the pattern binds a
/// variable, which the clause's body could use, or when the program binds `True` or `False`
/// itself, since the surfaces' guards compare with the prelude's `True`.
pub(crate) fn guard_condition(
    bindings: &BindingTable,
    own_boolean: bool,
    guard: &Guard,
) -> Option<Expression> {
    let constant = |name: &str| Expression::Name(Identifier::new(name, ScopeSet::empty(), None));
    (binds_nothing(bindings, &guard.pattern) && !own_boolean).then(|| Expression::Apply {
        function: Arc::new(Expression::Lambda {
            clauses: Arc::from([
                Clause {
                    patterns: Arc::from([guard.pattern.clone()]),
                    guard: None,
                    body: constant("True"),
                    span: None,
                },
                Clause {
                    patterns: Arc::from([Pattern::Wildcard(None)]),
                    guard: None,
                    body: constant("False"),
                    span: None,
                },
            ]),
            span: None,
        }),
        arguments: Arc::from([guard.expression.clone()]),
        span: None,
    })
}

/// How the formatter prints what it may spell in more than one way.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FormatOptions {
    unicode_symbols: bool,
}

impl Default for FormatOptions {
    fn default() -> Self {
        Self {
            unicode_symbols: true,
        }
    }
}

impl FormatOptions {
    /// Whether a symbol written with an ASCII shorthand, such as `<=`, is printed with its
    /// main Unicode spelling, `≤`.  When it is not, each symbol keeps the spelling the source
    /// gave it.
    pub fn unicode_symbols(self, unicode_symbols: bool) -> Self {
        Self { unicode_symbols }
    }
}

/// The printed text with each token aliased to another spelling written as the source wrote
/// it.  The printers write every token in its main spelling, so for each main spelling the
/// tokens of the source and of the text that read as it are matched in order; when they are
/// not equally many, that spelling is left alone.  A spelling and its aliases read the same,
/// so a mismatch could only change how the text looks, never what it means.
fn source_spellings(module: &ExpandedModule, text: &str) -> String {
    let rules = &module.notation.tokens;
    let printed = SourceFile::new(module.source.path(), text);
    let read = |source: &Arc<SourceFile>| {
        meta_lisp_reader::tokens(source, 0, source.text().len(), rules).map(|tokens| {
            tokens
                .into_iter()
                .filter(|token| token.kind == meta_lisp_reader::TokenKind::Name)
                .map(|token| (token.text.clone(), token.span.text().to_owned(), token.span))
                .collect::<Vec<_>>()
        })
    };
    let (Ok(source), Ok(output)) = (read(&module.source), read(&printed)) else {
        return text.to_owned();
    };
    fn written<'tokens>(
        tokens: &'tokens [(Symbol, String, Span)],
        main: &Symbol,
    ) -> Vec<&'tokens (Symbol, String, Span)> {
        tokens
            .iter()
            .filter(|(spelling, _, _)| spelling == main)
            .collect()
    }
    let aliased = source
        .iter()
        .filter(|(main, written, _)| **main != **written)
        .map(|(main, _, _)| main.clone())
        .collect::<std::collections::BTreeSet<_>>();
    let replacements = aliased
        .iter()
        .flat_map(|main| {
            let from = written(&source, main);
            let into = written(&output, main);
            if from.len() == into.len() {
                into.into_iter()
                    .zip(from)
                    .filter(|((_, printed, _), (_, original, _))| printed != original)
                    .map(|((_, _, span), (_, original, _))| {
                        ((span.start(), span.end()), original.clone())
                    })
                    .collect::<Vec<_>>()
            } else {
                Vec::new()
            }
        })
        .collect::<std::collections::BTreeMap<(usize, usize), String>>();
    let (rest, pieces) = replacements.iter().fold(
        (0, String::new()),
        |(from, pieces), ((start, end), original)| (*end, pieces + &text[from..*start] + original),
    );
    pieces + &text[rest..]
}

/// Prints a module again in its own surface.  A raw kernel form, a line the printer cannot
/// write, and the rest of a standard-surface file after it opens the Lisp notation stay as
/// written.
pub fn format(
    module: &ExpandedModule,
    surface: Surface,
    options: FormatOptions,
) -> Outcome<String> {
    let text = match surface {
        Surface::Lisp => lisp::module(module, Mode::Format),
        Surface::Standard => standard::module(module, Mode::Format),
    }?;
    Ok(if options.unicode_symbols {
        text
    } else {
        source_spellings(module, &text)
    })
}
