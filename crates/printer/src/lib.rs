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
//! Comments are not kept yet, because kernel terms do not hold them, and a construct that the
//! target surface cannot write is reported instead of guessed.

mod lisp;
mod standard;

use meta_lisp_diagnostics::{Diagnostic, Outcome, Span};
use meta_lisp_expander::ExpandedModule;
use meta_lisp_kernel::{
    BindingTable, Expression, Fragment, Identifier, Pattern, Resolution, Target, TypeSyntax,
};
use meta_lisp_tree::{MixfixElement, Symbol, Syntax, SyntaxKind, mixfix_elements};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Surface {
    Standard,
    Lisp,
}

/// Columns a printed line may take before the printers break it
pub(crate) const WIDTH: usize = 96;

/// Bundled module that holds the Lisp surface's notation
pub(crate) const LISP_NOTATION: &str = "lisp/notation";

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

/// Whether a module expression opens the bundled Lisp notation, as a standard-surface file
/// does to continue in the Lisp surface.
pub(crate) fn opens_lisp_notation(module: &Syntax) -> bool {
    match module.as_group() {
        Some([head, path]) => {
            (head.is_name("%import") || head.is_name("import"))
                && matches!(&path.kind, SyntaxKind::Text(text) if &**text == LISP_NOTATION)
        }
        _ => false,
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

/// Whether a type is the function type `a -> b`, however the surface spelled the arrow.
pub(crate) fn is_arrow(head: &TypeSyntax) -> bool {
    matches!(head, TypeSyntax::Name(name) if matches!(&*name.name, "_->_" | "->" | "%arrow"))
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
    match (operators.as_slice(), &meaning) {
        ([only], _) => (*only).clone(),
        (_, Target::Constructor(info))
            if !info.name.starts_with('%') && means_the_same(&info.name) =>
        {
            info.name.clone()
        }
        _ => identifier.name.clone(),
    }
}

/// Printed top-level items joined with a blank line between them, except that a signature
/// stays on the line above the definition it describes.  Each item keeps the fragment it was
/// printed from, and the module's final expression has none.
pub(crate) fn joined(items: &[(Option<&Fragment>, String)]) -> String {
    let separators =
        std::iter::once("").chain(items.windows(2).map(|pair| match (pair[0].0, pair[1].0) {
            (
                Some(Fragment::Signature {
                    name: described, ..
                }),
                Some(Fragment::Define { name: defined, .. }),
            ) if described.name == defined.name => "\n",
            _ => "\n\n",
        }));
    separators
        .zip(items)
        .map(|(separator, (_, text))| format!("{separator}{text}"))
        .collect::<String>()
        + "\n"
}

/// Prints a module in a surface.
pub fn convert(module: &ExpandedModule, surface: Surface) -> Outcome<String> {
    match surface {
        Surface::Lisp => lisp::module(module),
        Surface::Standard => standard::module(module),
    }
}
