// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Which parameters a signature declares lazy.  A parameter is lazy when its type is
//! `%lazy t`, possibly through aliases such as the prelude's `Lazy a`; arrows are found the same
//! way, through aliases such as `_->_` and the first part `->` that stands for it.

use std::sync::Arc;

use meta_lisp_kernel::{
    Binding, BindingTable, Fragment, Identifier, KernelType, Resolution, Target, TypeSyntax,
    TypeTarget,
};

use crate::LazyTable;

/// The lazy parameters of every function a block's signatures give lazy parameters.
pub(crate) fn lazy_functions(fragments: &[Fragment], bindings: &BindingTable) -> LazyTable {
    fragments
        .iter()
        .filter_map(|fragment| match fragment {
            Fragment::Signature {
                name, annotation, ..
            } => Some((name, annotation)),
            _ => None,
        })
        .filter_map(|(name, annotation)| {
            let id = match bindings.resolve(name) {
                Resolution::Found(Binding {
                    target: Target::Variable(id),
                    ..
                }) => *id,
                _ => return None,
            };
            let positions = parameters(annotation, bindings, 0);
            positions
                .iter()
                .any(|lazy| *lazy)
                .then(|| (id, Arc::from(positions)))
        })
        .collect()
}

enum View {
    Arrow(Box<TypeSyntax>, Box<TypeSyntax>),
    Lazy,
    Other,
}

/// How deep alias expansion goes before giving up, which only a cyclic alias reaches.
const ALIAS_DEPTH: usize = 64;

fn parameters(annotation: &TypeSyntax, bindings: &BindingTable, depth: usize) -> Vec<bool> {
    match view(annotation, bindings, depth) {
        View::Arrow(parameter, result) => {
            let lazy = matches!(view(&parameter, bindings, depth), View::Lazy);
            std::iter::once(lazy)
                .chain(parameters(&result, bindings, depth))
                .collect()
        }
        View::Lazy | View::Other => Vec::new(),
    }
}

fn view(annotation: &TypeSyntax, bindings: &BindingTable, depth: usize) -> View {
    if depth > ALIAS_DEPTH {
        return View::Other;
    }
    let (head, arguments): (&Identifier, Vec<TypeSyntax>) = match annotation {
        TypeSyntax::Name(name) => (name, Vec::new()),
        TypeSyntax::Apply(head, arguments, _) => match &**head {
            TypeSyntax::Name(name) => (name, arguments.to_vec()),
            _ => return View::Other,
        },
        TypeSyntax::Record { .. } => return View::Other,
    };
    // An unbound head is read by its first part, as the type checker reads it, so that the
    // Lisp surface's `->` is the arrow
    let resolution = match bindings.resolve_type(head) {
        Resolution::Unbound => bindings.resolve_type_by_first_part(head),
        other => other,
    };
    match resolution {
        Resolution::Found(binding) => match (&binding.target, arguments.as_slice()) {
            (TypeTarget::Kernel(KernelType::Arrow), [parameter, result]) => {
                View::Arrow(Box::new(parameter.clone()), Box::new(result.clone()))
            }
            (TypeTarget::Kernel(KernelType::Lazy), [_]) => View::Lazy,
            (TypeTarget::Alias(definition), arguments)
                if definition.parameters.len() == arguments.len() =>
            {
                let expanded = definition.parameters.iter().zip(arguments).fold(
                    definition.aliased.clone(),
                    |aliased, (parameter, argument)| substitute(&aliased, parameter, argument),
                );
                view(&expanded, bindings, depth + 1)
            }
            _ => View::Other,
        },
        _ => View::Other,
    }
}

fn substitute(
    annotation: &TypeSyntax,
    parameter: &Identifier,
    argument: &TypeSyntax,
) -> TypeSyntax {
    match annotation {
        TypeSyntax::Name(name)
            if name.name == parameter.name && name.scopes == parameter.scopes =>
        {
            argument.clone()
        }
        TypeSyntax::Name(_) => annotation.clone(),
        TypeSyntax::Apply(head, arguments, span) => TypeSyntax::Apply(
            Arc::new(substitute(head, parameter, argument)),
            arguments
                .iter()
                .map(|inner| substitute(inner, parameter, argument))
                .collect(),
            span.clone(),
        ),
        TypeSyntax::Record { fields, rest, span } => TypeSyntax::Record {
            fields: fields
                .iter()
                .map(|(label, field)| (label.clone(), substitute(field, parameter, argument)))
                .collect(),
            rest: rest.clone(),
            span: span.clone(),
        },
    }
}
