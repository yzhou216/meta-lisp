// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Types as written, turned into types.  Names resolve in the type namespace: kernel types,
//! data types, aliases, which expand, and the parameters of the declaration being read.  In a
//! signature or an annotation, a name that is not bound is a type variable.

use std::sync::Arc;

use imbl::HashMap;
use meta_lisp_diagnostics::{Diagnostic, Span};
use meta_lisp_kernel::{BindingTable, KernelType, Resolution, TypeSyntax, TypeTarget, VariableId};
use meta_lisp_tree::Symbol;

use crate::{
    state::State,
    types::{Constant, Row, Type},
};

/// What an unbound name in a type means.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Unbound {
    /// A type variable, as in a signature or annotation
    Variable,
    /// An error, as in the fields of a data declaration
    Error,
}

pub(crate) struct Conversion<'context> {
    pub(crate) bindings: &'context BindingTable,
    /// Types of the parameters of the declaration being read
    pub(crate) parameters: &'context std::collections::HashMap<VariableId, Type>,
    /// Number of parameters of each data type
    pub(crate) arities: &'context HashMap<meta_lisp_kernel::TypeId, usize>,
    pub(crate) unbound: Unbound,
    pub(crate) level: u32,
}

/// Type variables named so far in one type, so that each name means one variable.
pub(crate) type Names = HashMap<Symbol, Type>;

type Converted = Result<(Type, State, Names), Box<Diagnostic>>;

fn error(code: &'static str, message: impl Into<String>, span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(Diagnostic::error(code, message).at_optional(span.cloned()))
}

/// How deep alias expansion goes before giving up, which only a cyclic alias reaches.
const ALIAS_DEPTH: usize = 64;

/// Whether `Lazy` appears in a written type only where it may: as the type of a function's
/// parameter, and as the whole type of a constructor's field, which `lazy_here` allows.  It
/// is never the argument of a type constructor, a record field, a function's result, the
/// type of a definition or the inner type of another `Lazy`.
pub(crate) fn lazy_in_place(type_: &Type, lazy_here: bool) -> bool {
    match type_ {
        Type::Lazy(inner) => lazy_here && lazy_in_place(inner, false),
        Type::Arrow(parameter, result) => {
            lazy_in_place(parameter, true) && lazy_in_place(result, false)
        }
        Type::Constant(_, arguments) => arguments
            .iter()
            .all(|argument| lazy_in_place(argument, false)),
        Type::Record(row) => row.fields.values().all(|field| lazy_in_place(field, false)),
        Type::Variable(_) | Type::Rigid(_) => true,
    }
}

/// The error for a written type with `Lazy` where it may not be.
pub(crate) fn misplaced_lazy(span: Option<&Span>) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::error(
            "lazy-position",
            "`Lazy` can only be the type of a function's parameter or of a constructor's field",
        )
        .at_optional(span.cloned()),
    )
}

impl Conversion<'_> {
    pub(crate) fn convert(&self, syntax: &TypeSyntax, state: State, names: Names) -> Converted {
        self.convert_at(syntax, state, names, 0)
    }

    fn convert_at(
        &self,
        syntax: &TypeSyntax,
        state: State,
        names: Names,
        depth: usize,
    ) -> Converted {
        match syntax {
            TypeSyntax::Name(name) => self.named(name, &[], syntax.span(), state, names, depth),
            TypeSyntax::Apply(head, arguments, span) => match &**head {
                TypeSyntax::Name(name) => {
                    self.named(name, arguments, span.as_ref(), state, names, depth)
                }
                _ => Err(error(
                    "malformed-type",
                    "only a named type can be applied to arguments",
                    span.as_ref(),
                )),
            },
            TypeSyntax::Record { fields, rest, .. } => {
                let (fields, state, names) = fields.iter().try_fold(
                    (Vec::new(), state, names),
                    |(converted, state, names), (label, field)| {
                        let (field, state, names) = self.convert_at(field, state, names, depth)?;
                        Ok::<_, Box<Diagnostic>>((
                            converted
                                .into_iter()
                                .chain([(label.name.clone(), field)])
                                .collect::<Vec<_>>(),
                            state,
                            names,
                        ))
                    },
                )?;
                let (rest, state, names) = match rest {
                    None => (None, state, names),
                    Some(rest) => match names.get(&rest.name) {
                        Some(Type::Variable(variable)) => (Some(*variable), state, names),
                        _ => {
                            let (variable, state) = state.fresh_variable(self.level);
                            let names = names.update(rest.name.clone(), Type::Variable(variable));
                            (Some(variable), state, names)
                        }
                    },
                };
                Ok((
                    Type::Record(Arc::new(Row {
                        fields: fields.into_iter().collect(),
                        rest,
                    })),
                    state,
                    names,
                ))
            }
        }
    }

    fn arguments(
        &self,
        arguments: &[TypeSyntax],
        state: State,
        names: Names,
        depth: usize,
    ) -> Result<(Vec<Type>, State, Names), Box<Diagnostic>> {
        arguments.iter().try_fold(
            (Vec::new(), state, names),
            |(converted, state, names), argument| {
                let (argument, state, names) = self.convert_at(argument, state, names, depth)?;
                Ok((
                    converted.into_iter().chain([argument]).collect(),
                    state,
                    names,
                ))
            },
        )
    }

    fn named(
        &self,
        name: &meta_lisp_kernel::Identifier,
        arguments: &[TypeSyntax],
        span: Option<&Span>,
        state: State,
        names: Names,
        depth: usize,
    ) -> Converted {
        let wrong_count = |expected: usize| {
            error(
                "type-arity",
                format!(
                    "the type `{}` takes {expected} arguments, but {} are given",
                    name.name,
                    arguments.len()
                ),
                span,
            )
        };
        let resolution = match self.bindings.resolve_type(name) {
            Resolution::Unbound => match self.bindings.resolve_type_by_first_part(name) {
                found @ Resolution::Found(_) => found,
                _ => Resolution::Unbound,
            },
            other => other,
        };
        match resolution {
            Resolution::Found(binding) => match &binding.target {
                TypeTarget::Kernel(kernel) => {
                    let (arguments, state, names) =
                        self.arguments(arguments, state, names, depth)?;
                    let simple = |constant: Constant, arguments: Vec<Type>| {
                        if arguments.is_empty() {
                            Ok(Type::constant(constant))
                        } else {
                            Err(wrong_count(0))
                        }
                    };
                    let converted = match kernel {
                        KernelType::Integer => simple(Constant::Integer, arguments),
                        KernelType::Float => simple(Constant::Float, arguments),
                        KernelType::String => simple(Constant::String, arguments),
                        KernelType::Tree => simple(Constant::Tree, arguments),
                        KernelType::List => match <[Type; 1]>::try_from(arguments) {
                            Ok([element]) => Ok(Type::list(element)),
                            Err(_) => Err(wrong_count(1)),
                        },
                        KernelType::Lazy => match <[Type; 1]>::try_from(arguments) {
                            Ok([inner]) => Ok(Type::Lazy(Arc::new(inner))),
                            Err(_) => Err(wrong_count(1)),
                        },
                        KernelType::Arrow => match <[Type; 2]>::try_from(arguments) {
                            Ok([parameter, result]) => Ok(Type::arrow(parameter, result)),
                            Err(_) => Err(wrong_count(2)),
                        },
                        KernelType::Record => {
                            if arguments.is_empty() {
                                Ok(Type::record([], None))
                            } else {
                                Err(wrong_count(0))
                            }
                        }
                    }?;
                    Ok((converted, state, names))
                }
                TypeTarget::Data(id) => {
                    let (arguments, state, names) =
                        self.arguments(arguments, state, names, depth)?;
                    match self.arities.get(id) {
                        Some(arity) if *arity != arguments.len() => Err(wrong_count(*arity)),
                        _ => Ok((
                            Type::Constant(
                                Constant::Data(*id, name.name.clone()),
                                arguments.into(),
                            ),
                            state,
                            names,
                        )),
                    }
                }
                TypeTarget::Alias(definition) => {
                    if definition.parameters.len() != arguments.len() {
                        return Err(wrong_count(definition.parameters.len()));
                    }
                    if depth > ALIAS_DEPTH {
                        return Err(error(
                            "cyclic-alias",
                            format!("the alias `{}` refers to itself", name.name),
                            span,
                        ));
                    }
                    let (arguments, state, names) =
                        self.arguments(arguments, state, names, depth)?;
                    let parameters = definition
                        .parameters
                        .iter()
                        .zip(arguments)
                        .filter_map(|(parameter, argument)| {
                            match self.bindings.resolve_type(parameter) {
                                Resolution::Found(binding) => match binding.target {
                                    TypeTarget::Parameter(id) => Some((id, argument)),
                                    _ => None,
                                },
                                _ => None,
                            }
                        })
                        .chain(
                            self.parameters
                                .iter()
                                .map(|(id, parameter)| (*id, parameter.clone())),
                        )
                        .collect();
                    let inner = Conversion {
                        parameters: &parameters,
                        ..*self
                    };
                    inner.convert_at(&definition.aliased, state, names, depth + 1)
                }
                TypeTarget::Parameter(id) => match self.parameters.get(id) {
                    Some(parameter) if arguments.is_empty() => {
                        Ok((parameter.clone(), state, names))
                    }
                    Some(_) => Err(error(
                        "type-arity",
                        format!("the type parameter `{}` takes no arguments", name.name),
                        span,
                    )),
                    None => Err(error(
                        "unbound-type",
                        format!(
                            "the type parameter `{}` is used outside its declaration",
                            name.name
                        ),
                        span,
                    )),
                },
                TypeTarget::Hidden => Err(error(
                    "hidden-name",
                    format!("the type `{}` is hidden here", name.name),
                    span,
                )),
            },
            Resolution::Unbound if self.unbound == Unbound::Variable && arguments.is_empty() => {
                match names.get(&name.name) {
                    Some(variable) => Ok((variable.clone(), state, names)),
                    None => {
                        let (variable, state) = state.fresh(self.level);
                        let names = names.update(name.name.clone(), variable.clone());
                        Ok((variable, state, names))
                    }
                }
            }
            Resolution::Unbound => Err(error(
                "unbound-type",
                format!("the type `{}` is not bound", name.name),
                span,
            )),
            Resolution::Ambiguous(_) => Err(error(
                "ambiguous-name",
                format!(
                    "the type `{}` refers to more than one binding here",
                    name.name
                ),
                span,
            )),
        }
    }
}
