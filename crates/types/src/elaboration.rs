// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The elaboration of a module: its resolved terms with the types that inference found.  Every
//! lambda has the types of its parameters and of its result, every use of a variable,
//! constructor or primitive has the types its scheme's variables stand for there, and every
//! definition has its scheme.  The types are recorded as inference creates them, before the
//! substitution is complete, so they are only meaningful against the final state, which the
//! module's `Elaboration` keeps.

use std::sync::Arc;

use meta_lisp_kernel::{ConstructorInfo, Literal, ModuleId, Primitive, VariableId};
use meta_lisp_resolver::Pattern;
use meta_lisp_tree::{Symbol, Syntax};

use crate::{
    infer::Environment,
    state::State,
    types::{Rigid, Scheme, Type, TypeVariable},
};

/// A resolved term with the types inference gave it.
#[derive(Clone, Debug)]
pub(crate) enum Typed {
    /// A variable, with the types its scheme's variables stand for at this use.  A use inside
    /// the definition's own recursive group, before it is generalized, has none.
    Variable {
        id: VariableId,
        name: Symbol,
        instantiation: Vec<Type>,
    },
    /// A constructor, with the arguments of its data type
    Constructor {
        info: Arc<ConstructorInfo>,
        instantiation: Vec<Type>,
    },
    Primitive {
        primitive: Primitive,
        instantiation: Vec<Type>,
    },
    /// A module's record as a value, with the types each field's scheme's variables stand for
    Module {
        module: ModuleId,
        fields: Vec<(Symbol, Vec<Type>)>,
    },
    /// A field of a module's record, with the types its scheme's variables stand for here
    ModuleField {
        module: ModuleId,
        label: Symbol,
        instantiation: Vec<Type>,
    },
    Literal(Literal),
    Apply {
        function: Arc<Typed>,
        arguments: Arc<[Typed]>,
    },
    Lambda(Arc<TypedLambda>),
    Let {
        groups: Arc<[TypedGroup]>,
        body: Arc<Typed>,
    },
    Record(Arc<[(Symbol, Typed)]>),
    Field {
        record: Arc<Typed>,
        label: Symbol,
    },
    Update {
        record: Arc<Typed>,
        fields: Arc<[(Symbol, Typed)]>,
    },
    Quote {
        template: Syntax,
        splices: Arc<[Typed]>,
    },
    Delay(Arc<Typed>),
    Force(Arc<Typed>),
}

/// A function: the types of its parameters and result, and its clauses.
#[derive(Clone, Debug)]
pub(crate) struct TypedLambda {
    pub(crate) parameters: Vec<Type>,
    pub(crate) result: Type,
    pub(crate) clauses: Vec<TypedClause>,
}

/// A clause.  Patterns need no types of their own, since the types of the values they match
/// give the types of the variables they bind.
#[derive(Clone, Debug)]
pub(crate) struct TypedClause {
    pub(crate) patterns: Arc<[Pattern]>,
    pub(crate) guard: Option<(Typed, Pattern)>,
    pub(crate) body: Typed,
}

/// A definition with its final scheme.  A definition with a signature is checked with rigid
/// variables standing for its scheme's variables, which `rigids` pairs up.
#[derive(Clone, Debug)]
pub(crate) struct TypedDefinition {
    pub(crate) id: VariableId,
    pub(crate) name: Symbol,
    pub(crate) scheme: Scheme,
    pub(crate) rigids: Vec<(TypeVariable, Rigid)>,
    pub(crate) value: Typed,
}

/// A recursive group: the constructors it declares with their schemes, and its definitions in
/// the order inference checked them.
#[derive(Clone, Debug, Default)]
pub(crate) struct TypedGroup {
    pub(crate) constructors: Vec<(Arc<ConstructorInfo>, Scheme)>,
    pub(crate) definitions: Vec<TypedDefinition>,
}

impl Typed {
    /// The terms directly inside this one, guards and definitions included.
    pub(crate) fn children(&self) -> Vec<&Typed> {
        match self {
            Typed::Variable { .. }
            | Typed::Constructor { .. }
            | Typed::Primitive { .. }
            | Typed::Module { .. }
            | Typed::ModuleField { .. }
            | Typed::Literal(_) => Vec::new(),
            Typed::Apply {
                function,
                arguments,
            } => std::iter::once(&**function)
                .chain(arguments.iter())
                .collect(),
            Typed::Lambda(lambda) => lambda
                .clauses
                .iter()
                .flat_map(|clause| {
                    clause
                        .guard
                        .iter()
                        .map(|(condition, _)| condition)
                        .chain([&clause.body])
                })
                .collect(),
            Typed::Let { groups, body } => groups
                .iter()
                .flat_map(|group| group.definitions.iter().map(|definition| &definition.value))
                .chain([&**body])
                .collect(),
            Typed::Record(fields) => fields.iter().map(|(_, value)| value).collect(),
            Typed::Field { record, .. } => vec![&**record],
            Typed::Update { record, fields } => std::iter::once(&**record)
                .chain(fields.iter().map(|(_, value)| value))
                .collect(),
            Typed::Quote { splices, .. } => splices.iter().collect(),
            Typed::Delay(inner) | Typed::Force(inner) => vec![&**inner],
        }
    }

    /// This term and every term inside it, outermost first.
    pub(crate) fn descendants(&self) -> Vec<&Typed> {
        std::iter::once(self)
            .chain(self.children().into_iter().flat_map(Typed::descendants))
            .collect()
    }
}

/// A module's elaboration: its top-level groups and body, the state of inference after the
/// whole module, which completes their types, and the environment the module was checked in,
/// which gives the schemes of what it imports.
#[derive(Clone, Debug)]
pub struct Elaboration {
    pub(crate) groups: Arc<[TypedGroup]>,
    pub(crate) body: Arc<Typed>,
    pub(crate) state: State,
    pub(crate) environment: Environment,
}

impl Elaboration {
    /// The type of each variable that the module binds and inference recorded a type for: the
    /// scheme of every definition, those of nested blocks included, and the type of every
    /// parameter that a clause binds to a variable as a whole.  The types are resolved against
    /// the final state of inference, so they are complete, and tooling can show them.
    pub fn bound_types(&self) -> Vec<(VariableId, Scheme)> {
        let terms = self
            .groups
            .iter()
            .flat_map(|group| group.definitions.iter())
            .map(|definition| &definition.value)
            .chain([&*self.body])
            .flat_map(Typed::descendants)
            .collect::<Vec<_>>();
        let nested = terms
            .iter()
            .filter_map(|term| match term {
                Typed::Let { groups, .. } => Some(groups.iter()),
                _ => None,
            })
            .flatten();
        let definitions = self
            .groups
            .iter()
            .chain(nested)
            .flat_map(|group| group.definitions.iter())
            .map(|definition| {
                let scheme = Scheme {
                    quantified: definition.scheme.quantified.clone(),
                    body: self.state.resolve(&definition.scheme.body),
                };
                (definition.id, scheme)
            });
        let parameters = terms
            .iter()
            .filter_map(|term| match term {
                Typed::Lambda(lambda) => Some(lambda),
                _ => None,
            })
            .flat_map(|lambda| {
                lambda.clauses.iter().flat_map(|clause| {
                    clause.patterns.iter().zip(&lambda.parameters).filter_map(
                        |(pattern, parameter)| {
                            let resolved = Scheme::monomorphic(self.state.resolve(parameter));
                            Some((whole_variable(pattern)?, resolved))
                        },
                    )
                })
            });
        definitions.chain(parameters).collect()
    }
}

/// The variable that a pattern binds to the whole value it matches, if it binds one.
fn whole_variable(pattern: &Pattern) -> Option<VariableId> {
    match pattern {
        Pattern::Variable { id, .. } | Pattern::As { id, .. } => Some(*id),
        Pattern::Annotated { pattern, .. } => whole_variable(pattern),
        Pattern::Wildcard(_)
        | Pattern::Literal(..)
        | Pattern::Constructor { .. }
        | Pattern::Or { .. } => None,
    }
}
