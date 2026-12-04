// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Resolved terms: what the type checker checks and the evaluator runs.

use std::sync::Arc;

use meta_lisp_diagnostics::Span;
use meta_lisp_kernel::{
    BindingTable, ConstructorInfo, DataDeclaration, Identifier, KernelType, Literal, ModuleId,
    Primitive, TypeSyntax, VariableId,
};
use meta_lisp_tree::{Symbol, Syntax};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Term {
    Variable {
        id: VariableId,
        name: Symbol,
        span: Option<Span>,
    },
    Constructor(Arc<ConstructorInfo>, Option<Span>),
    Primitive(Primitive, Option<Span>),
    PrimitiveRecord(KernelType),
    Module(ModuleId),
    Literal(Literal, Option<Span>),
    Apply {
        function: Arc<Term>,
        arguments: Arc<[Term]>,
        span: Option<Span>,
    },
    Lambda(Arc<Lambda>),
    Let {
        groups: Arc<[Group]>,
        body: Arc<Term>,
    },
    Record {
        fields: Arc<[(Symbol, Term)]>,
        span: Option<Span>,
    },
    Field {
        record: Arc<Term>,
        label: Symbol,
        span: Option<Span>,
    },
    Update {
        record: Arc<Term>,
        fields: Arc<[(Symbol, Term)]>,
        span: Option<Span>,
    },
    Annotate {
        term: Arc<Term>,
        annotation: TypeSyntax,
        span: Option<Span>,
    },
    /// A quoted tree, whose `(%splice n)` placeholders the splices fill
    Quote {
        template: Syntax,
        splices: Arc<[Term]>,
        span: Option<Span>,
    },
    /// An argument passed to a lazy parameter or field, evaluated when it is first forced,
    /// which the type checker inserts
    Delay(Arc<Term>),
    /// A use of a lazy value where a value is needed, which the type checker inserts
    Force(Arc<Term>),
}

impl Term {
    /// Whether the term is a literal, a constructor or a lambda, possibly under an annotation,
    /// whose value takes no work to compute and cannot abort.  A delayed constant is passed
    /// as its value, without a thunk, since forcing a value that is not a thunk gives the value
    /// itself; the evaluator and native code both do so, so that a lazy field that holds one
    /// shows its value.
    pub fn is_constant(&self) -> bool {
        match self {
            Term::Literal(..) | Term::Constructor(..) | Term::Lambda(_) => true,
            Term::Annotate { term, .. } => term.is_constant(),
            _ => false,
        }
    }

    /// The lambda that the term is, possibly under annotations.  A definition whose term is
    /// one is a function of its group, which the group's definitions may refer to in a cycle.
    pub fn lambda(&self) -> Option<&Arc<Lambda>> {
        match self {
            Term::Lambda(lambda) => Some(lambda),
            Term::Annotate { term, .. } => term.lambda(),
            _ => None,
        }
    }

    pub fn span(&self) -> Option<&Span> {
        match self {
            Term::Variable { span, .. }
            | Term::Constructor(_, span)
            | Term::Primitive(_, span)
            | Term::Literal(_, span)
            | Term::Apply { span, .. }
            | Term::Record { span, .. }
            | Term::Field { span, .. }
            | Term::Update { span, .. }
            | Term::Annotate { span, .. } => span.as_ref(),
            Term::Lambda(lambda) => lambda.span.as_ref(),
            Term::Let { body, .. } => body.span(),
            Term::Quote { span, .. } => span.as_ref(),
            Term::Delay(inner) | Term::Force(inner) => inner.span(),
            Term::PrimitiveRecord(_) | Term::Module(_) => None,
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Lambda {
    pub arity: usize,
    pub clauses: Arc<[Clause]>,
    pub span: Option<Span>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Clause {
    pub patterns: Arc<[Pattern]>,
    pub guard: Option<Guard>,
    pub body: Arc<Term>,
    pub span: Option<Span>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Guard {
    pub expression: Term,
    pub pattern: Pattern,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Pattern {
    Variable {
        id: VariableId,
        name: Identifier,
    },
    Wildcard(Option<Span>),
    Literal(Literal, Option<Span>),
    Constructor {
        info: Arc<ConstructorInfo>,
        arguments: Arc<[Pattern]>,
        span: Option<Span>,
    },
    As {
        id: VariableId,
        name: Identifier,
        pattern: Arc<Pattern>,
    },
    Or {
        alternatives: Arc<[Pattern]>,
        span: Option<Span>,
    },
    Annotated {
        pattern: Arc<Pattern>,
        annotation: TypeSyntax,
    },
}

impl Pattern {
    /// The variables a pattern binds, in order.  An or-pattern binds those of its first
    /// alternative, which every alternative shares.
    pub fn variables(&self) -> Vec<(Identifier, VariableId)> {
        match self {
            Pattern::Variable { id, name } => vec![(name.clone(), *id)],
            Pattern::Wildcard(_) | Pattern::Literal(..) => Vec::new(),
            Pattern::Constructor { arguments, .. } => {
                arguments.iter().flat_map(Pattern::variables).collect()
            }
            Pattern::As { id, name, pattern } => std::iter::once((name.clone(), *id))
                .chain(pattern.variables())
                .collect(),
            Pattern::Or { alternatives, .. } => alternatives
                .first()
                .map(Pattern::variables)
                .unwrap_or_default(),
            Pattern::Annotated { pattern, .. } => pattern.variables(),
        }
    }

    pub fn span(&self) -> Option<&Span> {
        match self {
            Pattern::Variable { name, .. } | Pattern::As { name, .. } => name.span.as_ref(),
            Pattern::Wildcard(span)
            | Pattern::Literal(_, span)
            | Pattern::Constructor { span, .. }
            | Pattern::Or { span, .. } => span.as_ref(),
            Pattern::Annotated { pattern, .. } => pattern.span(),
        }
    }
}

/// A definition of a recursive group.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Definition {
    pub id: VariableId,
    pub name: Symbol,
    pub value: Term,
    pub span: Option<Span>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Signature {
    pub id: VariableId,
    pub name: Symbol,
    pub annotation: TypeSyntax,
    pub span: Option<Span>,
}

/// A recursive group: its functions, which may call each other, and its other values in the
/// order they must be computed.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Group {
    pub functions: Vec<Definition>,
    pub values: Vec<Definition>,
    pub data: Vec<Arc<DataDeclaration>>,
    pub signatures: Vec<Signature>,
}

/// A module after resolution.
#[derive(Clone, Debug)]
pub struct ResolvedModule {
    pub id: ModuleId,
    pub groups: Arc<[Group]>,
    pub body: Term,
    pub bindings: BindingTable,
}
