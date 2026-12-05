// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Kernel terms, as the expander produces them from `Syntax`.  Names are still identifiers
//! with hygiene scopes; the resolver decides what each one refers to.

use std::{fmt, sync::Arc};

use meta_lisp_diagnostics::Span;
use meta_lisp_tree::{Integer, NotationScope, ScopeSet, Symbol, Syntax};
use serde::{Deserialize, Serialize};

use crate::bindings::{ConstructorInfo, ModuleId, TypeId};

/// A name with the hygiene scopes it carries.
#[derive(Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Identifier {
    pub name: Symbol,
    pub scopes: ScopeSet,
    pub span: Option<Span>,
}

impl Identifier {
    pub fn new(name: impl Into<Symbol>, scopes: ScopeSet, span: Option<Span>) -> Self {
        Self {
            name: name.into(),
            scopes,
            span,
        }
    }
}

impl fmt::Debug for Identifier {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.name)
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Literal {
    Integer(#[serde(with = "meta_lisp_tree::serialization::integer")] Arc<Integer>),
    Float(f64),
    Text(Arc<str>),
}

#[derive(Clone, Debug)]
pub enum Expression {
    Name(Identifier),
    Literal(Literal, Option<Span>),
    Apply {
        function: Arc<Expression>,
        arguments: Arc<[Expression]>,
        span: Option<Span>,
    },
    Lambda {
        clauses: Arc<[Clause]>,
        span: Option<Span>,
    },
    Let {
        fragments: Arc<[Fragment]>,
        body: Arc<Expression>,
        span: Option<Span>,
    },
    Record {
        fields: Arc<[(Identifier, Expression)]>,
        span: Option<Span>,
    },
    Field {
        record: Arc<Expression>,
        label: Identifier,
        span: Option<Span>,
    },
    Update {
        record: Arc<Expression>,
        fields: Arc<[(Identifier, Expression)]>,
        span: Option<Span>,
    },
    Annotate {
        expression: Arc<Expression>,
        annotation: TypeSyntax,
        span: Option<Span>,
    },
    /// A quoted tree.  Each `(%unquote e)` at the quote's own depth is replaced by a
    /// placeholder `(%splice n)`, and the expressions are evaluated to fill them.
    Quote {
        template: Syntax,
        splices: Arc<[Expression]>,
        span: Option<Span>,
    },
    Import {
        module: ModuleId,
        /// The path as written, which surface conversion prints back
        path: Symbol,
        span: Option<Span>,
    },
    /// A constructor the expander names directly, such as the `%cons` of a list literal
    Constructor(Arc<ConstructorInfo>, Option<Span>),
}

impl Expression {
    pub fn span(&self) -> Option<&Span> {
        match self {
            Expression::Name(identifier) => identifier.span.as_ref(),
            Expression::Quote { span, .. } => span.as_ref(),
            Expression::Literal(_, span)
            | Expression::Apply { span, .. }
            | Expression::Lambda { span, .. }
            | Expression::Let { span, .. }
            | Expression::Record { span, .. }
            | Expression::Field { span, .. }
            | Expression::Update { span, .. }
            | Expression::Annotate { span, .. }
            | Expression::Import { span, .. }
            | Expression::Constructor(_, span) => span.as_ref(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Clause {
    pub patterns: Arc<[Pattern]>,
    pub guard: Option<Guard>,
    pub body: Expression,
    pub span: Option<Span>,
}

/// `(%when expression pattern)`: the clause applies when the expression's value matches.
#[derive(Clone, Debug)]
pub struct Guard {
    pub expression: Expression,
    pub pattern: Pattern,
}

/// A pattern as written.  A group is split into constructor applications by the resolver,
/// which knows each constructor's arity.
#[derive(Clone, Debug)]
pub enum Pattern {
    Name(Identifier),
    Wildcard(Option<Span>),
    Literal(Literal, Option<Span>),
    Group(Arc<[Pattern]>, Option<Span>),
    As(Identifier, Arc<Pattern>),
    Or(Arc<[Pattern]>, Option<Span>),
    Annotated(Arc<Pattern>, TypeSyntax),
    /// A constructor the expander names directly, such as the `%cons` of a list pattern
    Constructor(Arc<ConstructorInfo>, Arc<[Pattern]>, Option<Span>),
}

impl Pattern {
    pub fn span(&self) -> Option<&Span> {
        match self {
            Pattern::Name(identifier) | Pattern::As(identifier, _) => identifier.span.as_ref(),
            Pattern::Wildcard(span)
            | Pattern::Literal(_, span)
            | Pattern::Group(_, span)
            | Pattern::Or(_, span)
            | Pattern::Constructor(_, _, span) => span.as_ref(),
            Pattern::Annotated(pattern, _) => pattern.span(),
        }
    }
}

/// A type as written.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum TypeSyntax {
    Name(Identifier),
    Apply(Arc<TypeSyntax>, Arc<[TypeSyntax]>, Option<Span>),
    Record {
        fields: Arc<[(Identifier, TypeSyntax)]>,
        rest: Option<Identifier>,
        span: Option<Span>,
    },
}

impl TypeSyntax {
    pub fn span(&self) -> Option<&Span> {
        match self {
            TypeSyntax::Name(identifier) => identifier.span.as_ref(),
            TypeSyntax::Apply(_, _, span) | TypeSyntax::Record { span, .. } => span.as_ref(),
        }
    }
}

/// One binding line of a block.
#[derive(Clone, Debug)]
pub enum Fragment {
    Define {
        name: Identifier,
        value: Expression,
        span: Option<Span>,
    },
    Signature {
        name: Identifier,
        annotation: TypeSyntax,
        span: Option<Span>,
    },
    Data(Arc<DataDeclaration>),
    /// A fragment that is a step of its own and binds no value directly, such as `%open`, a
    /// fixity declaration or a syntax rule.  The expander has already applied its effect.
    /// `syntax` keeps the form as written and `notation` the notation in effect after the
    /// step, for surface conversion, and `module` the module that an `%open` opened.  `kernel`
    /// is the step as a kernel form that the kernel's starting scope reads as the same step,
    /// when the form as written names what only another scope binds, as an `%open` of a module
    /// that the prelude binds does; it is what `mlisp expand` prints.
    Step {
        form: Symbol,
        syntax: Syntax,
        kernel: Option<Syntax>,
        notation: Arc<NotationScope>,
        module: Option<ModuleId>,
        span: Option<Span>,
    },
    /// A name bound to an imported module, which binds no runtime value of its own
    Module {
        name: Identifier,
        path: Symbol,
        span: Option<Span>,
    },
}

impl Fragment {
    pub fn is_value(&self) -> bool {
        !matches!(self, Fragment::Step { .. })
    }

    pub fn span(&self) -> Option<&Span> {
        match self {
            Fragment::Define { span, .. }
            | Fragment::Signature { span, .. }
            | Fragment::Step { span, .. }
            | Fragment::Module { span, .. } => span.as_ref(),
            Fragment::Data(data) => data.span.as_ref(),
        }
    }
}

/// Prefix of the hidden name that a macro definition binds its function to
const MACRO_FUNCTION: &str = "%macro:";

/// The name of the hidden function that a macro definition binds, which runs the macro.  No
/// program can spell it, since a `%` name that the kernel does not bind cannot be defined.
pub fn macro_function_name(macro_name: &str) -> String {
    format!("{MACRO_FUNCTION}{macro_name}")
}

/// Whether a definition is the hidden function of a macro, which only the expander calls.
pub fn is_macro_function(name: &str) -> bool {
    name.starts_with(MACRO_FUNCTION)
}

/// The name of the macro whose hidden function a definition binds, if it binds one.
pub fn macro_of_function(name: &str) -> Option<&str> {
    name.strip_prefix(MACRO_FUNCTION)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DataDeclaration {
    pub id: TypeId,
    pub name: Identifier,
    pub parameters: Arc<[Identifier]>,
    pub constructors: Arc<[ConstructorDeclaration]>,
    pub span: Option<Span>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ConstructorDeclaration {
    pub info: Arc<ConstructorInfo>,
    pub name: Identifier,
    pub fields: Arc<[TypeSyntax]>,
}
