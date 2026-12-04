// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The kernel's forms, primitives and types, and the names they are bound to in the prelude's
//! starting scope.

use serde::{Deserialize, Serialize};

/// A kernel form: a group whose head resolves to one of these is read by the expander.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum KernelForm {
    Lambda,
    Clause,
    When,
    Let,
    Define,
    Signature,
    Data,
    Open,
    Syntax,
    Fixity,
    Token,
    Alias,
    Hide,
    Macro,
    Mixfix,
    Record,
    Field,
    Update,
    Annotate,
    Quote,
    Unquote,
    Import,
    As,
    Or,
    /// A list literal, `(%list a b c)`, which reads as a chain of `%cons` ending in `%nil`
    List,
    Each,
}

impl KernelForm {
    pub const ALL: [KernelForm; 26] = [
        KernelForm::Lambda,
        KernelForm::Clause,
        KernelForm::When,
        KernelForm::Let,
        KernelForm::Define,
        KernelForm::Signature,
        KernelForm::Data,
        KernelForm::Open,
        KernelForm::Syntax,
        KernelForm::Fixity,
        KernelForm::Token,
        KernelForm::Alias,
        KernelForm::Hide,
        KernelForm::Macro,
        KernelForm::Mixfix,
        KernelForm::Record,
        KernelForm::Field,
        KernelForm::Update,
        KernelForm::Annotate,
        KernelForm::Quote,
        KernelForm::Unquote,
        KernelForm::Import,
        KernelForm::As,
        KernelForm::Or,
        KernelForm::List,
        KernelForm::Each,
    ];

    pub fn name(self) -> &'static str {
        match self {
            KernelForm::Lambda => "%lambda",
            KernelForm::Clause => "%clause",
            KernelForm::When => "%when",
            KernelForm::Let => "%let",
            KernelForm::Define => "%define",
            KernelForm::Signature => "%signature",
            KernelForm::Data => "%data",
            KernelForm::Open => "%open",
            KernelForm::Syntax => "%syntax",
            KernelForm::Fixity => "%fixity",
            KernelForm::Token => "%token",
            KernelForm::Alias => "%alias",
            KernelForm::Hide => "%hide",
            KernelForm::Macro => "%macro",
            KernelForm::Mixfix => "%mixfix",
            KernelForm::Record => "%record",
            KernelForm::Field => "%field",
            KernelForm::Update => "%update",
            KernelForm::Annotate => "%annotate",
            KernelForm::Quote => "%quote",
            KernelForm::Unquote => "%unquote",
            KernelForm::Import => "%import",
            KernelForm::As => "%as",
            KernelForm::Or => "%or",
            KernelForm::List => "%list",
            KernelForm::Each => "%each",
        }
    }

    /// Whether the form is a binding fragment, which can stand on a line of a block.
    pub fn is_fragment(self) -> bool {
        matches!(
            self,
            KernelForm::Define
                | KernelForm::Signature
                | KernelForm::Data
                | KernelForm::Open
                | KernelForm::Syntax
                | KernelForm::Fixity
                | KernelForm::Token
                | KernelForm::Alias
                | KernelForm::Hide
                | KernelForm::Macro
                | KernelForm::Mixfix
        )
    }

    /// Whether the fragment belongs to a recursive group, as opposed to being a step of its own.
    pub fn is_value_fragment(self) -> bool {
        matches!(
            self,
            KernelForm::Define | KernelForm::Signature | KernelForm::Data
        )
    }
}

/// A kernel type, bound in the type namespace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum KernelType {
    Integer,
    Float,
    String,
    List,
    Tree,
    Lazy,
    Arrow,
    Record,
}

impl KernelType {
    pub const ALL: [KernelType; 8] = [
        KernelType::Integer,
        KernelType::Float,
        KernelType::String,
        KernelType::List,
        KernelType::Tree,
        KernelType::Lazy,
        KernelType::Arrow,
        KernelType::Record,
    ];

    pub fn name(self) -> &'static str {
        match self {
            KernelType::Integer => "%integer",
            KernelType::Float => "%float",
            KernelType::String => "%string",
            KernelType::List => "%list",
            KernelType::Tree => "%tree",
            KernelType::Lazy => "%lazy",
            KernelType::Arrow => "%arrow",
            KernelType::Record => "%record",
        }
    }
}

/// A primitive function.  Primitives are ordinary values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Primitive {
    IntegerAdd,
    IntegerSubtract,
    IntegerMultiply,
    IntegerDivide,
    IntegerRemainder,
    IntegerToString,
    FloatAdd,
    FloatSubtract,
    FloatMultiply,
    FloatDivide,
    FloatSquareRoot,
    FloatFromInteger,
    FloatTruncate,
    FloatToString,
    StringAppend,
    StringLength,
    StringSlice,
    Equal,
    Compare,
    Show,
    Abort,
    /// `%introduce context tree`: the tree with the scopes of the context, a macro call's head
    Introduce,
    /// `%render tree`: the tree as standard-surface text
    Render,
    /// `%location tree`: `"path:line:column"` of where the tree starts in the source
    Location,
    /// `%isBound context name`: 1 when the name resolves at the macro call, 0 otherwise
    IsBound,
    /// `%isConstructor context name`: 1 when the name resolves to a constructor at the macro
    /// call, 0 otherwise
    IsConstructor,
    /// `%sameBinding context first second`: 1 when both names resolve to the same binding at
    /// the macro call, 0 otherwise
    SameBinding,
}

impl Primitive {
    pub const ALL: [Primitive; 27] = [
        Primitive::IntegerAdd,
        Primitive::IntegerSubtract,
        Primitive::IntegerMultiply,
        Primitive::IntegerDivide,
        Primitive::IntegerRemainder,
        Primitive::IntegerToString,
        Primitive::FloatAdd,
        Primitive::FloatSubtract,
        Primitive::FloatMultiply,
        Primitive::FloatDivide,
        Primitive::FloatSquareRoot,
        Primitive::FloatFromInteger,
        Primitive::FloatTruncate,
        Primitive::FloatToString,
        Primitive::StringAppend,
        Primitive::StringLength,
        Primitive::StringSlice,
        Primitive::Equal,
        Primitive::Compare,
        Primitive::Show,
        Primitive::Abort,
        Primitive::Introduce,
        Primitive::Render,
        Primitive::Location,
        Primitive::IsBound,
        Primitive::IsConstructor,
        Primitive::SameBinding,
    ];

    /// The record a primitive belongs to and its field name in it, if it belongs to one.
    pub fn record_field(self) -> Option<(KernelType, &'static str)> {
        match self {
            Primitive::IntegerAdd => Some((KernelType::Integer, "add")),
            Primitive::IntegerSubtract => Some((KernelType::Integer, "subtract")),
            Primitive::IntegerMultiply => Some((KernelType::Integer, "multiply")),
            Primitive::IntegerDivide => Some((KernelType::Integer, "divide")),
            Primitive::IntegerRemainder => Some((KernelType::Integer, "remainder")),
            Primitive::IntegerToString => Some((KernelType::Integer, "toString")),
            Primitive::FloatAdd => Some((KernelType::Float, "add")),
            Primitive::FloatSubtract => Some((KernelType::Float, "subtract")),
            Primitive::FloatMultiply => Some((KernelType::Float, "multiply")),
            Primitive::FloatDivide => Some((KernelType::Float, "divide")),
            Primitive::FloatSquareRoot => Some((KernelType::Float, "squareRoot")),
            Primitive::FloatFromInteger => Some((KernelType::Float, "fromInteger")),
            Primitive::FloatTruncate => Some((KernelType::Float, "truncate")),
            Primitive::FloatToString => Some((KernelType::Float, "toString")),
            Primitive::StringAppend => Some((KernelType::String, "append")),
            Primitive::StringLength => Some((KernelType::String, "length")),
            Primitive::StringSlice => Some((KernelType::String, "slice")),
            Primitive::Equal
            | Primitive::Compare
            | Primitive::Show
            | Primitive::Abort
            | Primitive::Introduce
            | Primitive::Render
            | Primitive::Location
            | Primitive::IsBound
            | Primitive::IsConstructor
            | Primitive::SameBinding => None,
        }
    }

    pub fn name(self) -> String {
        match (self.record_field(), self) {
            (Some((record, field)), _) => format!("{}.{field}", record.name()),
            (None, Primitive::Equal) => "%equal".to_owned(),
            (None, Primitive::Compare) => "%compare".to_owned(),
            (None, Primitive::Show) => "%show".to_owned(),
            (None, Primitive::Introduce) => "%introduce".to_owned(),
            (None, Primitive::Render) => "%render".to_owned(),
            (None, Primitive::Location) => "%location".to_owned(),
            (None, Primitive::IsBound) => "%isBound".to_owned(),
            (None, Primitive::IsConstructor) => "%isConstructor".to_owned(),
            (None, Primitive::SameBinding) => "%sameBinding".to_owned(),
            (None, _) => "%abort".to_owned(),
        }
    }

    pub fn arity(self) -> usize {
        match self {
            Primitive::IntegerToString
            | Primitive::FloatSquareRoot
            | Primitive::FloatFromInteger
            | Primitive::FloatTruncate
            | Primitive::FloatToString
            | Primitive::StringLength
            | Primitive::Show
            | Primitive::Abort
            | Primitive::Render
            | Primitive::Location => 1,
            Primitive::StringSlice | Primitive::SameBinding => 3,
            _ => 2,
        }
    }

    /// The primitives in a kernel record, such as the record `%integer`.
    pub fn of_record(record: KernelType) -> impl Iterator<Item = (Primitive, &'static str)> {
        Primitive::ALL.into_iter().filter_map(move |primitive| {
            primitive
                .record_field()
                .filter(|(owner, _)| *owner == record)
                .map(|(_, field)| (primitive, field))
        })
    }
}

/// Constructors that the kernel owns, for lists and syntax trees.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum KernelConstructor {
    Nil,
    Cons,
    Name,
    IntegerLiteral,
    FloatLiteral,
    TextLiteral,
    Group,
}

impl KernelConstructor {
    pub const ALL: [KernelConstructor; 7] = [
        KernelConstructor::Nil,
        KernelConstructor::Cons,
        KernelConstructor::Name,
        KernelConstructor::IntegerLiteral,
        KernelConstructor::FloatLiteral,
        KernelConstructor::TextLiteral,
        KernelConstructor::Group,
    ];

    pub fn name(self) -> &'static str {
        match self {
            KernelConstructor::Nil => "%nil",
            KernelConstructor::Cons => "%cons",
            KernelConstructor::Name => "%name",
            KernelConstructor::IntegerLiteral => "%integerLiteral",
            KernelConstructor::FloatLiteral => "%floatLiteral",
            KernelConstructor::TextLiteral => "%textLiteral",
            KernelConstructor::Group => "%group",
        }
    }

    pub fn owner(self) -> KernelType {
        match self {
            KernelConstructor::Nil | KernelConstructor::Cons => KernelType::List,
            _ => KernelType::Tree,
        }
    }

    pub fn arity(self) -> usize {
        match self {
            KernelConstructor::Nil => 0,
            KernelConstructor::Cons => 2,
            _ => 1,
        }
    }

    /// Position among the constructors of its type, which orders values in `%compare`.
    pub fn index(self) -> usize {
        match self {
            KernelConstructor::Nil | KernelConstructor::Name => 0,
            KernelConstructor::Cons | KernelConstructor::IntegerLiteral => 1,
            KernelConstructor::FloatLiteral => 2,
            KernelConstructor::TextLiteral => 3,
            KernelConstructor::Group => 4,
        }
    }
}
