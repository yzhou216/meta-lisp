// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The types of the kernel's primitives and constructors.

use imbl::HashMap;
use meta_lisp_kernel::{ConstructorId, KernelConstructor, KernelType, Primitive};
use meta_lisp_tree::Symbol;

use crate::types::{Scheme, Type, TypeVariable};

/// The variable a primitive's scheme quantifies.  It only ever appears inside the scheme,
/// which instantiation replaces.
const QUANTIFIED: TypeVariable = TypeVariable(u32::MAX);

fn monomorphic(parameters: Vec<Type>, result: Type) -> Scheme {
    Scheme::monomorphic(Type::function(parameters, result))
}

fn polymorphic(admits_equality: bool, body: impl FnOnce(Type) -> Type) -> Scheme {
    Scheme {
        quantified: [(QUANTIFIED, admits_equality)].into(),
        body: body(Type::Variable(QUANTIFIED)),
    }
}

pub(crate) fn primitive_scheme(primitive: Primitive) -> Scheme {
    let integer = Type::integer;
    let float = Type::float;
    let string = Type::string;
    match primitive {
        Primitive::IntegerAdd
        | Primitive::IntegerSubtract
        | Primitive::IntegerMultiply
        | Primitive::IntegerDivide
        | Primitive::IntegerRemainder => monomorphic(vec![integer(), integer()], integer()),
        Primitive::IntegerToString => monomorphic(vec![integer()], string()),
        Primitive::FloatAdd
        | Primitive::FloatSubtract
        | Primitive::FloatMultiply
        | Primitive::FloatDivide => monomorphic(vec![float(), float()], float()),
        Primitive::FloatSquareRoot => monomorphic(vec![float()], float()),
        Primitive::FloatFromInteger => monomorphic(vec![integer()], float()),
        Primitive::FloatTruncate => monomorphic(vec![float()], integer()),
        Primitive::FloatToString => monomorphic(vec![float()], string()),
        Primitive::StringAppend => monomorphic(vec![string(), string()], string()),
        Primitive::StringLength => monomorphic(vec![string()], integer()),
        Primitive::StringSlice => monomorphic(vec![string(), integer(), integer()], string()),
        Primitive::Equal | Primitive::Compare => {
            polymorphic(true, |a| Type::function([a.clone(), a], integer()))
        }
        Primitive::Show => polymorphic(true, |a| Type::arrow(a, string())),
        Primitive::Abort => polymorphic(false, |a| Type::arrow(string(), a)),
        Primitive::Introduce => monomorphic(vec![Type::tree(), Type::tree()], Type::tree()),
        Primitive::Render => monomorphic(vec![Type::tree()], string()),
    }
}

/// The fields of `%integer`, `%float` or `%string` and their types.
pub(crate) fn record_of_primitives(record: KernelType) -> Vec<(Symbol, Scheme)> {
    Primitive::of_record(record)
        .map(|(primitive, field)| (Symbol::from(field), primitive_scheme(primitive)))
        .collect()
}

/// The types of the kernel's list and syntax tree constructors.
pub(crate) fn kernel_constructors() -> HashMap<ConstructorId, Scheme> {
    KernelConstructor::ALL
        .into_iter()
        .map(|constructor| {
            let scheme = match constructor {
                KernelConstructor::Nil => polymorphic(false, Type::list),
                KernelConstructor::Cons => polymorphic(false, |a| {
                    Type::function([a.clone(), Type::list(a.clone())], Type::list(a))
                }),
                KernelConstructor::Name | KernelConstructor::TextLiteral => {
                    monomorphic(vec![Type::string()], Type::tree())
                }
                KernelConstructor::IntegerLiteral => {
                    monomorphic(vec![Type::integer()], Type::tree())
                }
                KernelConstructor::FloatLiteral => monomorphic(vec![Type::float()], Type::tree()),
                KernelConstructor::Group => {
                    monomorphic(vec![Type::list(Type::tree())], Type::tree())
                }
            };
            (ConstructorId::Kernel(constructor), scheme)
        })
        .collect()
}
