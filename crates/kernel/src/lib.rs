// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The kernel: its forms, primitives and types, the terms the expander produces, and the
//! binding tables that resolve names.

mod bindings;
mod forms;
mod print;
mod terms;

pub use bindings::{
    AliasDefinition, Binding, BindingTable, ConstructorId, ConstructorInfo, KERNEL_MODULE,
    MacroShape, ModuleId, Resolution, Target, TypeId, TypeTarget, VariableId, kernel_values,
};
pub use forms::{KernelConstructor, KernelForm, KernelType, Primitive};
pub use terms::{
    Clause, ConstructorDeclaration, DataDeclaration, Expression, Fragment, Guard, Identifier,
    Literal, Pattern, TypeSyntax, is_macro_function, macro_function_name, macro_of_function,
};
