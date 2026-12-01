// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Type inference: Hindley-Milner with let-polymorphism, records typed with rows, data types,
//! equality types in the style of Standard ML, and rigid signature variables, which allow
//! polymorphic recursion where a signature is written.  The language is pure, so every `let`
//! generalizes and there is no value restriction.

mod convert;
mod infer;
mod primitives;
mod state;
mod types;

use imbl::OrdMap;
use meta_lisp_diagnostics::Outcome;
use meta_lisp_kernel::Target;
use meta_lisp_resolver::ResolvedModule;
use meta_lisp_tree::Symbol;

pub use infer::Environment;
pub use types::{Constant, Row, Scheme, Type, TypeVariable};

use crate::{infer::Checker, primitives::primitive_scheme, state::State};

/// The types a module adds: its environment after its top-level groups, and the types of the
/// fields of its record.
#[derive(Clone, Debug)]
pub struct ModuleTypes {
    pub environment: Environment,
    pub record: OrdMap<Symbol, Scheme>,
}

/// The environment every module starts from: the kernel's constructors.
pub fn kernel_environment() -> Environment {
    Environment {
        constructors: primitives::kernel_constructors(),
        ..Environment::default()
    }
}

/// Checks a module's types against what earlier modules established.
pub fn check_module(
    module: &ResolvedModule,
    exports: &[(Symbol, Target)],
    environment: &Environment,
) -> Outcome<ModuleTypes> {
    let checker = Checker {
        bindings: &module.bindings,
    };
    let (environment, state) = module.groups.iter().try_fold(
        (environment.clone(), State::default()),
        |(environment, state), group| checker.group(group, &environment, 0, state),
    )?;
    let _ = checker.infer(&module.body, &environment, 0, state)?;
    let record = exports
        .iter()
        .filter_map(|(name, target)| {
            let scheme = match target {
                Target::Variable(id) => environment.values.get(id).cloned(),
                Target::Constructor(info) => environment.constructors.get(&info.id).cloned(),
                Target::Primitive(primitive) => Some(primitive_scheme(*primitive)),
                Target::ModuleField(module, field) => environment
                    .modules
                    .get(module)
                    .and_then(|fields| fields.get(field))
                    .cloned(),
                Target::Module(_)
                | Target::Form(_)
                | Target::PrimitiveRecord(_)
                | Target::Macro { .. }
                | Target::Hidden => None,
            };
            scheme.map(|scheme| (name.clone(), scheme))
        })
        .collect();
    Ok(ModuleTypes {
        environment,
        record,
    })
}
