// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Type inference: Hindley-Milner with let-polymorphism, records typed with rows, data types,
//! equality types in the style of Standard ML, and rigid signature variables, which allow
//! polymorphic recursion where a signature is written.  The language is pure, so every `let`
//! generalizes and there is no value restriction.

mod certificate;
mod convert;
mod elaboration;
mod infer;
mod primitives;
mod state;
mod types;

use imbl::OrdMap;
use meta_lisp_diagnostics::Outcome;
use meta_lisp_kernel::Target;
use meta_lisp_resolver::ResolvedModule;
use meta_lisp_tree::Symbol;

pub use elaboration::Elaboration;
pub use infer::Environment;
pub use types::{Constant, Row, Scheme, Type, TypeVariable};

use crate::{infer::Checker, primitives::primitive_scheme, state::State};

/// The types a module adds: its environment after its top-level groups, the types of the
/// fields of its record, and its elaboration, which `mlisp expand --typed` prints.
#[derive(Clone, Debug)]
pub struct ModuleTypes {
    pub environment: Environment,
    pub record: OrdMap<Symbol, Scheme>,
    pub elaboration: Elaboration,
}

/// The environment every module starts from: the kernel's constructors.
pub fn kernel_environment() -> Environment {
    Environment {
        constructors: primitives::kernel_constructors(),
        ..Environment::default()
    }
}

/// Checks a module's types against what earlier modules established.  Besides the types, it
/// gives the module's terms with the delays and forces that `Lazy` types call for, which the
/// evaluator runs and lowering reads: an argument passed to a lazy parameter or field is
/// delayed, and a lazy value used anywhere else is forced.
pub fn check_module(
    module: &ResolvedModule,
    exports: &[(Symbol, Target)],
    environment: &Environment,
) -> Outcome<(ModuleTypes, ResolvedModule)> {
    let checker = Checker {
        bindings: &module.bindings,
    };
    let (inner, groups, elaborated_groups, state) = module.groups.iter().try_fold(
        (
            environment.clone(),
            Vec::new(),
            Vec::new(),
            State::default(),
        ),
        |(inner, groups, elaborated_groups, state), group| {
            let (inner, typed, elaborated, state) = checker.group(group, &inner, 0, state)?;
            // Pushed in place, since a module whose steps split it into many groups would
            // otherwise copy both lists at each group
            let (mut groups, mut elaborated_groups): (Vec<_>, Vec<_>) = (groups, elaborated_groups);
            groups.push(typed);
            elaborated_groups.push(elaborated);
            Ok::<_, Box<meta_lisp_diagnostics::Diagnostic>>((
                inner,
                groups,
                elaborated_groups,
                state,
            ))
        },
    )?;
    let (_, body, elaborated_body, state) = checker.infer(&module.body, &inner, 0, state)?;
    let elaborated = ResolvedModule {
        groups: elaborated_groups.into(),
        body: elaborated_body,
        ..module.clone()
    };
    let elaboration = Elaboration {
        groups: groups.into(),
        body: body.into(),
        state,
        environment: environment.clone(),
    };
    let environment = inner;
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
    Ok((
        ModuleTypes {
            environment,
            record,
            elaboration,
        },
        elaborated,
    ))
}
