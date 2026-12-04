// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Binding tables.  A binding records the scopes of the identifier that introduced it, and a
//! reference resolves to the binding whose scopes are the largest subset of its own scopes, as
//! in the sets-of-scopes model.  Tables are persistent values and hold every module's bindings
//! side by side, because templates from one module refer to that module's names wherever they
//! are expanded.

use std::sync::Arc;

use imbl::{HashMap, Vector};
use meta_lisp_diagnostics::Span;
use meta_lisp_tree::{ScopeSet, Symbol};
use serde::{Deserialize, Serialize};

use crate::{
    forms::{KernelConstructor, KernelForm, KernelType, Primitive},
    terms::{Identifier, TypeSyntax},
};

/// A module, named by the canonical path the driver gives it.
pub type ModuleId = Symbol;

/// The module that `import "kernel"` returns, which holds every kernel name.
pub const KERNEL_MODULE: &str = "kernel";

/// The kernel's names in the value namespace, with what each refers to: the forms, the
/// primitives, the records of primitives such as `%integer`, and the constructors.
pub fn kernel_values() -> Vec<(Symbol, Target)> {
    let forms = KernelForm::ALL
        .into_iter()
        .map(|form| (Symbol::from(form.name()), Target::Form(form)));
    let primitives = Primitive::ALL
        .into_iter()
        .map(|primitive| (Symbol::from(primitive.name()), Target::Primitive(primitive)));
    let records = [KernelType::Integer, KernelType::Float, KernelType::String]
        .into_iter()
        .map(|record| (Symbol::from(record.name()), Target::PrimitiveRecord(record)));
    let constructors = KernelConstructor::ALL.into_iter().map(|constructor| {
        (
            Symbol::from(constructor.name()),
            Target::Constructor(Arc::new(ConstructorInfo::kernel(constructor))),
        )
    });
    forms
        .chain(primitives)
        .chain(records)
        .chain(constructors)
        .collect()
}

/// A variable, named by a hash of the place that binds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct VariableId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum TypeId {
    Kernel(KernelType),
    Declared(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ConstructorId {
    Kernel(KernelConstructor),
    Declared(u64),
}

/// What a constructor needs wherever it is used: its arity and its place in its type.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ConstructorInfo {
    pub id: ConstructorId,
    pub name: Symbol,
    pub arity: usize,
    /// Position among the constructors of its type, which orders values in `%compare`
    pub index: usize,
    pub data: TypeId,
}

impl ConstructorInfo {
    pub fn kernel(constructor: KernelConstructor) -> Self {
        Self {
            id: ConstructorId::Kernel(constructor),
            name: Symbol::from(constructor.name()),
            arity: constructor.arity(),
            index: constructor.index(),
            data: TypeId::Kernel(constructor.owner()),
        }
    }
}

/// What a name in the value namespace refers to.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Target {
    Form(KernelForm),
    Primitive(Primitive),
    /// `%integer`, `%float` or `%string` read as the record of their primitives
    PrimitiveRecord(KernelType),
    Variable(VariableId),
    Constructor(Arc<ConstructorInfo>),
    /// A name bound to a module known at compile time, such as an import
    Module(ModuleId),
    /// A field of a module's record, which `open` binds
    ModuleField(ModuleId, Symbol),
    /// A procedural macro: the function, defined at the top level of a compiled module, that
    /// expands a call, and the arguments it takes
    Macro {
        module: ModuleId,
        function: VariableId,
        shape: MacroShape,
    },
    Hidden,
}

/// The parameters of a macro, as its definition's annotations give them: an optional
/// `Context` first, a number of `Syntax` parameters, and an optional `List Syntax` last that
/// receives the remaining arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MacroShape {
    pub context: bool,
    pub fixed: usize,
    pub rest: bool,
}

/// A type alias with its parameters.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct AliasDefinition {
    pub parameters: Arc<[Identifier]>,
    pub aliased: TypeSyntax,
}

/// What a name in the type namespace refers to.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum TypeTarget {
    Kernel(KernelType),
    Data(TypeId),
    Alias(Arc<AliasDefinition>),
    /// A type parameter of a data declaration or alias, named by its binder
    Parameter(VariableId),
    Hidden,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Binding<T> {
    pub scopes: ScopeSet,
    pub target: T,
    pub span: Option<Span>,
}

/// The outcome of resolving a name.
#[derive(Debug)]
pub enum Resolution<'table, T> {
    Found(&'table Binding<T>),
    Unbound,
    Ambiguous(Vec<&'table Binding<T>>),
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct BindingTable {
    #[serde(with = "meta_lisp_tree::serialization::sorted_map")]
    values: HashMap<Symbol, Vector<Binding<Target>>>,
    #[serde(with = "meta_lisp_tree::serialization::sorted_map")]
    types: HashMap<Symbol, Vector<Binding<TypeTarget>>>,
}

impl BindingTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn bind(&self, name: &Symbol, binding: Binding<Target>) -> Self {
        Self {
            values: bind_in(&self.values, name, binding),
            types: self.types.clone(),
        }
    }

    pub fn bind_type(&self, name: &Symbol, binding: Binding<TypeTarget>) -> Self {
        Self {
            values: self.values.clone(),
            types: bind_in(&self.types, name, binding),
        }
    }

    /// Both tables' bindings.
    pub fn union(&self, other: &BindingTable) -> Self {
        Self {
            values: union_of(&self.values, &other.values),
            types: union_of(&self.types, &other.types),
        }
    }

    pub fn resolve(&self, identifier: &Identifier) -> Resolution<'_, Target> {
        resolve_in(&self.values, identifier)
    }

    pub fn resolve_type(&self, identifier: &Identifier) -> Resolution<'_, TypeTarget> {
        resolve_in(&self.types, identifier)
    }

    /// The binding of the unique mixfix name whose first part is the identifier's name, as an
    /// unbound `*` means `_*_` and an unbound `if` means `if_then_else_`.  This is how the
    /// Lisp surface, which writes operators in prefix position, reaches them.
    pub fn resolve_by_first_part(&self, identifier: &Identifier) -> Resolution<'_, Target> {
        first_part_in(&self.values, identifier)
    }

    pub fn resolve_type_by_first_part(
        &self,
        identifier: &Identifier,
    ) -> Resolution<'_, TypeTarget> {
        first_part_in(&self.types, identifier)
    }

    /// Every binding of a value name, in any scope.
    pub fn value_bindings(&self, name: &Symbol) -> impl Iterator<Item = &Binding<Target>> {
        self.values
            .get(name)
            .into_iter()
            .flat_map(|bindings| bindings.iter())
    }

    /// Every name with a value binding, for diagnostics that suggest one.
    pub fn value_names(&self) -> impl Iterator<Item = &Symbol> {
        self.values.keys()
    }

    /// Every name with a type binding.
    pub fn type_names(&self) -> impl Iterator<Item = &Symbol> {
        self.types.keys()
    }
}

fn bind_in<T: Clone>(
    table: &HashMap<Symbol, Vector<Binding<T>>>,
    name: &Symbol,
    binding: Binding<T>,
) -> HashMap<Symbol, Vector<Binding<T>>> {
    let existing = table.get(name).cloned().unwrap_or_default();
    table.update(name.clone(), existing + Vector::unit(binding))
}

fn union_of<T: Clone>(
    first: &HashMap<Symbol, Vector<Binding<T>>>,
    second: &HashMap<Symbol, Vector<Binding<T>>>,
) -> HashMap<Symbol, Vector<Binding<T>>> {
    second
        .iter()
        .fold(first.clone(), |table, (name, bindings)| {
            let existing = table.get(name).cloned().unwrap_or_default();
            table.update(name.clone(), existing + bindings.clone())
        })
}

fn first_part_in<'table, T>(
    table: &'table HashMap<Symbol, Vector<Binding<T>>>,
    identifier: &Identifier,
) -> Resolution<'table, T> {
    let candidates: Vec<&Binding<T>> = table
        .keys()
        .filter(|name| {
            meta_lisp_tree::mixfix_elements(name).is_some_and(|elements| {
                elements.iter().find_map(|element| match element {
                    meta_lisp_tree::MixfixElement::Part(part) => Some(part.clone()),
                    meta_lisp_tree::MixfixElement::Hole => None,
                }) == Some(identifier.name.clone())
            })
        })
        .filter_map(|name| {
            match resolve_in(
                table,
                &Identifier::new(
                    name.clone(),
                    identifier.scopes.clone(),
                    identifier.span.clone(),
                ),
            ) {
                Resolution::Found(binding) => Some(binding),
                _ => None,
            }
        })
        .collect();
    match candidates.as_slice() {
        [] => Resolution::Unbound,
        [only] => Resolution::Found(only),
        _ => Resolution::Ambiguous(candidates),
    }
}

/// The binding whose scopes are the largest subset of the identifier's scopes.  Among
/// bindings with exactly the same scopes, the one bound last wins, which is how a later step of
/// a block shadows an earlier one that ended up with the same scopes.
fn resolve_in<'table, T>(
    table: &'table HashMap<Symbol, Vector<Binding<T>>>,
    identifier: &Identifier,
) -> Resolution<'table, T> {
    let candidates: Vec<&Binding<T>> = table
        .get(&identifier.name)
        .into_iter()
        .flat_map(|bindings| bindings.iter())
        .filter(|binding| binding.scopes.is_subset_of(&identifier.scopes))
        .collect();
    let largest = candidates.iter().map(|binding| binding.scopes.len()).max();
    let best: Vec<&Binding<T>> = candidates
        .into_iter()
        .filter(|binding| Some(binding.scopes.len()) == largest)
        .collect();
    match best.as_slice() {
        [] => Resolution::Unbound,
        [only] => Resolution::Found(only),
        [.., last] if best.iter().all(|binding| binding.scopes == last.scopes) => {
            Resolution::Found(last)
        }
        _ => Resolution::Ambiguous(best),
    }
}

#[cfg(test)]
mod tests {
    use meta_lisp_tree::Scope;

    use super::*;

    fn binding(scopes: ScopeSet, id: u64) -> Binding<Target> {
        Binding {
            scopes,
            target: Target::Variable(VariableId(id)),
            span: None,
        }
    }

    #[test]
    fn the_largest_subset_wins() {
        let module = Scope::named("module");
        let inner = Scope::named("inner");
        let other = Scope::named("other");
        let name = Symbol::from("x");
        let table = BindingTable::new()
            .bind(&name, binding(ScopeSet::of(module), 1))
            .bind(&name, binding(ScopeSet::of(module).with(inner), 2))
            .bind(&name, binding(ScopeSet::of(module).with(other), 3));
        let resolve = |scopes: ScopeSet| match table.resolve(&Identifier::new("x", scopes, None)) {
            Resolution::Found(found) => Some(found.target.clone()),
            _ => None,
        };
        assert_eq!(
            resolve(ScopeSet::of(module)),
            Some(Target::Variable(VariableId(1)))
        );
        assert_eq!(
            resolve(ScopeSet::of(module).with(inner)),
            Some(Target::Variable(VariableId(2)))
        );
        assert_eq!(resolve(ScopeSet::empty()), None);
        assert!(matches!(
            table.resolve(&Identifier::new(
                "x",
                ScopeSet::of(module).with(inner).with(other),
                None
            )),
            Resolution::Ambiguous(_)
        ));
    }
}
