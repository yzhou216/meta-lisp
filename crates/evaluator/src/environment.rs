// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Environments, which bind the variables in scope, and the instances of recursive groups.
//!
//! A recursive group's functions call each other, so the environment that a member's body runs
//! in holds every member of the group.  Building that environment at each call would take time
//! in proportion to the size of the group, and keeping one built environment in the instance
//! would make the instance hold itself, which reference counting never frees.  An instance
//! therefore binds each of its definitions to a place, the definition's position in the group,
//! once, in an environment it keeps.  The environment of a call shares those bindings and adds
//! only the instance itself, under the group's key, so that a place is looked up through the
//! instance whenever a variable bound to it is used.  The instance holds its surroundings and
//! the places, and never an environment that holds the instance, so the heap stays as acyclic
//! as the design's section on memory requires.

use std::{
    fmt,
    sync::{Arc, OnceLock},
};

use imbl::HashMap;
use meta_lisp_kernel::VariableId;
use meta_lisp_resolver::Lambda;

use crate::value::{Function, Part, Value, release};

/// What an environment binds a variable to.
#[derive(Clone)]
enum Slot {
    Value(Value),
    /// The function at this position of the recursive group with this key
    Function {
        group: VariableId,
        index: usize,
    },
    /// The value at this position of the recursive group with this key, once it is computed
    GroupValue {
        group: VariableId,
        index: usize,
    },
}

/// An instance of a recursive group as one environment sees it: the instance and how many of
/// its values were computed when the environment was made.  A function of the group sees the
/// values computed before it was called, and later values are hidden from it even when they
/// are computed while it still runs.
#[derive(Clone)]
struct Seen {
    instance: Arc<GroupInstance>,
    computed: usize,
}

/// The values of the variables in scope.  The instances of the recursive groups whose places
/// the environment binds are kept by the key of each group, which the places name.
#[derive(Clone, Default)]
pub struct Environment {
    slots: HashMap<VariableId, Slot>,
    groups: HashMap<VariableId, Seen>,
}

impl Environment {
    pub fn new() -> Self {
        Self::default()
    }

    /// The environment that binds one variable.
    pub fn unit(id: VariableId, value: Value) -> Self {
        Self::new().update(id, value)
    }

    /// The value a variable is bound to, or `None` when the variable is unbound or bound to a
    /// value of a recursive group that was not yet computed when the environment was made.
    pub fn get(&self, id: &VariableId) -> Option<Value> {
        match self.slots.get(id)? {
            Slot::Value(value) => Some(value.clone()),
            Slot::Function { group, index } => self.groups.get(group).map(|seen| {
                Value::Function(Arc::new(Function::Member {
                    group: seen.instance.clone(),
                    index: *index,
                }))
            }),
            Slot::GroupValue { group, index } => self
                .groups
                .get(group)
                .filter(|seen| *index < seen.computed)
                .and_then(|seen| seen.instance.values[*index].1.get().cloned()),
        }
    }

    /// The environment with a variable bound to a value.
    pub fn update(&self, id: VariableId, value: Value) -> Self {
        Self {
            slots: self.slots.update(id, Slot::Value(value)),
            groups: self.groups.clone(),
        }
    }

    /// Both environments' bindings, with this one's where both bind a variable.
    pub fn union(self, other: Self) -> Self {
        Self {
            slots: self.slots.union(other.slots),
            groups: self.groups.union(other.groups),
        }
    }
}

/// An environment prints as its variables and their values.
impl fmt::Debug for Environment {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_map()
            .entries(self.slots.keys().map(|id| (id, self.get(id))))
            .finish()
    }
}

/// One evaluation of a recursive group.
pub struct GroupInstance {
    /// The variable that names the instance in the environments made from it, its first
    /// definition's, or `None` for a group that defines nothing
    key: Option<VariableId>,
    /// The group's surroundings, with each of its functions and values bound to its place
    places: Environment,
    pub functions: Arc<[(VariableId, Arc<Lambda>)]>,
    /// The group's values, which are computed in this order, so those computed at any moment
    /// come before those that are not
    pub values: Arc<[(VariableId, OnceLock<Value>)]>,
}

/// A group's surroundings can hold the group evaluated before it, as a thunk's can.
impl Drop for GroupInstance {
    fn drop(&mut self) {
        release([Part::Environment(std::mem::take(&mut self.places))]);
    }
}

impl GroupInstance {
    /// The instance of a group with these functions and values, none computed yet, in these
    /// surroundings.
    pub fn new(
        surroundings: Environment,
        functions: Arc<[(VariableId, Arc<Lambda>)]>,
        values: Arc<[(VariableId, OnceLock<Value>)]>,
    ) -> Arc<Self> {
        let key = functions
            .iter()
            .map(|(id, _)| *id)
            .chain(values.iter().map(|(id, _)| *id))
            .next();
        let places = key.map_or(surroundings.clone(), |group| {
            let functions = functions
                .iter()
                .enumerate()
                .map(|(index, (id, _))| (*id, Slot::Function { group, index }));
            let values = values
                .iter()
                .enumerate()
                .map(|(index, (id, _))| (*id, Slot::GroupValue { group, index }));
            Environment {
                slots: functions
                    .chain(values)
                    .fold(surroundings.slots.clone(), |slots, (id, slot)| {
                        slots.update(id, slot)
                    }),
                groups: surroundings.groups.clone(),
            }
        });
        Arc::new(Self {
            key,
            places,
            functions,
            values,
        })
    }

    /// The environment a member's body runs in: the group's surroundings, its functions, and
    /// whichever of its values are already computed.  It shares the bindings of every other
    /// call's environment and adds only the instance, so making it takes the same time
    /// whatever the size of the group.
    pub fn environment(self: &Arc<Self>) -> Environment {
        match self.key {
            None => self.places.clone(),
            Some(key) => Environment {
                slots: self.places.slots.clone(),
                groups: self.places.groups.update(
                    key,
                    Seen {
                        instance: self.clone(),
                        computed: self
                            .values
                            .partition_point(|(_, slot)| slot.get().is_some()),
                    },
                ),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Functions in the large group, far more than any call should touch.
    const FUNCTIONS: u64 = 10_000;

    fn lambda() -> Arc<Lambda> {
        Arc::new(Lambda {
            arity: 1,
            clauses: Arc::from([]),
            span: None,
        })
    }

    /// An instance of a group with `functions` functions and two values, numbered after them.
    fn group(functions: u64) -> Arc<GroupInstance> {
        GroupInstance::new(
            Environment::unit(VariableId(u64::MAX), Value::Float(0.0)),
            (0..functions)
                .map(|id| (VariableId(id), lambda()))
                .collect(),
            (functions..functions + 2)
                .map(|id| (VariableId(id), OnceLock::new()))
                .collect(),
        )
    }

    fn member_index(value: Option<Value>) -> Option<usize> {
        match value {
            Some(Value::Function(function)) => match &*function {
                Function::Member { index, .. } => Some(*index),
                _ => None,
            },
            _ => None,
        }
    }

    #[test]
    fn every_call_of_a_group_shares_one_set_of_bindings() {
        let instance = group(FUNCTIONS);
        let first = instance.environment();
        let second = instance.environment();
        assert!(first.slots.ptr_eq(&instance.places.slots));
        assert!(second.slots.ptr_eq(&first.slots));
        assert_eq!(first.slots.len(), FUNCTIONS as usize + 3);
        assert_eq!(member_index(first.get(&VariableId(0))), Some(0));
        assert_eq!(
            member_index(first.get(&VariableId(FUNCTIONS - 1))),
            Some(FUNCTIONS as usize - 1)
        );
        assert!(matches!(
            first.get(&VariableId(u64::MAX)),
            Some(Value::Float(_))
        ));
    }

    #[test]
    fn a_call_sees_the_values_computed_before_it() {
        let instance = group(2);
        let value = |environment: &Environment, id| {
            environment
                .get(&VariableId(id))
                .map(|value| value.to_string())
        };
        let before = instance.environment();
        let _ = instance.values[0].1.set(Value::Float(1.0));
        let between = instance.environment();
        let _ = instance.values[1].1.set(Value::Float(2.0));
        let after = instance.environment();
        assert_eq!((value(&before, 2), value(&before, 3)), (None, None));
        assert_eq!(
            (value(&between, 2), value(&between, 3)),
            (Some("1.0".to_owned()), None)
        );
        assert_eq!(
            (value(&after, 2), value(&after, 3)),
            (Some("1.0".to_owned()), Some("2.0".to_owned()))
        );
    }

    #[test]
    fn a_group_is_freed_once_nothing_outside_it_holds_it() {
        let instance = group(3);
        let freed = Arc::downgrade(&instance);
        let member = instance.environment().get(&VariableId(1));
        drop(instance);
        assert!(freed.upgrade().is_some(), "a member holds its group");
        drop(member);
        assert!(freed.upgrade().is_none(), "the group holds itself");
    }
}
