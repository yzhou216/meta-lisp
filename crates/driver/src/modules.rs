// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Which modules are compiled, which are being compiled, and who waits for whom.  A thread that
//! imports a module another thread is compiling waits for it.  The waits and the nested
//! compilations form a graph, and a wait that would close a cycle in it is an import cycle.

use std::collections::HashMap;

use meta_lisp_kernel::ModuleId;

use crate::Compiled;

enum Slot {
    /// Being compiled, by the thread that is compiling `importer` when there is one
    Compiling {
        importer: Option<ModuleId>,
    },
    Done(Compiled),
}

pub(crate) enum Claim {
    Done(Compiled),
    /// The module, then every module after it that leads back to it
    Cycle(Vec<ModuleId>),
    /// The caller compiles the module
    Compile,
}

#[derive(Default)]
pub(crate) struct Modules {
    slots: HashMap<ModuleId, Slot>,
    /// The module each waiting compilation waits for
    waits: HashMap<ModuleId, ModuleId>,
}

impl Modules {
    pub(crate) fn done(&self, id: &ModuleId) -> Option<&Compiled> {
        match self.slots.get(id) {
            Some(Slot::Done(compiled)) => Some(compiled),
            _ => None,
        }
    }

    /// Modules that the compilation of `module` is blocked on: modules its thread is compiling
    /// for it, and the module it waits for.
    fn blocked_on(&self, module: &ModuleId) -> Vec<ModuleId> {
        self.slots
            .iter()
            .filter_map(|(id, slot)| match slot {
                Slot::Compiling {
                    importer: Some(importer),
                } if importer == module => Some(id.clone()),
                _ => None,
            })
            .chain(self.waits.get(module).cloned())
            .collect()
    }

    /// The path from `from` to `to` through modules blocked on each other, if there is one.
    fn path(&self, from: &ModuleId, to: &ModuleId, visited: &[ModuleId]) -> Option<Vec<ModuleId>> {
        if from == to {
            return Some(vec![from.clone()]);
        }
        if visited.contains(from) {
            return None;
        }
        let visited: Vec<ModuleId> = visited.iter().cloned().chain([from.clone()]).collect();
        self.blocked_on(from).iter().find_map(|next| {
            self.path(next, to, &visited).map(|rest| {
                std::iter::once(from.clone())
                    .chain(rest)
                    .collect::<Vec<_>>()
            })
        })
    }

    /// The cycle that `importer` waiting for `id` would close, if it would close one.
    fn cycle(&self, id: &ModuleId, importer: Option<&ModuleId>) -> Option<Vec<ModuleId>> {
        let importer = importer?;
        self.path(id, importer, &[])
            .map(|path| path.into_iter().chain([id.clone()]).collect())
    }

    /// Whether a request must wait: another thread is compiling the module, and waiting for it
    /// would not close a cycle.
    pub(crate) fn must_wait(&self, id: &ModuleId, importer: Option<&ModuleId>) -> bool {
        matches!(self.slots.get(id), Some(Slot::Compiling { .. }))
            && self.cycle(id, importer).is_none()
    }

    pub(crate) fn start_waiting(&mut self, waiter: &ModuleId, id: &ModuleId) {
        self.waits.insert(waiter.clone(), id.clone());
    }

    pub(crate) fn stop_waiting(&mut self, waiter: &ModuleId) {
        self.waits.remove(waiter);
    }

    /// What the caller does about a module it needs, once it need not wait.
    pub(crate) fn claim(&mut self, id: &ModuleId, importer: Option<&ModuleId>) -> Claim {
        match self.slots.get(id) {
            Some(Slot::Done(compiled)) => Claim::Done(compiled.clone()),
            Some(Slot::Compiling { .. }) => Claim::Cycle(
                self.cycle(id, importer)
                    .unwrap_or_else(|| vec![id.clone(), id.clone()]),
            ),
            None => {
                self.slots.insert(
                    id.clone(),
                    Slot::Compiling {
                        importer: importer.cloned(),
                    },
                );
                Claim::Compile
            }
        }
    }

    pub(crate) fn finish(&mut self, id: &ModuleId, compiled: Compiled) {
        self.slots.insert(id.clone(), Slot::Done(compiled));
    }
}
