// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! Which modules are compiled, which are being compiled, and who waits for whom.  A thread that
//! imports a module another thread is compiling waits for it.  The waits and the nested
//! compilations form a graph, and a wait that would close a cycle in it is an import cycle.

use std::collections::HashMap;

use meta_lisp_diagnostics::Span;
use meta_lisp_kernel::ModuleId;

use crate::Compiled;

enum Slot {
    /// Being compiled, by the thread that is compiling `importer` when there is one, for the
    /// import at `span`
    Compiling {
        importer: Option<ModuleId>,
        span: Option<Span>,
    },
    Done(Compiled),
}

/// One import of a cycle: the module that imports, and where it names the next module.
pub(crate) type Edge = (ModuleId, Option<Span>);

pub(crate) enum Claim {
    Done(Compiled),
    /// The imports of the cycle, starting with the module's own import of the next module
    Cycle(Vec<Edge>),
    /// The caller compiles the module
    Compile,
}

#[derive(Default)]
pub(crate) struct Modules {
    slots: HashMap<ModuleId, Slot>,
    /// The module each waiting compilation waits for, and the import it waits at
    waits: HashMap<ModuleId, Edge>,
}

impl Modules {
    pub(crate) fn done(&self, id: &ModuleId) -> Option<&Compiled> {
        match self.slots.get(id) {
            Some(Slot::Done(compiled)) => Some(compiled),
            _ => None,
        }
    }

    /// Modules that the compilation of `module` is blocked on, with the imports that block it:
    /// modules its thread is compiling for it, and the module it waits for.
    fn blocked_on(&self, module: &ModuleId) -> Vec<Edge> {
        self.slots
            .iter()
            .filter_map(|(id, slot)| match slot {
                Slot::Compiling {
                    importer: Some(importer),
                    span,
                } if importer == module => Some((id.clone(), span.clone())),
                _ => None,
            })
            .chain(self.waits.get(module).cloned())
            .collect()
    }

    /// The imports from `from` to `to` through modules blocked on each other, if they connect.
    fn path(&self, from: &ModuleId, to: &ModuleId, visited: &[ModuleId]) -> Option<Vec<Edge>> {
        if from == to {
            return Some(Vec::new());
        }
        if visited.contains(from) {
            return None;
        }
        let visited: Vec<ModuleId> = visited.iter().cloned().chain([from.clone()]).collect();
        self.blocked_on(from).iter().find_map(|(next, span)| {
            self.path(next, to, &visited).map(|rest| {
                std::iter::once((from.clone(), span.clone()))
                    .chain(rest)
                    .collect::<Vec<_>>()
            })
        })
    }

    /// The cycle that `importer` waiting for `id` at `span` would close, if it would close one.
    fn cycle(
        &self,
        id: &ModuleId,
        importer: Option<&ModuleId>,
        span: Option<&Span>,
    ) -> Option<Vec<Edge>> {
        let importer = importer?;
        self.path(id, importer, &[]).map(|path| {
            path.into_iter()
                .chain([(importer.clone(), span.cloned())])
                .collect()
        })
    }

    /// Whether a request must wait: another thread is compiling the module, and waiting for it
    /// would not close a cycle.
    pub(crate) fn must_wait(&self, id: &ModuleId, importer: Option<&ModuleId>) -> bool {
        matches!(self.slots.get(id), Some(Slot::Compiling { .. }))
            && self.cycle(id, importer, None).is_none()
    }

    pub(crate) fn start_waiting(&mut self, waiter: &ModuleId, id: &ModuleId, span: Option<&Span>) {
        self.waits
            .insert(waiter.clone(), (id.clone(), span.cloned()));
    }

    pub(crate) fn stop_waiting(&mut self, waiter: &ModuleId) {
        self.waits.remove(waiter);
    }

    /// What the caller does about a module it needs, for the import at `span`, once it need not
    /// wait.
    pub(crate) fn claim(
        &mut self,
        id: &ModuleId,
        importer: Option<&ModuleId>,
        span: Option<&Span>,
    ) -> Claim {
        match self.slots.get(id) {
            Some(Slot::Done(compiled)) => Claim::Done(compiled.clone()),
            Some(Slot::Compiling { .. }) => Claim::Cycle(
                self.cycle(id, importer, span)
                    .unwrap_or_else(|| vec![(id.clone(), span.cloned())]),
            ),
            None => {
                self.slots.insert(
                    id.clone(),
                    Slot::Compiling {
                        importer: importer.cloned(),
                        span: span.cloned(),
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
