// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The dependencies between the definitions of a recursive group, and the order its values are
//! computed in.  A definition depends on every definition of its group that it refers to,
//! inside lambdas too.  Functions may depend on each other in cycles, since calling one only
//! needs the others to exist.  A value is computed once, before anything after it can use it,
//! so a value that depends on itself, directly or through other definitions, has no value: the
//! error `recursive-value`.  Every other value is computed after each value it can reach,
//! through the group's functions as well as directly, so that no function that the computation
//! of a value calls can read a value of the group that is not computed yet.

use std::collections::{BTreeMap, BTreeSet, VecDeque, btree_map::Entry};

use meta_lisp_diagnostics::{Diagnostic, Outcome};
use meta_lisp_kernel::VariableId;
use meta_lisp_tree::Symbol;

use crate::terms::{Definition, Term};

/// Orders a group's values so that each comes after every value it can reach.  Each round
/// computes the first value, in the order of the group, whose needs are all computed, where a
/// value needs the values it refers to and those that the group's functions it refers to can
/// reach in turn.  A value that can reach itself is an error that names the cycle.
pub(crate) fn value_order(
    functions: &[Definition],
    values: Vec<Definition>,
) -> Outcome<Vec<Definition>> {
    let definitions: Vec<&Definition> = functions.iter().chain(&values).collect();
    let positions: BTreeMap<VariableId, usize> = definitions
        .iter()
        .enumerate()
        .map(|(position, definition)| (definition.id, position))
        .collect();
    let successors: Vec<Vec<usize>> = definitions
        .iter()
        .map(|definition| {
            references(&definition.value)
                .into_iter()
                .filter_map(|id| positions.get(&id).copied())
                .collect::<BTreeSet<usize>>()
                .into_iter()
                .collect()
        })
        .collect();
    let first_value = functions.len();
    let components = strongly_connected(&successors);
    let component_of = components.iter().enumerate().fold(
        vec![0; definitions.len()],
        |mut component_of, (component, members)| {
            members
                .iter()
                .for_each(|member| component_of[*member] = component);
            component_of
        },
    );
    let cyclic =
        |node: usize| components[component_of[node]].len() > 1 || successors[node].contains(&node);
    if let Some(stuck) = (first_value..definitions.len()).find(|node| cyclic(*node)) {
        return Err(recursive_value(&definitions, &successors, stuck));
    }
    // The values that each component's definitions can reach through the group's functions,
    // by their positions among the values, found for each component after the components it
    // refers to.  No value is in a cycle now, so a value is never in the component of a
    // definition that refers to it.
    let component_needs: Vec<BTreeSet<usize>> = components
        .iter()
        .enumerate()
        .map(|(component, members)| {
            members
                .iter()
                .flat_map(|member| successors[*member].iter().map(|next| component_of[*next]))
                .filter(|other| *other != component)
                .collect()
        })
        .collect();
    let reached = placement_order(&component_needs).into_iter().fold(
        vec![BTreeSet::new(); components.len()],
        |mut reached: Vec<BTreeSet<usize>>, component| {
            let found = components[component]
                .iter()
                .flat_map(|member| successors[*member].iter().copied())
                .filter(|next| component_of[*next] != component)
                .flat_map(|next| {
                    if next >= first_value {
                        BTreeSet::from([next - first_value])
                    } else {
                        reached[component_of[next]].clone()
                    }
                })
                .collect();
            reached[component] = found;
            reached
        },
    );
    let needs: Vec<BTreeSet<usize>> = (first_value..definitions.len())
        .map(|node| reached[component_of[node]].clone())
        .collect();
    Ok(placement_order(&needs)
        .into_iter()
        .map(|position| values[position].clone())
        .collect())
}

/// The error for a value that can reach itself, naming the shortest cycle through it.
fn recursive_value(
    definitions: &[&Definition],
    successors: &[Vec<usize>],
    stuck: usize,
) -> Box<Diagnostic> {
    let name = |node: usize| format!("`{}`", definitions[node].name);
    let cycle = shortest_cycle(successors, stuck);
    let diagnostic = Diagnostic::error(
        "recursive-value",
        format!(
            "{} needs its own value to be computed, so it has none",
            name(stuck)
        ),
    )
    .at_optional(definitions[stuck].span.clone());
    let diagnostic = match cycle.get(1) {
        Some(first) => {
            let rest = cycle
                .iter()
                .skip(2)
                .chain([&stuck])
                .map(|node| format!(", which refers to {}", name(*node)))
                .collect::<String>();
            diagnostic.with_note(format!("{} refers to {}{rest}", name(stuck), name(*first)))
        }
        None => diagnostic,
    };
    Box::new(diagnostic.with_note(
        "evaluation is strict, so only functions may refer to themselves or to each other in a cycle",
    ))
}

/// The definitions along the shortest cycle from a definition back to itself, starting with
/// the definition, found breadth first.  A definition that refers to itself is its own cycle.
fn shortest_cycle(successors: &[Vec<usize>], start: usize) -> Vec<usize> {
    let mut parents: BTreeMap<usize, usize> = BTreeMap::new();
    let mut frontier = VecDeque::from([start]);
    let closing = std::iter::from_fn(|| {
        let node = frontier.pop_front()?;
        let closes = successors[node].contains(&start);
        successors[node]
            .iter()
            .filter(|next| **next != start)
            .for_each(|next| {
                if let Entry::Vacant(entry) = parents.entry(*next) {
                    entry.insert(node);
                    frontier.push_back(*next);
                }
            });
        Some((node, closes))
    })
    .find_map(|(node, closes)| closes.then_some(node));
    let back = std::iter::successors(closing, |node| (*node != start).then(|| parents[node]))
        .collect::<Vec<_>>();
    back.into_iter().rev().collect()
}

/// Every variable a term refers to, inside lambdas too.
pub fn references(term: &Term) -> Vec<VariableId> {
    references_after(Vec::new(), term)
}

/// The variables found so far followed by every variable a term refers to.  One list is
/// passed through the whole term, so a deeply nested term takes time linear in its size
/// rather than copying the list at each level.
fn references_after(found: Vec<VariableId>, term: &Term) -> Vec<VariableId> {
    let fields_after = |found, fields: &[(Symbol, Term)]| {
        fields
            .iter()
            .fold(found, |found, (_, value)| references_after(found, value))
    };
    match term {
        Term::Variable { id, .. } => {
            let mut found = found;
            found.push(*id);
            found
        }
        Term::Constructor(..)
        | Term::Primitive(..)
        | Term::PrimitiveRecord(_)
        | Term::Module(_)
        | Term::Literal(..) => found,
        Term::Quote { splices, .. } => splices.iter().fold(found, references_after),
        Term::Apply {
            function,
            arguments,
            ..
        } => arguments
            .iter()
            .fold(references_after(found, function), references_after),
        Term::Lambda(lambda) => lambda.clauses.iter().fold(found, |found, clause| {
            let found = clause.guard.iter().fold(found, |found, guard| {
                references_after(found, &guard.expression)
            });
            references_after(found, &clause.body)
        }),
        Term::Let { groups, body } => {
            let found = groups
                .iter()
                .flat_map(|group| group.functions.iter().chain(group.values.iter()))
                .fold(found, |found, definition| {
                    references_after(found, &definition.value)
                });
            references_after(found, body)
        }
        Term::Record { fields, .. } => fields_after(found, fields),
        Term::Field { record, .. } => references_after(found, record),
        Term::Update { record, fields, .. } => {
            fields_after(references_after(found, record), fields)
        }
        Term::Annotate { term, .. } | Term::Delay(term) | Term::Force(term) => {
            references_after(found, term)
        }
    }
}

/// The order to place items in when each needs the items at some positions before it: each
/// round places the first item, by position, whose needs are all placed.  Items that need
/// themselves, directly or through others, are never placed and are left out.  Each item is
/// looked at once for each of its needs, so the order takes time in proportion to the number of
/// items and needs.
pub fn placement_order(needs: &[BTreeSet<usize>]) -> Vec<usize> {
    let needed_by = needs.iter().enumerate().fold(
        vec![Vec::new(); needs.len()],
        |mut needed_by: Vec<Vec<usize>>, (position, needs)| {
            needs
                .iter()
                .for_each(|need| needed_by[*need].push(position));
            needed_by
        },
    );
    // How many needs of each item are not placed yet, and the items whose needs all are
    let mut waiting: Vec<usize> = needs.iter().map(BTreeSet::len).collect();
    let mut ready: BTreeSet<usize> = (0..needs.len())
        .filter(|position| waiting[*position] == 0)
        .collect();
    std::iter::from_fn(|| {
        let placed = ready.pop_first()?;
        needed_by[placed].iter().for_each(|dependent| {
            waiting[*dependent] -= 1;
            if waiting[*dependent] == 0 {
                ready.insert(*dependent);
            }
        });
        Some(placed)
    })
    .collect()
}

/// The strongly connected components of a graph whose nodes are positions, given the
/// successors of each, by Tarjan's algorithm.  Each component lists its nodes in increasing
/// order, and the components come in the order of their first nodes.  The search keeps its own
/// stack of nodes to return to, so a long chain of dependencies cannot overflow the thread's.
pub fn strongly_connected(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    /// What the search knows of a node it has reached.
    #[derive(Clone, Copy)]
    struct Visit {
        /// When the search reached the node
        order: usize,
        /// The earliest node still open that the node reaches
        lowest: usize,
        open: bool,
    }
    let mut visits: Vec<Option<Visit>> = vec![None; successors.len()];
    let mut open: Vec<usize> = Vec::new();
    let mut components: Vec<Vec<usize>> = Vec::new();
    let mut reached = 0;
    (0..successors.len()).for_each(|root| {
        if visits[root].is_some() {
            return;
        }
        // Nodes being searched, each with the position of its next successor to follow
        let mut path: Vec<(usize, usize)> = Vec::new();
        let mut enter = |node: usize, visits: &mut Vec<Option<Visit>>, open: &mut Vec<usize>| {
            visits[node] = Some(Visit {
                order: reached,
                lowest: reached,
                open: true,
            });
            reached += 1;
            open.push(node);
        };
        enter(root, &mut visits, &mut open);
        path.push((root, 0));
        while let Some(&(node, next)) = path.last() {
            match successors[node].get(next) {
                Some(&successor) => {
                    path.last_mut().expect("the path is not empty").1 += 1;
                    match visits[successor] {
                        None => {
                            enter(successor, &mut visits, &mut open);
                            path.push((successor, 0));
                        }
                        Some(visit) if visit.open => {
                            let current = visits[node]
                                .as_mut()
                                .expect("a node on the path is visited");
                            current.lowest = current.lowest.min(visit.order);
                        }
                        Some(_) => {}
                    }
                }
                None => {
                    path.pop();
                    let visit = visits[node].expect("a node on the path is visited");
                    if let Some(&(parent, _)) = path.last() {
                        let above = visits[parent]
                            .as_mut()
                            .expect("a node on the path is visited");
                        above.lowest = above.lowest.min(visit.lowest);
                    }
                    if visit.lowest == visit.order {
                        let start = open
                            .iter()
                            .rposition(|member| *member == node)
                            .expect("an open node is on the stack");
                        let mut component: Vec<usize> = open.split_off(start);
                        component.iter().for_each(|member| {
                            if let Some(visit) = visits[*member].as_mut() {
                                visit.open = false;
                            }
                        });
                        component.sort_unstable();
                        components.push(component);
                    }
                }
            }
        }
    });
    components.sort_by_key(|component| component[0]);
    components
}

#[cfg(test)]
mod tests {
    use super::*;

    fn needs(lists: &[&[usize]]) -> Vec<BTreeSet<usize>> {
        lists
            .iter()
            .map(|list| list.iter().copied().collect())
            .collect()
    }

    #[test]
    fn each_round_places_the_first_item_whose_needs_are_placed() {
        assert_eq!(placement_order(&needs(&[&[2], &[], &[]])), [1, 2, 0]);
        assert_eq!(placement_order(&needs(&[&[1], &[], &[0, 1]])), [1, 0, 2]);
        // Items that need themselves, or another such item, are left out
        assert_eq!(placement_order(&needs(&[&[1], &[1], &[], &[0]])), [2]);
    }

    #[test]
    fn a_long_chain_is_placed_in_one_pass() {
        let items = 100_000;
        let chain: Vec<BTreeSet<usize>> = (0..items)
            .map(|item| (item + 1..items).take(1).collect())
            .collect();
        assert_eq!(
            placement_order(&chain),
            (0..items).rev().collect::<Vec<_>>()
        );
    }

    #[test]
    fn the_shortest_cycle_is_named() {
        let successors = [vec![1, 3], vec![2], vec![0], vec![0], vec![4]];
        assert_eq!(shortest_cycle(&successors, 0), [0, 3]);
        assert_eq!(shortest_cycle(&successors, 1), [1, 2, 0]);
        assert_eq!(shortest_cycle(&successors, 4), [4]);
    }

    #[test]
    fn components_come_in_the_order_of_their_first_nodes() {
        let successors = [vec![3], vec![2], vec![1, 3], vec![0], vec![4], vec![]];
        assert_eq!(
            strongly_connected(&successors),
            [vec![0, 3], vec![1, 2], vec![4], vec![5]]
        );
    }

    #[test]
    fn a_long_chain_does_not_overflow_the_stack() {
        let nodes = 200_000;
        let chain: Vec<Vec<usize>> = (0..nodes)
            .map(|node| (node + 1..nodes).take(1).collect())
            .collect();
        let components = strongly_connected(&chain);
        assert_eq!(components.len(), nodes);
        let cycle: Vec<Vec<usize>> = (0..nodes).map(|node| vec![(node + 1) % nodes]).collect();
        assert_eq!(strongly_connected(&cycle), [(0..nodes).collect::<Vec<_>>()]);
    }
}
