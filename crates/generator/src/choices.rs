// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The stream of random choices that a program is generated from.
//!
//! Every decision of the generator reads the next number of the stream, and a stream that has
//! run out reads as zeros.  Zero always picks the simplest option, so when the stream shrinks
//! by losing numbers and by numbers getting smaller, the program it describes gets simpler too.
//! [`Streams`] shrinks a failing stream that way, removing large runs of numbers first, so a
//! failing program shrinks in a few hundred steps without a shrinker for programs.

use proptest::{
    collection::vec,
    prelude::*,
    strategy::{NewTree, ValueTree},
    test_runner::TestRunner,
};

/// A strategy for streams of up to a given number of choices.
#[derive(Clone, Debug)]
pub struct Streams {
    pub longest: usize,
}

impl Strategy for Streams {
    type Tree = Shrinking;
    type Value = Vec<u32>;

    fn new_tree(&self, runner: &mut TestRunner) -> NewTree<Self> {
        let values = vec(any::<u32>(), 0..self.longest)
            .new_tree(runner)?
            .current();
        Ok(Shrinking {
            accepted: values.clone(),
            current: values,
            step: 0,
        })
    }
}

/// A stream being shrunk by delta debugging.  `accepted` is the simplest stream known to fail,
/// and `current` the one being tried, which is the `step`th simplification of `accepted`.
#[derive(Clone, Debug)]
pub struct Shrinking {
    accepted: Vec<u32>,
    current: Vec<u32>,
    step: usize,
}

impl Shrinking {
    /// Moves to the next simplification of the accepted stream, if one is left.
    fn advance(&mut self) -> bool {
        match simplification(&self.accepted, self.step) {
            Some(candidate) => {
                self.current = candidate;
                self.step += 1;
                true
            }
            None => {
                self.current = self.accepted.clone();
                false
            }
        }
    }
}

impl ValueTree for Shrinking {
    type Value = Vec<u32>;

    fn current(&self) -> Vec<u32> {
        self.current.clone()
    }

    /// The stream being tried still fails, so it becomes the accepted one, and its
    /// simplifications are tried from the first.
    fn simplify(&mut self) -> bool {
        if self.current != self.accepted {
            self.accepted = self.current.clone();
            self.step = 0;
        }
        self.advance()
    }

    /// The stream being tried passes, so the next simplification of the accepted one is tried.
    fn complicate(&mut self) -> bool {
        self.advance()
    }
}

/// The `step`th way to simplify a stream: removing runs of numbers, halving their length each
/// round and starting at the end, then setting single numbers to zero, then halving them.
fn simplification(values: &[u32], step: usize) -> Option<Vec<u32>> {
    let length = values.len();
    let sizes = std::iter::successors((length > 0).then_some(length.div_ceil(2)), |size| {
        (*size > 1).then(|| size / 2)
    });
    let removals = sizes.flat_map(move |size| {
        (0..length.div_ceil(size)).rev().map(move |chunk| {
            let start = chunk * size;
            values[..start]
                .iter()
                .chain(&values[(start + size).min(length)..])
                .copied()
                .collect::<Vec<_>>()
        })
    });
    let replacements = |replace: fn(u32) -> u32| {
        (0..length)
            .filter(move |index| replace(values[*index]) != values[*index])
            .map(move |index| {
                values
                    .iter()
                    .enumerate()
                    .map(|(position, value)| {
                        if position == index {
                            replace(*value)
                        } else {
                            *value
                        }
                    })
                    .collect::<Vec<_>>()
            })
    };
    removals
        .chain(replacements(|_| 0))
        .chain(replacements(|value| value / 2))
        .nth(step)
}

/// A position in a stream of choices.
pub struct Choices<'a> {
    values: &'a [u32],
    position: usize,
}

impl<'a> Choices<'a> {
    pub fn new(values: &'a [u32]) -> Self {
        Self {
            values,
            position: 0,
        }
    }

    /// The next number of the stream, or zero once it has run out.
    fn next(&mut self) -> u32 {
        let value = self.values.get(self.position).copied().unwrap_or(0);
        self.position += 1;
        value
    }

    /// A number from zero up to but not including `bound`, which must be positive.
    pub fn below(&mut self, bound: usize) -> usize {
        self.next() as usize % bound
    }

    /// Whether an event of probability `numerator / denominator` happens.  Zero reads as no.
    pub fn chance(&mut self, numerator: usize, denominator: usize) -> bool {
        self.below(denominator) >= denominator - numerator
    }

    /// The index of one of the options, with probability in proportion to its weight.  Zero
    /// picks the first option of positive weight, and at least one weight must be positive.
    pub fn weighted(&mut self, weights: &[usize]) -> usize {
        let total = weights.iter().sum::<usize>();
        let point = self.below(total);
        weights
            .iter()
            .scan(0, |end, weight| {
                *end += weight;
                Some(*end)
            })
            .position(|end| point < end)
            .expect("the point lies below the total weight")
    }

    /// One of the items, which must not be empty.
    pub fn pick<'item, T>(&mut self, items: &'item [T]) -> &'item T {
        &items[self.below(items.len())]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_exhausted_stream_picks_the_simplest_options() {
        let mut choices = Choices::new(&[]);
        assert_eq!(choices.below(7), 0);
        assert!(!choices.chance(1, 3));
        assert_eq!(choices.weighted(&[0, 2, 5]), 1);
    }

    #[test]
    fn simplifications_remove_runs_before_single_numbers() {
        let values = [5, 6, 7, 8];
        let all = (0..)
            .map_while(|step| simplification(&values, step))
            .collect::<Vec<_>>();
        assert_eq!(all[0], [5, 6]);
        assert_eq!(all[1], [7, 8]);
        assert_eq!(all[2], [5, 6, 7]);
        assert!(all.contains(&vec![0, 6, 7, 8]) && all.contains(&vec![5, 6, 3, 8]));
        assert_eq!(all.len(), 2 + 4 + 4 + 4);
    }

    #[test]
    fn shrinking_finds_a_small_failing_stream() {
        // A stream fails when it holds a number of at least 100
        let fails = |values: &[u32]| values.iter().any(|value| *value >= 100);
        let start = vec![3, 900, 1, 250, 7];
        let mut tree = Shrinking {
            accepted: start.clone(),
            current: start,
            step: 0,
        };
        let mut more = tree.simplify();
        while more {
            more = if fails(&tree.current()) {
                tree.simplify()
            } else {
                tree.complicate()
            };
        }
        // Halving stops at a number below twice the threshold
        let shrunk = tree.current();
        assert!(
            shrunk.len() == 1 && (100..200).contains(&shrunk[0]),
            "{shrunk:?}"
        );
    }

    #[test]
    fn weights_divide_the_range() {
        let mut choices = Choices::new(&[0, 1, 2, 6]);
        let picked = (0..4)
            .map(|_| choices.weighted(&[2, 0, 4]))
            .collect::<Vec<_>>();
        assert_eq!(picked, [0, 0, 2, 0]);
    }
}
