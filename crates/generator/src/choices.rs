// SPDX-FileCopyrightText: 2026 Yiyu Zhou <yiyu@yiyuzhou.io>
//
// SPDX-License-Identifier: GPL-3.0-or-later

//! The stream of random choices that a program is generated from.
//!
//! Every decision of the generator reads the next number of the stream, and a stream that has
//! run out reads as zeros.  Zero always picks the simplest option, so when `proptest` shrinks
//! the stream by removing numbers and making them smaller, the program it describes gets
//! simpler too, and a failing program shrinks without a shrinker of its own.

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
    fn weights_divide_the_range() {
        let mut choices = Choices::new(&[0, 1, 2, 6]);
        let picked = (0..4)
            .map(|_| choices.weighted(&[2, 0, 4]))
            .collect::<Vec<_>>();
        assert_eq!(picked, [0, 0, 2, 0]);
    }
}
