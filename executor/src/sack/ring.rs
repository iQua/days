//! Separate ranges in a ring of cells.
//!
//! A `VecDeque` would do the same. This ring has no hidden state, so a device can hold it in
//! a fixed number of cells, and the proof reads it as a list (`proofs/Proof/Sack/Ring.lean`).

use super::Range;

/// The range at position `i` is in cell `head + i`, or `head + i - cells.len()` beyond the
/// end. An empty ring has no cells.
#[derive(Clone, Default)]
pub struct RangeRing {
    cells: Vec<Range>,
    head: usize,
    len: usize,
}

/// What a segment or a block touches.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Absorbed {
    /// The first range beyond those that it touches.
    pub next: usize,
    /// The segment joined with all of them.
    pub joined: Range,
    /// Octets of the segment below `limit` that no range had.
    pub fresh: u64,
}

/// Octets of `[start, stop)` below `limit`.
pub fn part_below(start: u64, stop: u64, limit: u64) -> u64 {
    stop.min(limit).saturating_sub(start)
}

/// Equal lists are equal rings: how they lie in the cells depends on the past.
impl PartialEq for RangeRing {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && (0..self.len).all(|index| self.get(index) == other.get(index))
    }
}

impl Eq for RangeRing {}

impl std::fmt::Debug for RangeRing {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_list()
            .entries((0..self.len).map(|index| self.get(index)))
            .finish()
    }
}

impl RangeRing {
    pub const fn new() -> Self {
        Self {
            cells: Vec::new(),
            head: 0,
            len: 0,
        }
    }

    pub(crate) fn valid(&self) -> bool {
        self.len <= self.cells.len() && (self.head < self.cells.len() || self.head == 0)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Ranges for which there is memory.
    pub fn capacity(&self) -> usize {
        self.cells.len()
    }

    fn cell(&self, index: usize) -> usize {
        let before_end = self.cells.len() - self.head;
        if index < before_end {
            self.head + index
        } else {
            index - before_end
        }
    }

    pub fn get(&self, index: usize) -> Range {
        self.cells[self.cell(index)]
    }

    pub fn set(&mut self, index: usize, range: Range) {
        let cell = self.cell(index);
        self.cells[cell] = range;
    }

    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Twice as many cells, with the ranges at their start.
    fn grow(&mut self) {
        let capacity = if self.len == 0 { 4 } else { 2 * self.len };
        let mut cells = Vec::with_capacity(capacity);
        let mut index = 0;
        while index < self.len {
            cells.push(self.get(index));
            index += 1;
        }
        while index < capacity {
            cells.push(Range { start: 0, end: 0 });
            index += 1;
        }
        self.cells = cells;
        self.head = 0;
    }

    /// Move the ranges `from..from + count` down by `by` positions.
    fn shift_down(&mut self, from: usize, by: usize, count: usize) {
        let mut index = from;
        while index < from + count {
            let range = self.get(index);
            self.set(index - by, range);
            index += 1;
        }
    }

    /// Move the ranges `from..from + count` up by `by` positions, the last one first.
    fn shift_up(&mut self, from: usize, by: usize, count: usize) {
        let mut index = from + count;
        while from < index {
            index -= 1;
            let range = self.get(index);
            self.set(index + by, range);
        }
    }

    /// Put `range` before the one at `index`. The shorter side moves.
    pub fn insert(&mut self, index: usize, range: Range) {
        if self.len == self.cells.len() {
            self.grow();
        }
        if index < self.len - index {
            self.head = if self.head == 0 {
                self.cells.len() - 1
            } else {
                self.head - 1
            };
            self.shift_down(1, 1, index);
        } else {
            self.shift_up(index, 1, self.len - index);
        }
        self.len += 1;
        self.set(index, range);
    }

    /// Remove `count` ranges from `index` on. The shorter side moves.
    pub fn remove(&mut self, index: usize, count: usize) {
        if count == 0 {
            return;
        }
        let after = self.len - index - count;
        if index < after {
            self.shift_up(0, count, index);
            self.head = self.cell(count);
        } else {
            self.shift_down(index + count, count, after);
        }
        self.len -= count;
    }

    /// The first range that ends at or beyond `octet`.
    pub fn first_ending_at(&self, octet: u64) -> usize {
        let mut low = 0;
        let mut high = self.len;
        while low < high {
            let middle = low + (high - low) / 2;
            if self.get(middle).end < octet {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low
    }

    /// Whether the range at `index`, if there is one, has all of `[start, stop)`.
    pub fn covers(&self, index: usize, start: u64, stop: u64) -> bool {
        if self.len <= index {
            return false;
        }
        let range = self.get(index);
        range.start <= start && stop <= range.end
    }

    /// Drop the octets below `una`. The ring began at `old`. The result is the number of
    /// octets of `[old, una)` below `limit` that no range had.
    pub fn drop_below(&mut self, old: u64, una: u64, limit: u64) -> u64 {
        let mut count = 0;
        let mut cursor = old;
        let mut gone = 0;
        while count < self.len {
            let range = self.get(count);
            if una < range.end {
                break;
            }
            gone += part_below(cursor, range.start, limit);
            cursor = range.end;
            count += 1;
        }
        self.remove(0, count);
        if self.len > 0 {
            let range = self.get(0);
            if range.start < una {
                gone += part_below(cursor, range.start, limit);
                cursor = una;
                let end = range.end;
                self.set(0, Range { start: una, end });
            }
        }
        gone + part_below(cursor, una, limit)
    }

    /// Join `[start, stop)` with the ranges that it touches. `first` is the first one that
    /// ends at or beyond `start`.
    pub fn absorb(&self, first: usize, start: u64, stop: u64, limit: u64) -> Absorbed {
        let mut next = first;
        let mut joined = Range { start, end: stop };
        let mut fresh = 0;
        let mut cursor = start;
        while next < self.len {
            let range = self.get(next);
            if stop < range.start {
                break;
            }
            fresh += part_below(cursor, range.start, limit);
            joined.start = joined.start.min(range.start);
            joined.end = joined.end.max(range.end);
            cursor = range.end;
            next += 1;
        }
        fresh += part_below(cursor, stop, limit);
        Absorbed {
            next,
            joined,
            fresh,
        }
    }

    /// Put `range` in the place of the ranges `first..next`.
    pub fn replace(&mut self, first: usize, next: usize, range: Range) {
        if first == next {
            self.insert(first, range);
        } else {
            self.set(first, range);
            self.remove(first + 1, next - first - 1);
        }
    }
}
