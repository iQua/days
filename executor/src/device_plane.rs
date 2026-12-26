//! Plane construction shared by the Metal and CUDA planners.
//!
//! The plan stores only the lengths of ten planes that start at zero. They hold the channel
//! and generator stream rings, remote staging, the outbox, three observation logs, the worklist,
//! summary counters, LP state and merge cursors. The device allocates and clears these planes
//! directly, avoiding a host allocation and upload for each one.

/// The length in words of an all-zero plane. Like an uploaded host plane, it is at least one word.
/// Metal uses only the length for initially empty stream rings. It writes each record in full
/// before publishing the slot, so unused slots need no clearing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ZeroPlane(usize);

impl ZeroPlane {
    /// `records` records of `words` words each.
    pub(crate) fn records(records: usize, words: usize) -> Option<Self> {
        records.checked_mul(words).map(Self::words)
    }

    /// `words` words.
    pub(crate) fn words(words: usize) -> Self {
        Self(words.max(1))
    }

    pub(crate) fn len(self) -> usize {
        self.0
    }
}

/// The `routes` plane stores each distinct route once.
///
/// Each flow names its forward and reverse routes with `(offset, length)` pairs. The kernels
/// read only `routes[offset..offset + length]`, so flows with identical routes can share one copy.
/// The first occurrence in flow order determines placement, with the forward route considered
/// first. Empty routes use offset zero.
///
/// [`RouteHasher`] hashes the link IDs for lookup. Placement never depends on map iteration order.
pub(crate) struct RoutePlane<'image> {
    words: Vec<u64>,
    offsets: std::collections::HashMap<
        &'image [crate::LinkId],
        u64,
        std::hash::BuildHasherDefault<RouteHasher>,
    >,
    /// The last route placed and its offset: consecutive flows often repeat a route (a ring's
    /// steps between one pair), which one comparison answers without hashing.
    last: Option<(&'image [crate::LinkId], u64)>,
}

/// A fixed (unseeded) word hash for route keys: deterministic across runs and processes.
#[derive(Default)]
pub(crate) struct RouteHasher(u64);

impl std::hash::Hasher for RouteHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }
}

impl<'image> RoutePlane<'image> {
    pub(crate) fn new() -> Self {
        Self {
            words: Vec::new(),
            offsets: std::collections::HashMap::default(),
            last: None,
        }
    }

    /// The offset of `route` in the plane, appending it on its first occurrence.
    pub(crate) fn place(&mut self, route: &'image [crate::LinkId]) -> u64 {
        if route.is_empty() {
            return 0;
        }
        if let Some((last, offset)) = self.last {
            if last == route {
                return offset;
            }
        }
        let words = &mut self.words;
        let offset = *self.offsets.entry(route).or_insert_with(|| {
            let offset = words.len() as u64;
            words.extend(route.iter().map(|link| link.0));
            offset
        });
        self.last = Some((route, offset));
        offset
    }

    /// The plane's words: at least one, as every uploaded plane.
    pub(crate) fn into_words(mut self) -> Vec<u64> {
        if self.words.is_empty() {
            self.words.push(0);
        }
        self.words
    }
}
