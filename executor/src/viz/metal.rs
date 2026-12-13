//! Metal uses the same single-writer prefix and loss protocol as CPU. The
//! device has already projected the samples into dictionary row order.
use super::*;

impl VizObserver {
    pub(crate) fn metal_storage(&self, links: usize, retries: usize) -> Option<(usize, usize)> {
        u32::try_from(retries).ok()?;
        let rows = if self.groups.is_empty() {
            links
        } else {
            self.groups.len()
        };
        let bytes = self.storage_for(links, 0, retries)?;
        Some((rows, bytes.checked_add(2 * size_of::<usize>())?))
    }

    pub(crate) fn metal_budget(&self) -> Option<usize> {
        (!self.output.as_ref()?.ring.closed.load(Ordering::Acquire)).then_some(self.headroom)
    }

    pub(crate) fn metal_prepare(
        &mut self,
        links: &[LinkId],
        lookahead: u64,
        end: u128,
        retries: usize,
    ) -> Option<u64> {
        if self.attempt.is_some() {
            return None;
        }
        self.prepare(links, lookahead, end, 0, retries)?;
        Some(self.prefix.digest)
    }

    pub(crate) fn metal_row(&self, link: usize) -> usize {
        if self.group_of.is_empty() {
            link
        } else {
            self.group_of[link]
        }
    }

    pub(crate) fn metal_start(&mut self, attempt: u32) -> bool {
        self.attempt = Some(attempt);
        self.send(Record::Start { attempt })
    }

    pub(crate) fn metal_retry(&mut self, seed: u64) {
        let Some(attempt) = self.attempt.take() else {
            return;
        };
        if !self.send(Record::Invalidate { attempt, reason: 1 }) {
            return;
        }
        self.gap = None;
        let mut rows = std::mem::take(&mut self.prefix.rows);
        rows.fill(State::default());
        self.prefix = Snapshot {
            rows,
            digest: seed,
            ..Default::default()
        };
        self.pool.reclaim(&self.output.as_ref().unwrap().ring);
    }

    pub(crate) fn metal_publish(&mut self, slot: &[u64], completed: Instant, last_drain: Instant) {
        let h = u128::from(slot[2]) | (u128::from(slot[3]) << 64);
        self.publish_rows(
            slot[0],
            slot[1],
            h,
            slot[4],
            slot[5],
            &[],
            completed,
            last_drain,
            |_, rows| {
                let (words, tail) = slot[6..].as_chunks::<4>();
                if !tail.is_empty() || words.len() != rows.len() {
                    return None;
                }
                for (sample, &[busy, wait, marks_xoff, xon_paused]) in rows.iter_mut().zip(words) {
                    *sample = Sample {
                        busy,
                        wait,
                        marks: marks_xoff as u32,
                        xoff: (marks_xoff >> 32) as u32,
                        xon: xon_paused as u32,
                        paused: u8::try_from(xon_paused >> 32).ok()?,
                    };
                }
                Some(())
            },
        );
    }
}
