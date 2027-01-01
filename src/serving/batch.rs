//! Each instance has a bounded resident set and an FCFS waiting queue.
//! Only the scheduled prefix of the resident set changes at step completion.

use std::collections::VecDeque;

use super::config::BLOCK_TOKENS;
use super::pages::Pages;
use super::{Outcome, Pool, Work, WorkKind};

#[derive(Clone, Copy)]
pub(super) struct Job {
    pub index: usize,
    pub cached: u64,
}

#[derive(Default)]
pub(super) struct Instance {
    pub waiting: VecDeque<Job>,
    pub active: Vec<Job>,
    /// One-based fragment number, zero when idle.
    pub busy: usize,
    /// Includes scheduled work and outbound KV until delivery.
    pub pages: Pages,
    pub outstanding_tokens: u128,
    pub outstanding_blocks: u128,
    pub inbound_bytes: u128,
}

impl Instance {
    pub fn batch(
        &mut self,
        pool: &Pool,
        prefill: bool,
        outcomes: &[Outcome],
        prefixes: &[Vec<usize>],
    ) -> Vec<Work> {
        let mut batch = Vec::new();
        let mut budget = pool.max_num_batched_tokens;

        while budget > 0 && batch.len() < pool.max_num_seqs {
            let i = batch.len();
            let Some(mut job) = self.active.get(i).or_else(|| self.waiting.front()).copied() else {
                break;
            };
            let waiting = i == self.active.len();
            let mut free = pool.kv_blocks - self.pages.used;
            // Every admission needs at least one slot beyond its hits.
            if waiting && free == 0 {
                break;
            }
            let outcome = &outcomes[job.index];
            let prompt = outcome.request.prompt_tokens;
            let names = prefixes.get(job.index);
            let (mut hits, mut live) = (Vec::new(), 0);
            if let Some(names) = names.filter(|_| waiting) {
                (hits, live) = self.pages.lookup(names, prompt - u64::from(prefill));
                // Staged decode KV survives eviction. A preempted job starts
                // with zero progress and can recover only the surviving hits.
                job.cached = job.cached.max(hits.len() as u64 * BLOCK_TOKENS);
            }
            let (kind, tokens) = if prefill {
                // Fill a partial page even if every other page is pinned.
                let tail = (BLOCK_TOKENS - job.cached % BLOCK_TOKENS) % BLOCK_TOKENS;
                let room = (free - (hits.len() as u64 - live))
                    .saturating_mul(BLOCK_TOKENS)
                    .saturating_add(tail);
                if room == 0 {
                    break;
                }
                (WorkKind::Prefill, budget.min(prompt - job.cached).min(room))
            } else {
                // The newest output is the next decode input and has no KV yet.
                let context = prompt + outcome.token_times_ns.len() as u64 - 1;
                if job.cached < context {
                    (WorkKind::Recompute, budget.min(context - job.cached))
                } else {
                    (WorkKind::Decode, 1)
                }
            };

            // Waiting KV is staged outside the resident page pool until admission.
            let end = job.cached + tokens;
            let mut needed = end.div_ceil(BLOCK_TOKENS) - live;
            if !waiting {
                needed -= job.cached.div_ceil(BLOCK_TOKENS);
                // An older resident takes precedence. Return evicted jobs to
                // the head in FCFS order, retaining already emitted tokens.
                while needed > free && self.active.len() > i + 1 {
                    let mut evicted = self.active.pop().unwrap();
                    self.pages.release(evicted.index, evicted.cached);
                    free = pool.kv_blocks - self.pages.used;
                    evicted.cached = 0;
                    self.waiting.push_front(evicted);
                }
            }
            if needed > free {
                break;
            }
            // Reserve once the first grant fits and the resident count bounds
            // the batch. Otherwise a new admission could immediately grow it.
            if i == 0 && (self.waiting.is_empty() || self.active.len() == pool.max_num_seqs) {
                batch.reserve_exact(self.active.len());
            }
            if waiting {
                self.active.push(self.waiting.pop_front().unwrap());
            }
            self.pages.used += needed;
            if let Some(names) = names {
                self.pages
                    .reserve(job.index, names, hits, end, free - needed);
            }
            budget -= tokens;
            batch.push(Work {
                request_id: outcome.request.id,
                kind,
                context: job.cached,
                tokens,
            });
        }
        batch
    }
}
