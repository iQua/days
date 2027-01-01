//! Each instance has a bounded resident set and an FCFS waiting queue.
//! Only the scheduled prefix of the resident set changes at step completion.

use std::collections::VecDeque;

use super::config::BLOCK_TOKENS;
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
    pub busy: Option<usize>,
    /// Source pages stay resident while the outbound KV is in flight.
    pub pinned: u64,
    pub outstanding_tokens: u128,
    pub outstanding_blocks: u128,
    pub inbound_bytes: u128,
}

impl Instance {
    pub fn batch(&mut self, pool: &Pool, prefill: bool, outcomes: &[Outcome]) -> Vec<Work> {
        let mut batch = Vec::new();
        let mut budget = pool.max_num_batched_tokens;
        let mut free = pool.kv_blocks - self.pinned;
        for job in &self.active {
            free -= job.cached.div_ceil(BLOCK_TOKENS);
        }

        while budget > 0 && batch.len() < pool.max_num_seqs {
            let i = batch.len();
            let Some(&job) = self.active.get(i).or_else(|| self.waiting.front()) else {
                break;
            };
            let outcome = &outcomes[job.index];
            let prompt = outcome.request.prompt_tokens;
            let (kind, tokens) = if prefill {
                // Fill a partial page even if every other page is pinned.
                let tail = (BLOCK_TOKENS - job.cached % BLOCK_TOKENS) % BLOCK_TOKENS;
                let room = free.saturating_mul(BLOCK_TOKENS).saturating_add(tail);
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
            let mut needed = (job.cached + tokens).div_ceil(BLOCK_TOKENS);
            if i < self.active.len() {
                needed -= job.cached.div_ceil(BLOCK_TOKENS);
                // An older resident takes precedence. Return evicted jobs to
                // the head in FCFS order, retaining already emitted tokens.
                while needed > free && self.active.len() > i + 1 {
                    let mut evicted = self.active.pop().unwrap();
                    free += evicted.cached.div_ceil(BLOCK_TOKENS);
                    evicted.cached = 0;
                    self.waiting.push_front(evicted);
                }
            }
            if needed > free {
                break;
            }
            if i == self.active.len() {
                self.active.push(self.waiting.pop_front().unwrap());
            }
            free -= needed;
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
