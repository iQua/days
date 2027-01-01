// The oracle stores every physical slot, including private and unused pages.
// It scans the entire pool and identifies pages by original ID and offset.
use rand::prelude::*;

use super::*;
use crate::serving::batch::{Instance, Job};
use crate::serving::{IterationTable, Outcome, Pool, WorkKind};

#[derive(Clone, Default)]
struct Slot {
    name: Option<(u64, usize)>,
    published: usize,
    freed: usize,
    owners: Vec<usize>,
}

struct Model<'a> {
    labels: &'a BTreeMap<usize, (u64, usize)>,
    slots: Vec<Slot>,
    clock: usize,
}

impl Model<'_> {
    fn lookup(&self, id: Option<u64>, limit: u64) -> Vec<usize> {
        let mut result = vec![];
        if let Some(id) = id {
            for offset in 0..(limit / 16) as usize {
                let found = self
                    .slots
                    .iter()
                    .enumerate()
                    .filter(|(_, s)| s.name == Some((id, offset)))
                    .min_by_key(|(_, s)| s.published);
                let Some((index, _)) = found else { break };
                result.push(index);
            }
        }
        result
    }

    fn touch(&mut self, indices: &[usize]) {
        for &i in indices.iter().rev() {
            if self.slots[i].owners.is_empty() {
                self.clock += 1;
                self.slots[i].freed = self.clock;
            }
        }
    }

    fn extend(
        &mut self,
        held: &mut Vec<usize>,
        owner: usize,
        id: Option<u64>,
        prompt: u64,
        end: u64,
    ) {
        while held.len() < end.div_ceil(16) as usize {
            let (i, s) = self
                .slots
                .iter_mut()
                .enumerate()
                .filter(|(_, s)| s.owners.is_empty())
                .min_by_key(|(_, s)| (s.name.is_some(), s.freed))
                .unwrap();
            *s = Slot::default();
            s.owners.push(owner);
            held.push(i);
        }
        for (offset, &i) in held
            .iter()
            .take((end.min(prompt) / 16) as usize)
            .enumerate()
        {
            if self.slots[i].name.is_none() {
                self.clock += 1;
                self.slots[i].name = id.map(|tag| (tag, offset));
                self.slots[i].published = self.clock;
            }
        }
    }

    fn release(&mut self, pool: &mut Pages, (owner, tokens, held): (usize, u64, Vec<usize>)) {
        pool.release(owner, tokens);
        for &i in &held {
            let owners = &mut self.slots[i].owners;
            let pos = owners.iter().position(|&n| n == owner).unwrap();
            owners.remove(pos);
        }
        self.touch(&held);
        self.check(pool);
    }

    fn check(&self, pool: &Pages) {
        let used = self.slots.iter().filter(|s| !s.owners.is_empty()).count();
        assert_eq!(used as u64, pool.used);
        let named = self.slots.iter().filter(|s| s.name.is_some()).count();
        let Some(cache) = &pool.cache else {
            assert_eq!(named, 0);
            return;
        };
        assert_eq!(cache.pages.len(), named);
        let mut owners = BTreeMap::new();
        for (&owner, keys) in &cache.held {
            for &key in keys {
                assert!(
                    owners
                        .entry(key)
                        .or_insert_with(BTreeSet::new)
                        .insert(owner)
                );
            }
        }
        let mut expected = vec![];
        let mut free = vec![];
        for s in &self.slots {
            if let Some(name) = s.name {
                expected.push((name, s.owners.clone()));
                if s.owners.is_empty() {
                    free.push((s.freed, name));
                }
            }
        }
        let mut actual = vec![];
        for (&key, page) in &cache.pages {
            let refs = owners.remove(&key).unwrap_or_default();
            assert_eq!(page.refs, refs.len() as u64);
            actual.push((self.labels[&key.0], refs.into_iter().collect::<Vec<_>>()));
            if page.refs == 0 {
                assert!(cache.free.contains(&(page.freed, key)));
            }
        }
        assert!(owners.is_empty());
        expected.sort_unstable();
        actual.sort_unstable();
        assert_eq!(actual, expected);
        free.sort_unstable();
        assert!(free.len() + used <= self.slots.len());
        assert!(
            cache
                .free
                .iter()
                .map(|(_, key)| self.labels[&key.0])
                .eq(free.into_iter().map(|(_, name)| name))
        );
    }
}

#[test]
fn ten_thousand_lists_match_physical_slots() {
    let mut rng = SmallRng::seed_from_u64(0x125e_9ab2);
    for case in 0..10_000 {
        let capacity = rng.random_range(3..=12);
        let pool = Pool {
            ranks: vec![vec![0]],
            max_num_seqs: 8,
            max_num_batched_tokens: rng.random_range(4..=64),
            kv_blocks: capacity,
            times: IterationTable::constant(1).unwrap(),
        };
        let mut ids = BTreeMap::new();
        let trace: Vec<_> = (0..rng.random_range(8..=16))
            .map(|id| {
                if rng.random_bool(0.8) {
                    ids.insert(id, vec![rng.random_range(0..3)]);
                }
                Request {
                    id,
                    arrival_ns: id,
                    prompt_tokens: rng.random_range(1..capacity * 16),
                    output_tokens: 3,
                }
            })
            .collect();
        let prefixes = prefixes(&trace, &ids).unwrap();
        // Translate only for comparison. All oracle decisions use raw IDs.
        let mut labels = BTreeMap::new();
        for (request, names) in trace.iter().zip(&prefixes) {
            for (offset, &name) in names.iter().enumerate() {
                let label = (ids[&request.id][0], offset);
                assert_eq!(*labels.entry(name).or_insert(label), label);
            }
        }
        let mut outcomes: Vec<_> = trace
            .iter()
            .map(|&request| Outcome {
                request,
                prefill: 0,
                decode: 1,
                token_times_ns: vec![],
            })
            .collect();
        for prefill in [true, false] {
            let mut actual = Instance::default();
            let mut model = Model {
                labels: &labels,
                slots: vec![Slot::default(); capacity as usize],
                clock: 0,
            };
            let mut pinned = vec![];
            for (index, r) in trace.iter().enumerate() {
                let id = ids.get(&r.id).map(|v| v[0]);
                let n = r.prompt_tokens;
                let staged = !prefill && rng.random_bool(0.5);
                if staged {
                    let local = model.lookup(id, n);
                    let names = prefixes.get(index).map_or(&[][..], Vec::as_slice);
                    assert_eq!(actual.pages.stage(names), local.len() as u64 * 16);
                    model.touch(&local);
                    model.check(&actual.pages);
                }
                let target = n + u64::from(!prefill);
                // Leave earlier owners resident for a random number of admissions.
                // A preempted decode with two outputs must rebuild through n + 1.
                if !prefill {
                    outcomes[index].token_times_ns = if staged { vec![1] } else { vec![1, 2] };
                }
                let mut held = loop {
                    let hits = model.lookup(id, n - u64::from(prefill));
                    let shared = hits
                        .iter()
                        .filter(|&&i| !model.slots[i].owners.is_empty())
                        .count();
                    let room = model.slots.iter().filter(|s| s.owners.is_empty()).count() + shared;
                    if room >= target.div_ceil(16) as usize
                        && (pinned.is_empty() || rng.random_bool(0.7))
                    {
                        break hits;
                    }
                    let release = pinned.swap_remove(rng.random_range(0..pinned.len()));
                    model.release(&mut actual.pages, release);
                };
                for &i in &held {
                    model.slots[i].owners.push(index);
                }
                let cached = if staged { n } else { 0 };
                actual.waiting.push_back(Job { index, cached });
                let mut context = cached.max(held.len() as u64 * 16);
                let expected = if prefill {
                    WorkKind::Prefill
                } else if staged {
                    WorkKind::Decode
                } else {
                    WorkKind::Recompute
                };
                while context < target {
                    let batch = actual.batch(&pool, prefill, &outcomes, &prefixes);
                    assert_eq!(batch.len(), 1, "case {case} request {index}");
                    let w = &batch[0];
                    let tokens = (target - context).min(pool.max_num_batched_tokens);
                    assert_eq!(
                        (w.kind, w.context, w.tokens),
                        (expected, context, tokens),
                        "case {case} request {index}"
                    );
                    context += tokens;
                    model.extend(&mut held, index, id, n, context);
                    model.check(&actual.pages);
                    actual.active[0].cached = context;
                }
                actual.active.pop().unwrap();
                pinned.push((index, target, held));
            }
            for owner in pinned {
                model.release(&mut actual.pages, owner);
            }
            assert_eq!(actual.pages.used, 0);
        }
    }
}
