//! Private pages need only a count. Index full named pages by their complete
//! prefix and keep a separate eviction order for those with no references.

use std::collections::{BTreeMap, BTreeSet};

use super::Request;
use super::config::BLOCK_TOKENS;

/// Indexed like the arrival-ordered outcomes. Intern each path once so equal
/// IDs after two different parents can never match.
pub(super) fn prefixes(
    arrivals: &[Request],
    hash_ids: &BTreeMap<u64, Vec<u64>>,
) -> Result<Vec<Vec<usize>>, String> {
    if hash_ids.is_empty() {
        return Ok(Vec::new());
    }
    const PAGES: usize = (512 / BLOCK_TOKENS) as usize;
    let mut paths = BTreeMap::new();
    let mut result = Vec::with_capacity(arrivals.len());
    let mut seen = 0;
    for r in arrivals {
        let mut names = Vec::new();
        if let Some(ids) = hash_ids.get(&r.id) {
            seen += 1;
            if ids.len() as u64 > r.prompt_tokens.div_ceil(512) {
                return Err(format!("too many prefix IDs for request {}", r.id));
            }
            let mut parent = 0;
            for &id in ids {
                let next = paths.len() + 1;
                parent = *paths.entry((parent, id)).or_insert(next);
                let first = parent * PAGES;
                let left = (r.prompt_tokens / BLOCK_TOKENS) as usize - names.len();
                names.extend(first..first + PAGES.min(left));
            }
        }
        result.push(names);
    }
    if seen != hash_ids.len() {
        return Err("prefix IDs for unknown request".into());
    }
    Ok(result)
}

#[derive(Default)]
pub(super) struct Pages {
    pub used: u64,
    cache: Option<Box<Cache>>,
}

// Recomputing an aligned final page can publish a second physical copy.
// The serial distinguishes copies and makes the oldest surviving one win.
type Key = (usize, u64);

struct Page {
    refs: u64,
    freed: u64,
}

#[derive(Default)]
struct Cache {
    clock: u64,
    pages: BTreeMap<Key, Page>,
    free: BTreeSet<(u64, Key)>,
    held: BTreeMap<usize, Vec<Key>>,
}

impl Cache {
    fn touch(&mut self, key: Key) {
        let page = self.pages.get_mut(&key).unwrap();
        if page.refs == 0 {
            self.free.remove(&(page.freed, key));
            self.clock += 1;
            page.freed = self.clock;
            self.free.insert((page.freed, key));
        }
    }
}

impl Pages {
    /// Probe without acquiring anything. Only already-live hits save capacity.
    pub fn lookup(&self, names: &[usize], limit: u64) -> (Vec<Key>, u64) {
        let mut hits = Vec::new();
        let mut live = 0;
        if let Some(c) = &self.cache {
            for &name in names.iter().take((limit / BLOCK_TOKENS) as usize) {
                let Some((&key, page)) = c.pages.range((name, 0)..=(name, u64::MAX)).next() else {
                    break;
                };
                hits.push(key);
                live += u64::from(page.refs != 0);
            }
        }
        (hits, live)
    }

    pub fn stage(&mut self, names: &[usize]) -> u64 {
        let (hits, _) = self.lookup(names, u64::MAX);
        if let Some(c) = &mut self.cache {
            for &key in hits.iter().rev() {
                c.touch(key);
            }
        }
        hits.len() as u64 * BLOCK_TOKENS
    }

    pub fn reserve(&mut self, index: usize, names: &[usize], hits: Vec<Key>, end: u64, free: u64) {
        if self.cache.is_none() && names.is_empty() {
            return;
        }
        let c = self.cache.get_or_insert_with(Box::default);
        for &key in &hits {
            let page = c.pages.get_mut(&key).unwrap();
            if page.refs == 0 {
                c.free.remove(&(page.freed, key));
            }
            page.refs += 1;
        }
        // All other free slots are anonymous and are taken first.
        while c.free.len() as u64 > free {
            let (_, key) = c.free.pop_first().unwrap();
            c.pages.remove(&key);
        }
        if names.is_empty() {
            return;
        }
        let held = c.held.entry(index).or_insert(hits);
        for &name in names
            .iter()
            .take((end / BLOCK_TOKENS) as usize)
            .skip(held.len())
        {
            c.clock += 1;
            let key = (name, c.clock);
            c.pages.insert(key, Page { refs: 1, freed: 0 });
            held.push(key);
        }
    }

    pub fn release(&mut self, index: usize, tokens: u64) {
        let mut freed = tokens.div_ceil(BLOCK_TOKENS);
        if let Some(c) = &mut self.cache {
            for key in c.held.remove(&index).unwrap_or_default().into_iter().rev() {
                let page = c.pages.get_mut(&key).unwrap();
                page.refs -= 1;
                if page.refs == 0 {
                    c.touch(key);
                } else {
                    freed -= 1;
                }
            }
        }
        self.used -= freed;
    }
}

#[cfg(test)]
#[path = "../../tests/serving_helpers/prefix_pool.rs"]
mod tests;
