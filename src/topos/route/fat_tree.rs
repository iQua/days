//! The k-ary fat tree's shape and its equal-cost paths.
//!
//! A k-ary fat tree has `k` pods of `k/2` edge and `k/2` aggregation switches and a `k/2 × k/2`
//! core grid. Its switches are numbered edge, aggregation, core: edge switch `i` of pod `p` is
//! `p·(k/2) + i`, aggregation switch `g` of pod `p` is `k²/2 + p·(k/2) + g` and core `(g, c)` is
//! `k² + g·(k/2) + c`. Every edge switch links every aggregation switch of its pod, and
//! aggregation switch `g` of every pod links row `g` of the core grid. Any switch graph with
//! exactly these switches and cables qualifies, in any cable order and orientation.

use petgraph::graph::{NodeIndex, UnGraph};

/// The reads of one immutable switch graph.
pub(crate) trait Graph {
    fn node_count(&self) -> usize;
    fn edge_count(&self) -> usize;
    /// Whether a cable joins switches `a` and `b`, in either orientation.
    fn linked(&self, a: usize, b: usize) -> bool;
}

impl Graph for UnGraph<usize, ()> {
    fn node_count(&self) -> usize {
        self.node_count()
    }

    fn edge_count(&self) -> usize {
        self.edge_count()
    }

    fn linked(&self, a: usize, b: usize) -> bool {
        self.contains_edge(NodeIndex::new(a), NodeIndex::new(b))
    }
}

/// The even `k` with `k² = square`, if there is one.
fn even_root(square: usize) -> Option<usize> {
    let mut k: usize = 0;
    loop {
        match k.checked_mul(k) {
            Some(k_squared) if k_squared < square => k += 2,
            Some(k_squared) if k_squared == square => return Some(k),
            _ => return None,
        }
    }
}

/// The fat tree `graph` is, as `(edge switches, switches per pod, pods)`: `(k²/2, k/2, k)`.
///
/// The switch count `5k²/4` names the only candidate `k`. The graph then qualifies when it has
/// exactly `k³/2` cables and every cable of the k-ary fat tree is one of them.
pub(crate) fn shape(graph: &impl Graph) -> Option<(usize, usize, usize)> {
    let nodes = graph.node_count();
    if nodes == 0 || !nodes.is_multiple_of(5) {
        return None;
    }
    let leaves = nodes / 5 * 2;
    match even_root(2 * leaves) {
        Some(k) => match leaves.checked_mul(k) {
            Some(cables) if cables == graph.edge_count() && cabled(graph, leaves, k / 2) => {
                Some((leaves, k / 2, k))
            }
            _ => None,
        },
        None => None,
    }
}

/// Whether every edge and aggregation switch links each of its uplinks, on the fat tree with
/// `leaves` edge switches and pods of `width`.
fn cabled(graph: &impl Graph, leaves: usize, width: usize) -> bool {
    let mut switch = 0;
    while switch < 2 * leaves {
        if !uplinked(graph, switch, first_uplink(leaves, width, switch), width) {
            return false;
        }
        switch += 1;
    }
    true
}

/// The first of the `width` consecutive uplinks of edge or aggregation switch `switch`: the first
/// aggregation switch of an edge switch's pod, or the first core of an aggregation switch's row.
fn first_uplink(leaves: usize, width: usize, switch: usize) -> usize {
    if switch < leaves {
        leaves + switch / width * width
    } else {
        2 * leaves + (switch - leaves) % width * width
    }
}

/// Whether switch `from` links each of the `width` switches from `first` on.
fn uplinked(graph: &impl Graph, from: usize, first: usize, width: usize) -> bool {
    let mut offset = 0;
    while offset < width {
        if !graph.linked(from, first + offset) {
            return false;
        }
        offset += 1;
    }
    true
}

/// The equal-cost switch path of a flow with hash `hash` from edge switch `source` to edge switch
/// `target`, on the fat tree with `leaves` edge switches and pods of `width`. `None` when an
/// endpoint is not an edge switch.
///
/// The source picks aggregation switch `a = hash mod width` of its pod. Within a pod the path is
/// `source -> agg(pod, a) -> target`. Across pods that switch picks core `(a, c)` with
/// `c = (hash >> 32) mod width`, the only core group connected to aggregation switch `a`, and the
/// core descends through aggregation switch `a` of the target's pod. Two flows on one edge switch
/// use that switch alone.
pub(crate) fn select(
    leaves: usize,
    width: usize,
    source: usize,
    target: usize,
    hash: u64,
) -> Option<Vec<usize>> {
    if source >= leaves || target >= leaves {
        return None;
    }
    let (source_pod, target_pod) = (source / width, target / width);
    let hops = if source == target {
        1
    } else if source_pod == target_pod {
        3
    } else {
        5
    };
    let mut path = Vec::with_capacity(hops);
    path.push(source);
    if source != target {
        let groups = width as u64;
        let group = (hash % groups) as usize;
        path.push(leaves + source_pod * width + group);
        if source_pod != target_pod {
            let core = ((hash >> 32) % groups) as usize;
            path.push(2 * leaves + group * width + core);
            path.push(leaves + target_pod * width + group);
        }
        path.push(target);
    }
    Some(path)
}
