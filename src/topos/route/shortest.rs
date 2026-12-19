//! Certify each search result against the original, undirected switch graph.
//! The search, worker assignments and layout hint may propose anything. A walk
//! gives an upper bound. Unit-slope labels give the matching lower bound.

use std::collections::VecDeque;

use petgraph::graph::{NodeIndex, UnGraph};

#[cfg(test)]
mod tests;

pub(super) trait Vertex {
    fn id(&self) -> usize;
}

impl Vertex for NodeIndex {
    fn id(&self) -> usize {
        self.index()
    }
}

/// The petgraph boundary. The first five methods describe one immutable graph.
/// No accuracy assumption is needed for the proposed labels.
pub(super) trait Network {
    fn node_count(&self) -> usize;
    fn edge_count(&self) -> usize;
    fn edge(&self, index: usize) -> (usize, usize);
    fn linked(&self, a: usize, b: usize) -> bool;
    fn neighbors(&self, v: usize) -> Vec<usize>;
    fn propose(&self, source: usize, goal: usize, step: usize) -> Vec<usize>;
}

impl Network for UnGraph<usize, ()> {
    fn node_count(&self) -> usize {
        self.node_count()
    }

    fn edge_count(&self) -> usize {
        self.edge_count()
    }

    fn edge(&self, index: usize) -> (usize, usize) {
        let edge = &self.raw_edges()[index];
        (edge.source().index(), edge.target().index())
    }

    fn linked(&self, a: usize, b: usize) -> bool {
        self.contains_edge(NodeIndex::new(a), NodeIndex::new(b))
    }

    fn neighbors(&self, v: usize) -> Vec<usize> {
        let mut list = self
            .neighbors(NodeIndex::new(v))
            .map(NodeIndex::index)
            .collect::<Vec<_>>();
        list.sort_unstable();
        list.dedup();
        list
    }

    // Breadth-first distances capped at the candidate cost. With step zero,
    // the reached component has label zero and every other vertex has label one.
    fn propose(&self, source: usize, goal: usize, step: usize) -> Vec<usize> {
        let mut labels = vec![goal; self.node_count()];
        labels[source] = 0;
        let mut queue = VecDeque::from([NodeIndex::new(source)]);
        while let Some(u) = queue.pop_front() {
            let next = labels[u.index()] + step;
            if next < goal {
                for v in self.neighbors(u) {
                    if labels[v.index()] == goal {
                        labels[v.index()] = next;
                        queue.push_back(v);
                    }
                }
            }
        }
        labels
    }
}

fn walk<N: Vertex>(net: &impl Network, s: usize, t: usize, path: &[N]) -> bool {
    if path.is_empty() || path[0].id() != s {
        return false;
    }
    let size = net.node_count();
    let mut prior = s;
    let mut i = 1;
    while i < path.len() {
        let v = path[i].id();
        if v >= size {
            return false;
        }
        i += 1;
        // On a star, test both hops from the leaves.
        let linked = if i == path.len() {
            net.linked(v, prior)
        } else {
            net.linked(prior, v)
        };
        if !linked {
            return false;
        }
        prior = v;
    }
    prior == t
}

// For at most three hops, exclude all shorter walks with local adjacency tests.
fn near(net: &impl Network, s: usize, t: usize, hops: usize) -> bool {
    if hops == 0 {
        return s == t;
    }
    if s == t {
        return false;
    }
    if hops == 1 {
        return true;
    }
    if net.linked(s, t) {
        return false;
    }
    if hops == 2 {
        return true;
    }
    let neighbors = net.neighbors(s);
    let mut i = 0;
    while i < neighbors.len() {
        // Scan each distinct neighbor's list once, even at a high-degree target.
        if net.linked(neighbors[i], t) {
            return false;
        }
        i += 1;
    }
    true
}

fn gap_exceeds(a: usize, b: usize, step: usize) -> bool {
    if a > b { a - b > step } else { b - a > step }
}

fn labels_ok(
    net: &impl Network,
    s: usize,
    t: usize,
    goal: usize,
    step: usize,
    labels: &[usize],
) -> bool {
    if labels.len() != net.node_count() || labels[s] != 0 || labels[t] != goal {
        return false;
    }
    let count = net.edge_count();
    let mut i = 0;
    while i < count {
        let (a, b) = net.edge(i);
        if gap_exceeds(labels[a], labels[b], step) {
            return false;
        }
        i += 1;
    }
    true
}

fn general(net: &impl Network, s: usize, t: usize, goal: usize, step: usize) -> bool {
    let labels = net.propose(s, goal, step);
    labels_ok(net, s, t, goal, step, &labels)
}

// A single scan certifies the tier constraints used by every pod label.
// Leaf links stay in their pod. All other links join aggregation to core.
fn tier_edge(e: usize, w: usize, a: usize, b: usize) -> bool {
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    if lo < e {
        hi >= e && hi - e < e && lo / w == (hi - e) / w
    } else {
        lo - e < e && hi - e >= e
    }
}

fn layout(net: &impl Network, e: usize, w: usize) -> bool {
    if w == 0 {
        return false;
    }
    let count = net.edge_count();
    let mut i = 0;
    while i < count {
        let (a, b) = net.edge(i);
        if !tier_edge(e, w, a, b) {
            return false;
        }
        i += 1;
    }
    true
}

// Distances from a leaf in a complete pod fabric, still lower bounds with links missing.
fn pod_label(e: usize, w: usize, s: usize, v: usize) -> usize {
    if v < e {
        if v == s {
            0
        } else if v / w == s / w {
            2
        } else {
            4
        }
    } else if v - e < e {
        if (v - e) / w == s / w { 1 } else { 3 }
    } else {
        2
    }
}

fn valid<N: Vertex>(
    net: &impl Network,
    s: usize,
    t: usize,
    candidate: &Option<Vec<N>>,
    e: usize,
    w: usize,
) -> bool {
    let size = net.node_count();
    if s >= size || t >= size {
        return false;
    }
    let Some(path) = candidate else {
        return general(net, s, t, 1, 0);
    };
    if !walk(net, s, t, path) {
        return false;
    }
    let hops = path.len() - 1;
    if w > 0 && s < e && pod_label(e, w, s, t) == hops {
        return true;
    }
    if hops <= 3 {
        near(net, s, t, hops)
    } else {
        general(net, s, t, hops, 1)
    }
}

/// Outer None refuses a bad certificate. Inner None certifies disconnection.
pub(super) fn publish_one<N: Vertex>(
    net: &impl Network,
    start: &N,
    end: &N,
    candidate: Option<Vec<N>>,
    e: usize,
    w: usize,
) -> Option<Option<Vec<N>>> {
    let width = if layout(net, e, w) { w } else { 0 };
    if valid(net, start.id(), end.id(), &candidate, e, width) {
        Some(candidate)
    } else {
        None
    }
}

fn same_path<N: Vertex>(a: &[N], b: &[N]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut k = 0;
    while k < a.len() {
        if a[k].id() != b[k].id() {
            return false;
        }
        k += 1;
    }
    true
}

// A worker can clone a route across a long run of equal endpoint pairs. Reuse
// the previous certificate only after checking both endpoints and every hop.
fn repeated<N: Vertex>(requests: &[(N, N)], routes: &[Option<Vec<N>>], i: usize) -> bool {
    if i == 0 {
        return false;
    }
    let j = i - 1;
    if requests[i].0.id() != requests[j].0.id() || requests[i].1.id() != requests[j].1.id() {
        return false;
    }
    match (&routes[i], &routes[j]) {
        (None, None) => true,
        (Some(a), Some(b)) => same_path(a, b),
        _ => false,
    }
}

/// Check the joined results in submission order before publishing any worker output.
pub(super) fn publish<N: Vertex>(
    net: &impl Network,
    requests: &[(N, N)],
    routes: Vec<Option<Vec<N>>>,
    e: usize,
    w: usize,
) -> Option<Vec<Option<Vec<N>>>> {
    if requests.len() != routes.len() {
        return None;
    }
    let width = if layout(net, e, w) { w } else { 0 };
    let mut i = 0;
    while i < requests.len() {
        let (start, end) = &requests[i];
        if !repeated(requests, &routes, i)
            && !valid(net, start.id(), end.id(), &routes[i], e, width)
        {
            return None;
        }
        i += 1;
    }
    Some(routes)
}
