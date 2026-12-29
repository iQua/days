//! Static dependency graph for the controlled link/priority pairs.
//! Every declared route contributes, including routes of stopped sources.
//! The residual positive degrees give the deterministic rejection detail.

use std::collections::{BTreeMap, BTreeSet};

use crate::{FlowDescriptor, LinkId, PacketDescriptor, PacketKind, PayloadId};

type Vertex = (LinkId, u8);
pub(in crate::validate) type Edges = BTreeMap<Vertex, BTreeSet<Vertex>>;
pub(in crate::validate) type Degrees = BTreeMap<Vertex, usize>;

pub(in crate::validate) fn first<'a>(
    mut next: impl FnMut() -> Option<&'a PacketDescriptor>,
    position: impl Fn(PayloadId) -> usize,
) -> usize {
    let mut first = usize::MAX;
    while let Some(packet) = next() {
        if let PacketKind::Feedback = packet.kind {
            let hop = position(packet.id);
            if hop < first {
                first = hop;
            }
        }
    }
    first
}

// Each map is initialized on the same set of controlled vertices.
pub(in crate::validate) trait Adjacency {
    fn controlled(&self, v: Vertex) -> bool;
    fn connect(&mut self, a: Vertex, b: Vertex) -> bool;
}

impl Adjacency for Edges {
    fn controlled(&self, v: Vertex) -> bool {
        self.contains_key(&v)
    }

    fn connect(&mut self, a: Vertex, b: Vertex) -> bool {
        self.get_mut(&a).expect("controlled source").insert(b)
    }
}

pub(in crate::validate) trait Counts {
    fn degree(&mut self, v: Vertex) -> &mut usize;
}

impl Counts for Degrees {
    fn degree(&mut self, v: Vertex) -> &mut usize {
        self.get_mut(&v).expect("controlled target")
    }
}

/// An arrival via hop j-1 can wait for service at j. Starting service
/// ends that dependency. Repeated hops across flows contribute one edge.
pub(in crate::validate) fn path(
    edges: &mut impl Adjacency,
    degrees: &mut impl Counts,
    route: &[LinkId],
    priority: u8,
    first: usize,
) {
    let mut j = if first == 0 { 1 } else { first };
    while j < route.len() {
        let a = (route[j - 1], priority);
        let b = (route[j], priority);
        if edges.controlled(a) && edges.controlled(b) && edges.connect(a, b) {
            *degrees.degree(b) += 1;
        }
        j += 1;
    }
}

pub(in crate::validate) fn declare(
    edges: &mut impl Adjacency,
    degrees: &mut impl Counts,
    flow: &FlowDescriptor,
    first_generic: impl FnOnce() -> usize,
) {
    path(edges, degrees, &flow.route, flow.priority, 0);
    path(
        edges,
        degrees,
        &flow.reverse_route,
        flow.feedback_priority,
        0,
    );
    if flow.priority != flow.feedback_priority {
        path(
            edges,
            degrees,
            &flow.reverse_route,
            flow.priority,
            first_generic(),
        );
    }
}

/// The whole credited link is one vertex, regardless of packet priority.
pub(in crate::validate) fn credit(
    edges: &mut impl Adjacency,
    degrees: &mut impl Counts,
    flow: &FlowDescriptor,
) {
    path(edges, degrees, &flow.route, 0, 0);
    path(edges, degrees, &flow.reverse_route, 0, 0);
}

trait Frontier {
    fn schedule(&mut self, v: Vertex);
    fn next(&mut self) -> Option<Vertex>;
}

impl Frontier for BTreeSet<Vertex> {
    fn schedule(&mut self, v: Vertex) {
        self.insert(v);
    }

    fn next(&mut self) -> Option<Vertex> {
        self.pop_first()
    }
}

fn seed(ready: &mut impl Frontier, mut rows: impl FnMut() -> Option<(Vertex, usize)>) {
    while let Some((v, degree)) = rows() {
        if degree == 0 {
            ready.schedule(v);
        }
    }
}

fn strip<I: FnMut() -> Option<Vertex>>(
    vertices: usize,
    ready: &mut impl Frontier,
    degrees: &mut impl Counts,
    outgoing: impl Fn(Vertex) -> I,
) -> bool {
    let mut visited = 0_usize;
    while let Some(v) = ready.next() {
        visited += 1;
        let mut next = outgoing(v);
        while let Some(w) = next() {
            let degree = degrees.degree(w);
            *degree -= 1;
            if *degree == 0 {
                ready.schedule(w);
            }
        }
    }
    visited == vertices
}

pub(in crate::validate) fn solve(edges: &Edges, degrees: &mut Degrees) -> bool {
    let mut ready = BTreeSet::new();
    let mut rows = degrees.iter();
    seed(&mut ready, || rows.next().map(|(&v, &n)| (v, n)));
    strip(degrees.len(), &mut ready, degrees, |v| {
        let mut neighbors = edges[&v].iter();
        move || neighbors.next().copied()
    })
}

#[cfg(test)]
mod tests;
