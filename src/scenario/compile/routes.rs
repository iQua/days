//! Physical routes of the routed flows.
//!
//! A switch path becomes the directed links from the source host up to the first switch, across
//! every switch hop and down from the last switch to the target host. Under the SimAI policy each
//! routed flow is one SimAI message: its source port comes from a counter per ordered host pair,
//! the source ASW hashes the data tuple to pick a PSW ([`RailProfile::data_psw`]) and the target
//! ASW hashes the swapped tuple for the feedback ([`RailProfile::feedback_psw`]). GPUs on one ASW
//! skip the PSW. Canonical flow order stands in for runtime issue order. Under the fat-tree
//! policy each routed flow takes the equal-cost path its semantic hash selects
//! ([`fat_tree::select`]), and its feedback takes that path reversed.

use crate::scenario::ids::{LinkKey, PhysicalNodeKey};
use crate::topos::build::TopologyProfile;
use crate::topos::rail::RailProfile;
use crate::topos::route::fat_tree::{self, Graph};

/// Dense identities of the fabric's directed links.
pub(super) trait Links {
    type Id;
    fn link(&self, key: LinkKey) -> Self::Id;
}

/// A switch on a path, named by its topology index.
pub(super) trait Switch {
    fn index(&self) -> u64;
}

impl Switch for u32 {
    fn index(&self) -> u64 {
        u64::from(*self)
    }
}

impl Switch for usize {
    fn index(&self) -> u64 {
        *self as u64
    }
}

/// The links of a route from host `source` through the nonempty `switches` to host `target`.
pub(super) fn image_route<L: Links, S: Switch>(
    links: &L,
    source: u64,
    target: u64,
    switches: &[S],
) -> Vec<L::Id> {
    let mut route = Vec::with_capacity(switches.len() + 1);
    route.push(links.link(LinkKey {
        source: PhysicalNodeKey::Host(source),
        target: PhysicalNodeKey::Switch(switches[0].index()),
    }));
    let mut hop = 1;
    while hop < switches.len() {
        route.push(links.link(LinkKey {
            source: PhysicalNodeKey::Switch(switches[hop - 1].index()),
            target: PhysicalNodeKey::Switch(switches[hop].index()),
        }));
        hop += 1;
    }
    route.push(links.link(LinkKey {
        source: PhysicalNodeKey::Switch(switches[switches.len() - 1].index()),
        target: PhysicalNodeKey::Host(target),
    }));
    route
}

/// The canonical flows, as the SimAI router reads them.
pub(super) trait Flows {
    fn count(&self) -> usize;
    /// Whether flow `index` crosses the fabric. Compute stages and local notifications do not.
    fn routed(&self, index: usize) -> bool;
    /// The source host of flow `index`.
    fn source(&self, index: usize) -> u64;
    /// The target host of flow `index`.
    fn target(&self, index: usize) -> u64;
}

/// The number of messages each ordered host pair has sent, zero for a pair never seen.
pub(super) trait Ordinals {
    fn get(&self, source: u64, target: u64) -> u64;
    fn put(&mut self, source: u64, target: u64, ordinal: u64);
}

/// The forward and feedback routes of one flow.
pub(super) type Routes<I> = (Vec<I>, Vec<I>);

/// Receives the routes of each routed flow, by flow index.
pub(super) trait Routed<I> {
    fn set(&mut self, index: usize, forward: Vec<I>, feedback: Vec<I>);
}

/// The attachment switches and ECMP hashes of the canonical flows, as the fat-tree router reads
/// them.
pub(super) trait Hashes {
    /// The switch host `host` attaches to.
    fn switch(&self, host: u64) -> usize;
    /// The ECMP hash of flow `index`.
    fn hash(&self, index: usize) -> u64;
}

/// Why an ECMP policy cannot route a workload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Refusal {
    /// The topology is not the SpectrumX rail fabric.
    NotRail,
    /// A routed flow has an endpoint that is not a GPU of the fabric.
    Endpoint,
    /// The switch graph is not a k-ary fat tree.
    NotFatTree,
    /// Routed flow `index` has an endpoint that is not on an edge switch of the fat tree.
    Unreachable(usize),
}

/// Routes every flow that crosses the fabric, in flow order, and hands its forward and feedback
/// routes to `routed`. Other flows keep their empty routes and take no source port.
/// `ordinals` counts the messages per ordered pair before and after.
pub(super) fn simai<F: Flows + ?Sized, O: Ordinals, L: Links, R: Routed<L::Id> + ?Sized>(
    profile: TopologyProfile,
    flows: &F,
    ordinals: &mut O,
    links: &L,
    routed: &mut R,
) -> Result<(), Refusal> {
    let TopologyProfile::Rail(rail) = profile else {
        return Err(Refusal::NotRail);
    };
    let count = flows.count();
    let mut index = 0;
    while index < count {
        if flows.routed(index) {
            let source = flows.source(index);
            let target = flows.target(index);
            let (forward, feedback) = simai_message(&rail, ordinals, links, source, target)?;
            routed.set(index, forward, feedback);
        }
        index += 1;
    }
    Ok(())
}

/// The forward and feedback routes of the next message from GPU `source` to GPU `target`.
fn simai_message<O: Ordinals, L: Links>(
    rail: &RailProfile,
    ordinals: &mut O,
    links: &L,
    source: u64,
    target: u64,
) -> Result<Routes<L::Id>, Refusal> {
    if source >= rail.gpus as u64 || target >= rail.gpus as u64 {
        return Err(Refusal::Endpoint);
    }
    let ordinal = ordinals.get(source, target);
    // SimAI's port counter wraps at 2^16, which divides 2^64.
    ordinals.put(source, target, ordinal.wrapping_add(1));
    let sport = RailProfile::simai_sport(ordinal);
    let (gpu, peer) = (source as u32, target as u32);
    let (source_asw, target_asw) = (rail.asw_of(gpu), rail.asw_of(peer));
    Ok((
        psw_route(
            rail,
            links,
            source,
            target,
            source_asw,
            rail.data_psw(gpu, peer, sport),
            target_asw,
        ),
        psw_route(
            rail,
            links,
            target,
            source,
            target_asw,
            rail.feedback_psw(gpu, peer, sport),
            source_asw,
        ),
    ))
}

/// The links from host `source` to host `target` through ASW `from`, then PSW `psw` and ASW
/// `to`, or through ASW `from` alone.
fn psw_route<L: Links>(
    rail: &RailProfile,
    links: &L,
    source: u64,
    target: u64,
    from: u32,
    psw: Option<u32>,
    to: u32,
) -> Vec<L::Id> {
    match psw {
        None => image_route(links, source, target, &[from]),
        Some(psw) => image_route(links, source, target, &[from, rail.psw_index(psw), to]),
    }
}

/// Routes every flow that crosses the fabric, in flow order, on the fat tree `graph`, and hands
/// its forward and feedback routes to `routed`. The forward route follows the switch path
/// [`fat_tree::select`] picks with the flow's hash. The feedback route follows it reversed. Other
/// flows keep their empty routes.
pub(super) fn fat_tree<
    G: Graph,
    F: Flows + ?Sized,
    H: Hashes + ?Sized,
    L: Links,
    R: Routed<L::Id> + ?Sized,
>(
    graph: &G,
    flows: &F,
    hashes: &H,
    links: &L,
    routed: &mut R,
) -> Result<(), Refusal> {
    let Some((leaves, width, _)) = fat_tree::shape(graph) else {
        return Err(Refusal::NotFatTree);
    };
    let count = flows.count();
    let mut index = 0;
    while index < count {
        if flows.routed(index) {
            let source = flows.source(index);
            let target = flows.target(index);
            let Some(path) = fat_tree::select(
                leaves,
                width,
                hashes.switch(source),
                hashes.switch(target),
                hashes.hash(index),
            ) else {
                return Err(Refusal::Unreachable(index));
            };
            let forward = image_route(links, source, target, &path);
            let feedback = image_route(links, target, source, &reversed(&path));
            routed.set(index, forward, feedback);
        }
        index += 1;
    }
    Ok(())
}

/// `path` from its last switch to its first.
fn reversed(path: &[usize]) -> Vec<usize> {
    let mut reverse = Vec::with_capacity(path.len());
    let mut position = path.len();
    while position > 0 {
        position -= 1;
        reverse.push(path[position]);
    }
    reverse
}
