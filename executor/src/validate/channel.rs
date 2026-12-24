//! The channel table: service channels, and the lanes that control frames and stage notifies take.
//!
//! The Dispatch admission proof extracts these checks (`proofs/Proof/Time/roots.d/D1m`): they are
//! why a channel names declared ends on its own link, has a positive latency and is the only one
//! for its route. They return typed refusals, and `report` builds the messages.

use crate::{
    EventKind, FlowDescriptor, LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind,
    RemoteChannel, resolve_transition,
};

use super::ValidationError;
use super::route::link_at;
use super::structure::node_at;

/// The first rule that a channel breaks, in the order the rules are checked.
pub(super) enum Rule {
    /// The link is not in the table.
    Link,
    /// The channel does not start where its link does.
    Source,
    /// The target is not in the table.
    Target,
    /// The target's role has no handler for an arrival.
    Role,
    /// The channel emits something other than an arrival.
    Kind,
    /// An earlier channel serves the same link and target.
    Duplicate,
    /// No route takes the link to the target.
    Unrouted,
    /// The latency is zero.
    Zero,
    /// The latency exceeds this least delay of the packets that take the channel.
    Bound(u64),
}

/// The channel that breaks `rule`.
pub(super) struct Refusal {
    index: usize,
    rule: Rule,
}

/// Checks one channel. A `lane` was checked where it was claimed (`pfc::lane`, `credit::lane`,
/// [`notify_lanes`]), so only its link, target and event kind are checked here.
fn channel(
    nodes: &[NodeDescriptor],
    links: &[LinkDescriptor],
    channel: &RemoteChannel,
    lane: bool,
    claim: &mut impl FnMut(LinkId, NodeId) -> bool,
    bound: &mut impl FnMut(LinkId, NodeId) -> Option<Option<u64>>,
) -> Result<(), Rule> {
    let Some(link) = link_at(links, channel.link) else {
        return Err(Rule::Link);
    };
    if !lane && channel.source != link.source {
        return Err(Rule::Source);
    }
    let Some(target) = node_at(nodes, channel.target) else {
        return Err(Rule::Target);
    };
    if resolve_transition(target.kind, EventKind::RemoteArrival).is_none() {
        return Err(Rule::Role);
    }
    if channel.event_kind != EventKind::RemoteArrival {
        return Err(Rule::Kind);
    }
    if lane {
        return Ok(());
    }
    if !claim(channel.link, channel.target) {
        return Err(Rule::Duplicate);
    }
    let Some(bound) = bound(channel.link, channel.target) else {
        return Err(Rule::Unrouted);
    };
    if channel.min_delay_ns == 0 {
        return Err(Rule::Zero);
    }
    if let Some(bound) = bound {
        if channel.min_delay_ns > bound {
            return Err(Rule::Bound(bound));
        }
    }
    Ok(())
}

/// Checks the channels in table order. `claim` returns whether the route is new. `bound` returns
/// `None` for a route no packet can take, and otherwise the least delay if one is known: only a
/// route with a resident packet or a generator has one.
pub(super) fn check(
    nodes: &[NodeDescriptor],
    links: &[LinkDescriptor],
    channels: &[RemoteChannel],
    out_of_band: &impl Fn(usize) -> bool,
    claim: &mut impl FnMut(LinkId, NodeId) -> bool,
    bound: &mut impl FnMut(LinkId, NodeId) -> Option<Option<u64>>,
) -> Result<(), Refusal> {
    let mut index = 0;
    while index < channels.len() {
        let lane = out_of_band(index);
        if let Err(rule) = channel(nodes, links, &channels[index], lane, claim, bound) {
            return Err(Refusal { index, rule });
        }
        index += 1;
    }
    Ok(())
}

impl Refusal {
    pub(super) fn report(
        self,
        nodes: &[NodeDescriptor],
        links: &[LinkDescriptor],
        channels: &[RemoteChannel],
        out_of_band: &impl Fn(usize) -> bool,
    ) -> ValidationError {
        let index = self.index;
        let RemoteChannel {
            source,
            target,
            link,
            event_kind,
            min_delay_ns,
        } = channels[index];
        ValidationError::new(match self.rule {
            Rule::Link => format!("channel {index} references unknown link {link:?}"),
            Rule::Source => format!(
                "channel {index} source {source:?} does not match physical link {link:?} source {:?}",
                links[link.0 as usize].source,
            ),
            Rule::Target => format!("channel {index} names unknown target node {target:?}"),
            Rule::Role => format!(
                "channel {index} targets {:?} node {target:?}, which cannot receive RemoteArrival",
                nodes[target.0 as usize].kind
            ),
            Rule::Kind => format!(
                "channel {index} declares unsupported {event_kind:?}; packet links emit RemoteArrival"
            ),
            Rule::Duplicate => {
                let first = (0..index)
                    .find(|&prior| {
                        !out_of_band(prior)
                            && (channels[prior].link, channels[prior].target) == (link, target)
                    })
                    .expect("an earlier channel claimed the route");
                format!(
                    "channel {index} duplicates channel {first} for link {link:?} to node {target:?}"
                )
            }
            Rule::Unrouted => format!(
                "channel {index} references link {link:?} to node {target:?}, which has no possible route-selected packet emission"
            ),
            Rule::Zero => format!("channel {index} has zero min_delay_ns"),
            Rule::Bound(derived) => format!(
                "channel {index} declares min_delay_ns {min_delay_ns}, exceeding derived bound {derived} for link {link:?}"
            ),
        })
    }
}

/// The channels that join one host pair directly: how many, and the last one.
#[derive(Clone, Copy)]
pub(super) struct Found {
    count: usize,
    pub(super) index: usize,
}

/// The first host pair without exactly one lane, or the first lane of the wrong shape.
pub(super) enum LaneRefusal {
    Count { pair: usize, found: usize },
    Shape(usize),
}

impl LaneRefusal {
    pub(super) fn report(self, pairs: &[(NodeId, NodeId)]) -> ValidationError {
        ValidationError::new(match self {
            Self::Count { pair, found } => {
                let (source, target) = pairs[pair];
                format!(
                    "stage notifies from {source:?} to {target:?} need exactly one lane, found {found}"
                )
            }
            Self::Shape(index) => format!(
                "channel {index} is not a stage-notify lane: it must deliver RemoteArrival after a \
                 positive latency on a link no routed packet crosses"
            ),
        })
    }
}

/// Whether the channel has the ends of its link.
pub(super) fn direct(links: &[LinkDescriptor], channel: &RemoteChannel) -> bool {
    let Some(link) = link_at(links, channel.link) else {
        return false;
    };
    channel.source == link.source && channel.target == link.target
}

/// The direct channels of each host pair. `slot` returns a pair's position in `pairs`.
fn search(
    links: &[LinkDescriptor],
    channels: &[RemoteChannel],
    pairs: &[(NodeId, NodeId)],
    slot: &impl Fn(NodeId, NodeId) -> Option<usize>,
) -> Vec<Found> {
    let mut found = vec![Found { count: 0, index: 0 }; pairs.len()];
    let mut index = 0;
    while index < channels.len() {
        let channel = &channels[index];
        if direct(links, channel) {
            if let Some(pair) = slot(channel.source, channel.target) {
                let count = found[pair].count + 1;
                found[pair] = Found { count, index };
            }
        }
        index += 1;
    }
    found
}

/// Every pair has one direct channel, with the shape of a lane.
fn accept(
    channels: &[RemoteChannel],
    found: &[Found],
    routed: &impl Fn(LinkId, NodeId) -> bool,
) -> Result<(), LaneRefusal> {
    let mut pair = 0;
    while pair < found.len() {
        let Found { count, index } = found[pair];
        if count != 1 {
            return Err(LaneRefusal::Count { pair, found: count });
        }
        let channel = &channels[index];
        if channel.event_kind != EventKind::RemoteArrival
            || channel.min_delay_ns == 0
            || routed(channel.link, channel.target)
        {
            return Err(LaneRefusal::Shape(index));
        }
        pair += 1;
    }
    Ok(())
}

/// Finds the one lane of each host pair, checked in the order of `pairs`. `slot` returns a pair's
/// position, and `routed` returns whether a packet can take a link to a node.
pub(super) fn notify_lanes(
    links: &[LinkDescriptor],
    channels: &[RemoteChannel],
    pairs: &[(NodeId, NodeId)],
    slot: &impl Fn(NodeId, NodeId) -> Option<usize>,
    routed: &impl Fn(LinkId, NodeId) -> bool,
) -> Result<Vec<Found>, LaneRefusal> {
    if pairs.is_empty() {
        return Ok(Vec::new());
    }
    let found = search(links, channels, pairs, slot);
    accept(channels, &found, routed)?;
    Ok(found)
}

/// The first rule that the ends of a flow break.
pub(super) enum EndRefusal {
    Source,
    Target,
    Hosts(NodeKind, NodeKind),
}

impl EndRefusal {
    pub(super) fn report(self, flow: &FlowDescriptor) -> ValidationError {
        let id = flow.id;
        ValidationError::new(match self {
            Self::Source => format!("flow {id:?} names unknown source node {:?}", flow.source),
            Self::Target => format!("flow {id:?} names unknown target node {:?}", flow.target),
            Self::Hosts(source, target) => format!(
                "flow {id:?} endpoints must both be Host nodes, got {source:?} and {target:?}"
            ),
        })
    }
}

/// A flow joins two declared hosts.
pub(super) fn ends(nodes: &[NodeDescriptor], flow: &FlowDescriptor) -> Result<(), EndRefusal> {
    let Some(source) = node_at(nodes, flow.source) else {
        return Err(EndRefusal::Source);
    };
    let Some(target) = node_at(nodes, flow.target) else {
        return Err(EndRefusal::Target);
    };
    if source.kind != NodeKind::Host || target.kind != NodeKind::Host {
        return Err(EndRefusal::Hosts(source.kind, target.kind));
    }
    Ok(())
}

/// A stage notify crosses its host pair's lane out of band: it leaves its host and has no route.
pub(super) fn off_fabric(flow: &FlowDescriptor) -> bool {
    flow.source != flow.target && flow.route.is_empty() && flow.reverse_route.is_empty()
}
