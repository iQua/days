//! The route rule: a flow's route is a chain of links that visits each physical node once.
//!
//! The Dispatch proof extracts [`check`] (`proofs/Proof/Time/roots.d/D1h`): it is why a packet
//! never returns to a logical process. The messages are built only on the error path, by `report`.

use crate::{
    FlowDescriptor, LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind, SimulationImage,
    SwitchState, TimeError,
};

use super::structure::node_at;
use super::{PhysicalLocation, ValidationError};

/// The first rule that a route breaks, in the order the rules are checked at each step.
pub(super) enum Rule {
    /// The link is not in the table. Checked for the whole route first.
    Unknown,
    /// The link does not start where the last one led.
    Source,
    /// The next link starts at a different physical node.
    Detour,
    /// The last link misses the terminal.
    End,
    /// The link reaches a physical node that the route has visited.
    Revisit,
    /// The next link starts at a host. So a later step needs no check of its own source.
    Interior,
}

/// The step that breaks `rule`.
pub(super) struct Refusal {
    step: usize,
    rule: Rule,
}

/// The physical node of a logical process: a host itself, or the switch of a port.
pub(super) fn location(
    nodes: &[NodeDescriptor],
    switches: &[SwitchState],
    id: NodeId,
) -> PhysicalLocation {
    let node = node_at(nodes, id).expect("link and flow validation established the node");
    match node.kind {
        NodeKind::Host => PhysicalLocation::Host(id),
        NodeKind::Switch => {
            PhysicalLocation::Switch(switches[node.state_slot as usize].physical_switch)
        }
    }
}

pub(super) fn link_at(links: &[LinkDescriptor], id: LinkId) -> Option<&LinkDescriptor> {
    let index = id.0 as usize;
    if index as u64 == id.0 && index < links.len() && links[index].id == id {
        Some(&links[index])
    } else {
        None
    }
}

fn forwards(nodes: &[NodeDescriptor], id: NodeId) -> bool {
    let node = node_at(nodes, id).expect("link validation established every route source");
    matches!(node.kind, NodeKind::Switch)
}

/// Where step `step` of the route leads: the logical process that starts the next link, or the
/// terminal.
pub(super) fn direct_target(
    links: &[LinkDescriptor],
    path: &[LinkId],
    step: usize,
    terminal: NodeId,
) -> NodeId {
    if step + 1 < path.len() {
        let next = link_at(links, path[step + 1]);
        next.expect("route links were resolved before validation")
            .source
    } else {
        terminal
    }
}

/// Why a hop has no usable delay.
pub(super) enum HopError {
    /// The link cannot carry the packet in a representable time.
    Delay(TimeError),
    /// The sum of the delays up to this hop is not representable.
    Total,
}

/// Passes each hop of `path` to `note`: its link, the logical process behind it, the delay of
/// `bytes` on the link, and `live`. A channel for that hop needs a delay no greater than this one,
/// and a `live` hop needs a channel. With `bounded` the sum of the delays must be representable.
/// For a shortened frame, skip the report on the host link, which carried the original data.
#[allow(clippy::too_many_arguments)]
pub(super) fn delays(
    links: &[LinkDescriptor],
    path: &[LinkId],
    terminal: NodeId,
    bytes: u64,
    live: bool,
    bounded: bool,
    skip: Option<NodeId>,
    note: &mut impl FnMut(LinkId, NodeId, u64, bool),
) -> Result<(), (LinkId, HopError)> {
    let mut step = 0;
    let mut total = 0_u64;
    while step < path.len() {
        let link = link_at(links, path[step]).expect("route links were resolved before validation");
        let delay = match link.delay_ns(bytes) {
            Ok(delay) => delay,
            Err(error) => return Err((link.id, HopError::Delay(error))),
        };
        if bounded {
            let Some(sum) = total.checked_add(delay) else {
                return Err((link.id, HopError::Total));
            };
            total = sum;
        }
        if skip != Some(link.source) {
            note(
                link.id,
                direct_target(links, path, step, terminal),
                delay,
                live,
            );
        }
        step += 1;
    }
    Ok(())
}

/// One step from `source`: the physical node and the logical process it leads to.
#[allow(clippy::too_many_arguments)]
fn hop(
    links: &[LinkDescriptor],
    nodes: &[NodeDescriptor],
    switches: &[SwitchState],
    path: &[LinkId],
    step: usize,
    source: NodeId,
    terminal: NodeId,
    visited: &[PhysicalLocation],
) -> Result<(PhysicalLocation, NodeId), Rule> {
    let link = link_at(links, path[step]).expect("route links were resolved before validation");
    if link.source != source {
        return Err(Rule::Source);
    }
    let last = step + 1 == path.len();
    let target = direct_target(links, path, step, terminal);
    let place = location(nodes, switches, link.target);
    if !last && place != location(nodes, switches, target) {
        return Err(Rule::Detour);
    }
    if last && link.target != terminal {
        return Err(Rule::End);
    }
    if seen(visited, place) {
        return Err(Rule::Revisit);
    }
    if !last && !forwards(nodes, target) {
        return Err(Rule::Interior);
    }
    Ok((place, target))
}

fn seen(visited: &[PhysicalLocation], place: PhysicalLocation) -> bool {
    let mut index = 0;
    while index < visited.len() && visited[index] != place {
        index += 1;
    }
    index < visited.len()
}

/// The links of `path` lead from `start` to `terminal` through switches, and no physical node is
/// visited twice.
pub(super) fn check(
    links: &[LinkDescriptor],
    nodes: &[NodeDescriptor],
    switches: &[SwitchState],
    path: &[LinkId],
    start: NodeId,
    terminal: NodeId,
) -> Result<(), Refusal> {
    let mut step = 0;
    while step < path.len() && link_at(links, path[step]).is_some() {
        step += 1;
    }
    if step < path.len() {
        let rule = Rule::Unknown;
        return Err(Refusal { step, rule });
    }
    let mut visited = Vec::with_capacity(path.len() + 1);
    visited.push(location(nodes, switches, start));
    let mut source = start;
    let mut broken = None;
    let mut step = 0;
    while step < path.len() {
        match hop(
            links, nodes, switches, path, step, source, terminal, &visited,
        ) {
            Ok((place, target)) => {
                visited.push(place);
                source = target;
                step += 1;
            }
            Err(rule) => {
                broken = Some(rule);
                break;
            }
        }
    }
    match broken {
        Some(rule) => Err(Refusal { step, rule }),
        None => Ok(()),
    }
}

impl Refusal {
    pub(super) fn report(
        self,
        image: &SimulationImage,
        flow: &FlowDescriptor,
        path: &[LinkId],
        start: NodeId,
        terminal: NodeId,
        label: &str,
    ) -> ValidationError {
        let (links, nodes, step) = (&image.links, &image.nodes, self.step);
        let (id, link_id) = (flow.id, path[step]);
        let Some(link) = link_at(links, link_id) else {
            return ValidationError::new(format!(
                "flow {id:?} {label} step {step} references unknown link {link_id:?}"
            ));
        };
        let node = |id| node_at(nodes, id).expect("link validation established the node");
        let next = || direct_target(links, path, step, terminal);
        ValidationError::new(match self.rule {
            Rule::Unknown => unreachable!("the link is in the table"),
            Rule::Source => {
                let expected = if step == 0 {
                    start
                } else {
                    direct_target(links, path, step - 1, terminal)
                };
                format!(
                    "flow {id:?} {label} step {step} link {:?} starts at {:?}, expected {expected:?}",
                    link.id, link.source,
                )
            }
            Rule::Detour => format!(
                "flow {id:?} {label} step {step} physical link {:?} reaches {:?}, but next egress LP {:?} belongs to a different physical node",
                link.id,
                link.target,
                next(),
            ),
            Rule::End => format!(
                "flow {id:?} {label} ends at node {:?}, expected {terminal:?}",
                link.target,
            ),
            Rule::Revisit => format!(
                "flow {id:?} {label} revisits physical node {:?} at step {step}",
                link.target,
            ),
            Rule::Interior => {
                let interior = node(next());
                format!(
                    "flow {id:?} {label} reaches interior {:?} node {:?} at step {step}; only Switch nodes may forward",
                    interior.kind, interior.id,
                )
            }
        })
    }
}

#[cfg(test)]
mod tests;
