//! The switch ports: one queue for each switch LP, on a link that starts there. Under adaptive
//! routing it has one queue for each such link.
//!
//! The Dispatch proofs extract [`check`] (`proofs/Proof/Time/roots.d/D1j`).

use crate::{LinkDescriptor, LinkId, NodeDescriptor, NodeKind, SwitchQueueState, SwitchState};

use super::ValidationError;
use super::route::link_at;

/// The first rule that a port breaks, in the order the rules are checked.
enum Rule<E> {
    /// The LP has more than one queue.
    Queues,
    /// Under adaptive routing, a link that starts at the LP has no queue, or the queues are not in
    /// the order of their links.
    Links,
    MixedMarking,
    NoLink(usize),
    UnknownLink(usize),
    /// The link starts at another node.
    Source(usize),
    /// A refusal of one of the caller's checks.
    Body(E),
}

/// The switch node, by index, whose port breaks `rule`.
pub(super) struct Refusal<E> {
    node: usize,
    rule: Rule<E>,
}

fn queue<E>(
    links: &[LinkDescriptor],
    owner: &NodeDescriptor,
    index: usize,
    queue: &SwitchQueueState,
    room: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState) -> Result<(), E>,
    claim: &mut impl FnMut(&NodeDescriptor, LinkId) -> Result<(), E>,
    service: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState, LinkId) -> Result<(), E>,
) -> Result<(), Rule<E>> {
    if let Err(error) = room(owner, index, queue) {
        return Err(Rule::Body(error));
    }
    let Some(id) = queue.egress_link else {
        return Err(Rule::NoLink(index));
    };
    if let Err(error) = claim(owner, id) {
        return Err(Rule::Body(error));
    }
    let Some(link) = link_at(links, id) else {
        return Err(Rule::UnknownLink(index));
    };
    if link.source != owner.id {
        return Err(Rule::Source(index));
    }
    match service(owner, index, queue, id) {
        Ok(()) => Ok(()),
        Err(error) => Err(Rule::Body(error)),
    }
}

fn port<E>(
    links: &[LinkDescriptor],
    switches: &[SwitchState],
    owner: &NodeDescriptor,
    room: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState) -> Result<(), E>,
    claim: &mut impl FnMut(&NodeDescriptor, LinkId) -> Result<(), E>,
    service: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState, LinkId) -> Result<(), E>,
) -> Result<(), Rule<E>> {
    let queues = &switches[owner.state_slot as usize].queues;
    if queues.len() != 1 {
        return Err(Rule::Queues);
    }
    let mut index = 0;
    while index < queues.len() {
        queue(links, owner, index, &queues[index], room, claim, service)?;
        index += 1;
    }
    Ok(())
}

/// The number of queues of each switch if they are those of the links that start there, in the
/// order of the links. Otherwise the first LP with a link that breaks this.
fn outgoing(
    nodes: &[NodeDescriptor],
    links: &[LinkDescriptor],
    switches: &[SwitchState],
) -> Result<Vec<usize>, usize> {
    let mut counts = vec![0; switches.len()];
    let mut index = 0;
    while index < links.len() {
        let source = links[index].source.0 as usize;
        if matches!(nodes[source].kind, NodeKind::Switch) {
            let slot = nodes[source].state_slot as usize;
            let queues = &switches[slot].queues;
            let count = counts[slot];
            if count >= queues.len() || queues[count].egress_link != Some(links[index].id) {
                return Err(source);
            }
            counts[slot] = count + 1;
        }
        index += 1;
    }
    Ok(counts)
}

/// As [`check`] under adaptive routing, where a switch LP has every port of its switch.
pub(super) fn check_switches<E>(
    nodes: &[NodeDescriptor],
    links: &[LinkDescriptor],
    switches: &[SwitchState],
    room: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState) -> Result<(), E>,
    claim: &mut impl FnMut(&NodeDescriptor, LinkId) -> Result<(), E>,
    service: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState, LinkId) -> Result<(), E>,
) -> Result<(), Refusal<E>> {
    let counts = match outgoing(nodes, links, switches) {
        Ok(counts) => counts,
        Err(node) => {
            return Err(Refusal {
                node,
                rule: Rule::Links,
            });
        }
    };
    let mut node = 0;
    while node < nodes.len() {
        if matches!(nodes[node].kind, NodeKind::Switch) {
            let owner = &nodes[node];
            if let Err(rule) = every_port(links, switches, &counts, owner, room, claim, service) {
                return Err(Refusal { node, rule });
            }
        }
        node += 1;
    }
    Ok(())
}

fn marks_on_arrival(queues: &[SwitchQueueState]) -> bool {
    let mut i = 0;
    while i < queues.len() {
        if matches!(queues[i].drop_mark, crate::DropMarkPolicy::EcnRamp(_)) {
            return true;
        }
        i += 1;
    }
    false
}

fn every_port<E>(
    links: &[LinkDescriptor],
    switches: &[SwitchState],
    counts: &[usize],
    owner: &NodeDescriptor,
    room: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState) -> Result<(), E>,
    claim: &mut impl FnMut(&NodeDescriptor, LinkId) -> Result<(), E>,
    service: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState, LinkId) -> Result<(), E>,
) -> Result<(), Rule<E>> {
    let slot = owner.state_slot as usize;
    let queues = &switches[slot].queues;
    if counts[slot] != queues.len() {
        return Err(Rule::Links);
    }
    // A checkpoint must retain the switch's single marking point. Tail drop never marks.
    if crate::image::marks_at_departure(queues) && marks_on_arrival(queues) {
        return Err(Rule::MixedMarking);
    }
    let mut index = 0;
    while index < queues.len() {
        queue(links, owner, index, &queues[index], room, claim, service)?;
        index += 1;
    }
    Ok(())
}

/// Checks the ports in node order. `room` checks the capacity of a queue, `claim` takes its link,
/// and `service` checks its packets, its scheduler and its service state.
pub(super) fn check<E>(
    nodes: &[NodeDescriptor],
    links: &[LinkDescriptor],
    switches: &[SwitchState],
    room: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState) -> Result<(), E>,
    claim: &mut impl FnMut(&NodeDescriptor, LinkId) -> Result<(), E>,
    service: &impl Fn(&NodeDescriptor, usize, &SwitchQueueState, LinkId) -> Result<(), E>,
) -> Result<(), Refusal<E>> {
    let mut node = 0;
    while node < nodes.len() {
        if matches!(nodes[node].kind, NodeKind::Switch) {
            if let Err(rule) = port(links, switches, &nodes[node], room, claim, service) {
                return Err(Refusal { node, rule });
            }
        }
        node += 1;
    }
    Ok(())
}

impl Refusal<ValidationError> {
    pub(super) fn report(
        self,
        nodes: &[NodeDescriptor],
        links: &[LinkDescriptor],
        switches: &[SwitchState],
    ) -> ValidationError {
        let NodeDescriptor { id, state_slot, .. } = nodes[self.node];
        let queues = &switches[state_slot as usize].queues;
        let egress = |index: usize| queues[index].egress_link.expect("the port has a link");
        ValidationError::new(match self.rule {
            Rule::Queues => format!(
                "switch node {id:?} owns {} egress queues; a switch LP must own exactly one",
                queues.len()
            ),
            Rule::Links => {
                format!("switch node {id:?} needs one queue for each of its links, in their order")
            }
            Rule::MixedMarking => {
                format!("switch node {id:?} must use one ECN marking point on all its ports")
            }
            Rule::NoLink(index) => {
                format!("switch node {id:?} queue {index} has no egress link")
            }
            Rule::UnknownLink(index) => format!(
                "switch node {id:?} queue {index} references unknown egress link {:?}",
                egress(index)
            ),
            Rule::Source(index) => {
                let link = egress(index);
                let source = link_at(links, link)
                    .expect("the link is in the table")
                    .source;
                format!(
                    "switch node {id:?} queue {index} egress link {link:?} starts at node {source:?}"
                )
            }
            Rule::Body(error) => return error,
        })
    }
}
