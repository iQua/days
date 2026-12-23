//! The switch ports: at most one queue for each switch LP, on a link that starts there.
//!
//! The Dispatch proofs extract [`check`] (`proofs/Proof/Time/roots.d/D1j`).

use crate::{LinkDescriptor, LinkId, NodeDescriptor, NodeKind, SwitchQueueState, SwitchState};

use super::ValidationError;
use super::route::link_at;

/// The first rule that a port breaks, in the order the rules are checked.
enum Rule<E> {
    /// The LP has more than one queue.
    Queues,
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
