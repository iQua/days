//! The PFC and credit monitors of the switch ports, each with the lane that returns its frames.
//!
//! The Dispatch proofs extract [`pause`] and [`grants`] (`proofs/Proof/Time/roots.d/D1j`): every
//! monitor passed its lane check (`pfc::lane`, `credit::lane`), and different links and controllers have different lanes.

use crate::{
    CreditEgressState, CreditIngressState, CreditQueueState, HostState, LinkDescriptor, LinkId,
    NodeDescriptor, NodeId, NodeKind, PfcIngressState, PfcQueueState, RemoteChannel,
    SwitchQueueState, SwitchState,
};

use super::route::location;
use super::structure::node_at;
use super::{ValidationError, credit, pfc};

/// The tables that a lane check reads.
#[derive(Clone, Copy)]
pub(super) struct Tables<'a> {
    pub nodes: &'a [NodeDescriptor],
    pub channels: &'a [RemoteChannel],
    pub hosts: &'a [HostState],
    pub switches: &'a [SwitchState],
}

/// The first rule that a port's monitors break, in the order the rules are checked. `L` is the
/// refusal of the lane check.
enum Rule<L, E> {
    /// The monitor at this index has no lane of its own.
    Lane(usize, L),
    /// The caller's check of a monitor.
    Monitor(E),
    /// The queue cannot hold all packets that its monitors grant.
    Room(credit::Reservation),
}

/// The queue of the switch node, both by index, whose monitors break `rule`.
pub(super) struct Refusal<L, E> {
    node: usize,
    queue: usize,
    rule: Rule<L, E>,
}

/// The port that feeds the controlled link, even when its switch owns several ports.
fn feeder(tables: Tables<'_>, id: NodeId, link: LinkId) -> pfc::Upstream {
    let source =
        node_at(tables.nodes, id).expect("link validation established the controlled-link source");
    let slot = source.state_slot as usize;
    match source.kind {
        NodeKind::Host => {
            let host = &tables.hosts[slot];
            let paused = match host.pfc.as_deref() {
                Some(pfc) => pfc.is_pfc(),
                None => false,
            };
            pfc::Upstream::Host(host.egress_link, paused)
        }
        NodeKind::Switch => {
            let queues = &tables.switches[slot].queues;
            let mut i = 0;
            while i < queues.len() && queues[i].egress_link != Some(link) {
                i += 1;
            }
            if i == queues.len() {
                pfc::Upstream::Switch(None, false)
            } else {
                pfc::Upstream::Switch(Some(link), queues[i].pfc_state().is_some())
            }
        }
    }
}

/// The credits of the port that sends on `link` from `id`.
fn grant(tables: Tables<'_>, id: NodeId, link: LinkId) -> Option<CreditEgressState> {
    let source =
        node_at(tables.nodes, id).expect("link validation established the controlled-link source");
    let slot = source.state_slot as usize;
    match source.kind {
        NodeKind::Host => {
            let host = &tables.hosts[slot];
            if host.egress_link != link {
                return None;
            }
            host.credit_state().copied()
        }
        NodeKind::Switch => {
            let queues = &tables.switches[slot].queues;
            let mut index = 0;
            while index < queues.len() {
                if queues[index].egress_link == Some(link) {
                    return match queues[index].credit_state() {
                        Some(credit) => credit.egress,
                        None => None,
                    };
                }
                index += 1;
            }
            None
        }
    }
}

/// The monitor of a PFC port and what its lane check found: the link that it controls, and the
/// delay of its frames.
pub(super) struct Paused<'a> {
    pub owner: NodeId,
    pub index: usize,
    pub queue: &'a SwitchQueueState,
    pub ingress: &'a PfcIngressState,
    pub controlled: &'a LinkDescriptor,
    pub delay_ns: u64,
}

/// On a multi-port switch remember the most recent port of each link. A second
/// port shares the first port's checked lane. A second monitor on one port is invalid.
fn shared_lane(
    seen: &mut Vec<(LinkId, usize, u32)>,
    port: usize,
    ingress: &PfcIngressState,
) -> Result<bool, pfc::LaneError> {
    let mut i = 0;
    while i < seen.len() {
        let (link, last, lane) = seen[i];
        if link == ingress.controlled_link {
            if last == port || lane != ingress.control_channel_index {
                return Err(pfc::LaneError::Duplicate);
            }
            seen[i].1 = port;
            return Ok(true);
        }
        i += 1;
    }
    seen.push((ingress.controlled_link, port, ingress.control_channel_index));
    Ok(false)
}

#[allow(clippy::too_many_arguments)]
fn paused_queue<'a, E>(
    tables: Tables<'a>,
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor> + Copy,
    owner: NodeId,
    index: usize,
    queue: &'a SwitchQueueState,
    state: &'a PfcQueueState,
    multi: bool,
    seen: &mut Vec<(LinkId, usize, u32)>,
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
    visit: &mut impl FnMut(Paused<'a>) -> Result<(), E>,
) -> Result<(), Rule<pfc::LaneError, E>> {
    let mut next = 0;
    while next < state.ingresses.len() {
        let ingress = &state.ingresses[next];
        let shared = if multi {
            match shared_lane(seen, index, ingress) {
                Ok(found) => found,
                Err(error) => return Err(Rule::Lane(next, error)),
            }
        } else {
            false
        };
        let controlled_id = ingress.controlled_link;
        let (controlled, delay_ns) = if shared {
            let Some(controlled) = link(controlled_id) else {
                return Err(Rule::Lane(next, pfc::LaneError::Unknown));
            };
            let lane = &tables.channels[ingress.control_channel_index as usize];
            (controlled, lane.min_delay_ns)
        } else {
            match pfc::lane(
                (owner, ingress),
                tables.channels,
                link,
                move |id| location(tables.nodes, tables.switches, id),
                move |id| feeder(tables, id, controlled_id),
                remember,
                claim,
            ) {
                Ok(found) => found,
                Err(error) => return Err(Rule::Lane(next, error)),
            }
        };
        if let Err(error) = visit(Paused {
            owner,
            index,
            queue,
            ingress,
            controlled,
            delay_ns,
        }) {
            return Err(Rule::Monitor(error));
        }
        next += 1;
    }
    Ok(())
}

/// The monitors of one switch. A refusal has the index of the queue.
#[allow(clippy::type_complexity)]
fn paused_node<'a, E>(
    tables: Tables<'a>,
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor> + Copy,
    owner: NodeId,
    queues: &'a [SwitchQueueState],
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
    visit: &mut impl FnMut(Paused<'a>) -> Result<(), E>,
) -> Result<(), (usize, Rule<pfc::LaneError, E>)> {
    let mut seen = Vec::new();
    let mut index = 0;
    while index < queues.len() {
        let queue = &queues[index];
        if let Some(state) = queue.pfc_state() {
            if let Err(rule) = paused_queue(
                tables,
                link,
                owner,
                index,
                queue,
                state,
                queues.len() > 1,
                &mut seen,
                remember,
                claim,
                visit,
            ) {
                return Err((index, rule));
            }
        }
        index += 1;
    }
    Ok(())
}

/// Checks the PFC monitors in node order. `link` reads the link table. `remember` takes the pair of a controlled link and its
/// monitor, `claim` takes the channel of the monitor's frames, and each returns whether it was
/// free. `visit` checks the limits and the occupancy of a monitor.
pub(super) fn pause<'a, E>(
    tables: Tables<'a>,
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor> + Copy,
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
    visit: &mut impl FnMut(Paused<'a>) -> Result<(), E>,
) -> Result<(), Refusal<pfc::LaneError, E>> {
    let mut node = 0;
    while node < tables.nodes.len() {
        let owner = &tables.nodes[node];
        if matches!(owner.kind, NodeKind::Switch) {
            let queues = &tables.switches[owner.state_slot as usize].queues;
            if let Err((queue, rule)) =
                paused_node(tables, link, owner.id, queues, remember, claim, visit)
            {
                return Err(Refusal { node, queue, rule });
            }
        }
        node += 1;
    }
    Ok(())
}

/// The monitor of a credited port and what its lane check found: the link that it controls, and
/// the credits of the port that sends there.
pub(super) struct Granted<'a> {
    pub owner: NodeId,
    pub index: usize,
    pub queue: &'a SwitchQueueState,
    pub ingress: &'a CreditIngressState,
    pub controlled: &'a LinkDescriptor,
    pub egress: CreditEgressState,
}

#[allow(clippy::too_many_arguments)]
fn granted_queue<'a, E>(
    tables: Tables<'a>,
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor> + Copy,
    owner: NodeId,
    index: usize,
    queue: &'a SwitchQueueState,
    state: &'a CreditQueueState,
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
    visit: &mut impl FnMut(Granted<'a>) -> Result<(), E>,
) -> Result<(), Rule<credit::LaneError, E>> {
    let mut reserved = credit::Reservation {
        packets: 0,
        bytes: 0,
    };
    let mut next = 0;
    while next < state.ingresses.len() {
        let ingress = &state.ingresses[next];
        let lane = credit::lane(
            (owner, ingress),
            tables.channels,
            link,
            move |id| location(tables.nodes, tables.switches, id),
            move |id, link| grant(tables, id, link),
            remember,
            claim,
        );
        let (controlled, egress) = match lane {
            Ok(found) => found,
            Err(error) => return Err(Rule::Lane(next, error)),
        };
        if let Err(error) = visit(Granted {
            owner,
            index,
            queue,
            ingress,
            controlled,
            egress,
        }) {
            return Err(Rule::Monitor(error));
        }
        reserved.include(egress);
        next += 1;
    }
    if reserved.fits(&queue.drop_mark, queue.queue_capacity_packets) {
        Ok(())
    } else {
        Err(Rule::Room(reserved))
    }
}

/// The monitors of one switch. A refusal has the index of the queue.
#[allow(clippy::type_complexity)]
fn granted_node<'a, E>(
    tables: Tables<'a>,
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor> + Copy,
    owner: NodeId,
    queues: &'a [SwitchQueueState],
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
    visit: &mut impl FnMut(Granted<'a>) -> Result<(), E>,
) -> Result<(), (usize, Rule<credit::LaneError, E>)> {
    let mut index = 0;
    while index < queues.len() {
        let queue = &queues[index];
        if let Some(state) = queue.credit_state() {
            if let Err(rule) = granted_queue(
                tables, link, owner, index, queue, state, remember, claim, visit,
            ) {
                return Err((index, rule));
            }
        }
        index += 1;
    }
    Ok(())
}

/// Checks the credit monitors in node order, as [`pause`] does for PFC, and that each queue can
/// hold all packets that its monitors grant.
pub(super) fn grants<'a, E>(
    tables: Tables<'a>,
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor> + Copy,
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
    visit: &mut impl FnMut(Granted<'a>) -> Result<(), E>,
) -> Result<(), Refusal<credit::LaneError, E>> {
    let mut node = 0;
    while node < tables.nodes.len() {
        let owner = &tables.nodes[node];
        if matches!(owner.kind, NodeKind::Switch) {
            let queues = &tables.switches[owner.state_slot as usize].queues;
            if let Err((queue, rule)) =
                granted_node(tables, link, owner.id, queues, remember, claim, visit)
            {
                return Err(Refusal { node, queue, rule });
            }
        }
        node += 1;
    }
    Ok(())
}

impl<L> Refusal<L, ValidationError> {
    /// `lane` reports a refusal of the lane check, by node, queue, monitor index and error.
    pub(super) fn report(
        self,
        tables: Tables<'_>,
        lane: impl FnOnce(NodeId, usize, &SwitchQueueState, usize, L) -> ValidationError,
    ) -> ValidationError {
        let (owner, index) = (&tables.nodes[self.node], self.queue);
        let queue = &tables.switches[owner.state_slot as usize].queues[index];
        match self.rule {
            Rule::Lane(monitor, error) => lane(owner.id, index, queue, monitor, error),
            Rule::Monitor(error) => error,
            Rule::Room(reserved) => reserved.report(owner.id, index, queue),
        }
    }
}
