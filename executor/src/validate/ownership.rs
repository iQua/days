//! Each packet waits or is served in at most one place, and an initial event does not name a
//! packet that is already there. Refusals build their message only on the error path.

use std::collections::BTreeMap;
use std::fmt;

use super::ValidationError;
use crate::{
    Event, EventKind, HostState, NodeDescriptor, NodeId, NodeKind, PayloadId, SwitchQueueState,
    SwitchState,
};

/// Where a queued or served packet is.
#[derive(Clone, Copy)]
pub(super) struct Owner {
    node: NodeId,
    /// The switch queue slot; `None` at a host.
    queue: Option<usize>,
    waiting: bool,
}

impl fmt::Display for Owner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.queue {
            Some(queue) => write!(f, "switch {:?} queue {queue}", self.node),
            None => write!(f, "host {:?}", self.node),
        }
    }
}

type Owners = BTreeMap<PayloadId, Owner>;

pub(super) enum OwnershipRefusal {
    /// The packet is at both places.
    Duplicate(PayloadId, Owner, Owner),
    /// The initial event at this index brings in a packet that is already at an LP.
    Input(usize, Owner),
    /// The initial event at this index delivers a packet that still waits.
    InFlight(usize, Owner),
}

impl OwnershipRefusal {
    #[cold]
    pub(super) fn report(self, events: &[Event]) -> ValidationError {
        ValidationError::new(match self {
            Self::Duplicate(payload, first, second) => format!(
                "payload {payload:?} has duplicate mutable ownership at {first} and {second}"
            ),
            Self::Input(index, owner) => format!(
                "payload {:?} is both a {:?} input and mutable state at {owner}",
                events[index].payload, events[index].kind
            ),
            Self::InFlight(index, owner) => format!(
                "payload {:?} is both queued and in flight at {owner}",
                events[index].payload
            ),
        })
    }
}

fn claim(owners: &mut Owners, payload: PayloadId, owner: Owner) -> Result<(), OwnershipRefusal> {
    match owners.insert(payload, owner) {
        Some(first) => Err(OwnershipRefusal::Duplicate(payload, first, owner)),
        None => Ok(()),
    }
}

/// Claims the waiting packets in order. One that is also in service counts as served, and
/// `claim_queue` then refuses it.
fn claim_waiting(
    owners: &mut Owners,
    node: NodeId,
    queue: Option<usize>,
    waiting: &[PayloadId],
    in_service: Option<PayloadId>,
) -> Result<(), OwnershipRefusal> {
    let mut index = 0;
    while index < waiting.len() {
        let payload = waiting[index];
        let owner = Owner {
            node,
            queue,
            waiting: in_service != Some(payload),
        };
        claim(owners, payload, owner)?;
        index += 1;
    }
    Ok(())
}

fn claim_queue(
    owners: &mut Owners,
    node: NodeId,
    queue: Option<usize>,
    waiting: (&[PayloadId], &[PayloadId]),
    in_service: Option<PayloadId>,
) -> Result<(), OwnershipRefusal> {
    claim_waiting(owners, node, queue, waiting.0, in_service)?;
    claim_waiting(owners, node, queue, waiting.1, in_service)?;
    match in_service {
        Some(payload) => {
            let owner = Owner {
                node,
                queue,
                waiting: false,
            };
            claim(owners, payload, owner)
        }
        None => Ok(()),
    }
}

fn claim_switch(
    owners: &mut Owners,
    node: NodeId,
    queues: &[SwitchQueueState],
) -> Result<(), OwnershipRefusal> {
    let mut slot = 0;
    while slot < queues.len() {
        let queue = &queues[slot];
        claim_queue(
            owners,
            node,
            Some(slot),
            queue.queue.as_slices(),
            queue.in_service,
        )?;
        if let Some(trim) = queue.trim_state() {
            claim_queue(owners, node, Some(slot), trim.high.as_slices(), None)?;
        }
        slot += 1;
    }
    Ok(())
}

fn claim_nodes(
    nodes: &[NodeDescriptor],
    hosts: &[HostState],
    switches: &[SwitchState],
) -> Result<Owners, OwnershipRefusal> {
    let mut owners = BTreeMap::new();
    let mut index = 0;
    while index < nodes.len() {
        let node = nodes[index];
        let slot = node.state_slot as usize;
        match node.kind {
            NodeKind::Host => {
                let state = &hosts[slot];
                claim_queue(
                    &mut owners,
                    node.id,
                    None,
                    state.queue.as_slices(),
                    state.in_service,
                )?;
            }
            NodeKind::Switch => claim_switch(&mut owners, node.id, &switches[slot].queues)?,
        }
        index += 1;
    }
    Ok(owners)
}

/// A transmission creates `TxComplete` and `RemoteArrival` together, so a served packet may be
/// in flight. A waiting one may not.
fn check_events(owners: &Owners, events: &[Event]) -> Result<(), OwnershipRefusal> {
    let mut index = 0;
    while index < events.len() {
        let payload = events[index].payload;
        match events[index].kind {
            EventKind::PacketArrival | EventKind::PacingTimer => {
                if let Some(owner) = owners.get(&payload) {
                    return Err(OwnershipRefusal::Input(index, *owner));
                }
            }
            EventKind::RemoteArrival => {
                if let Some(owner) = owners.get(&payload) {
                    if owner.waiting {
                        return Err(OwnershipRefusal::InFlight(index, *owner));
                    }
                }
            }
            _ => {}
        }
        index += 1;
    }
    Ok(())
}

pub(super) fn unique_payloads(
    nodes: &[NodeDescriptor],
    hosts: &[HostState],
    switches: &[SwitchState],
    events: &[Event],
) -> Result<(), OwnershipRefusal> {
    let owners = claim_nodes(nodes, hosts, switches)?;
    check_events(&owners, events)
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;

    use super::*;
    use crate::{DropMarkPolicy, EventKey, LinkId, SchedulerKind};

    const HOST: NodeId = NodeId(0);
    const SWITCH: NodeId = NodeId(1);
    const KINDS: [EventKind; 6] = [
        EventKind::PacketArrival,
        EventKind::TxReady,
        EventKind::TxComplete,
        EventKind::RemoteArrival,
        EventKind::RetransmissionTimeout,
        EventKind::PacingTimer,
    ];

    type Port<'a> = (
        NodeId,
        Option<usize>,
        &'a VecDeque<PayloadId>,
        Option<PayloadId>,
    );

    /// The loops that `unique_payloads` replaced.
    fn reference(ports: &[Port<'_>], event: &Event) -> Result<(), String> {
        let mut owners = BTreeMap::new();
        for &(node, queue, waiting, in_service) in ports {
            for payload in waiting.iter().copied().chain(in_service) {
                let owner = Owner {
                    node,
                    queue,
                    waiting: in_service != Some(payload),
                };
                if let Some(first) = owners.insert(payload, owner) {
                    return Err(format!(
                        "payload {payload:?} has duplicate mutable ownership at {first} and {owner}"
                    ));
                }
            }
        }
        let owner = owners.get(&event.payload);
        match (event.kind, owner) {
            (EventKind::PacketArrival | EventKind::PacingTimer, Some(owner)) => Err(format!(
                "payload {:?} is both a {:?} input and mutable state at {owner}",
                event.payload, event.kind
            )),
            (EventKind::RemoteArrival, Some(owner)) if owner.waiting => Err(format!(
                "payload {:?} is both queued and in flight at {owner}",
                event.payload
            )),
            _ => Ok(()),
        }
    }

    /// Up to two waiting packets, in a contiguous or a wrapped ring.
    fn waiting_lists() -> Vec<VecDeque<PayloadId>> {
        let mut lists = vec![VecDeque::new()];
        for first in 0..3 {
            lists.push(VecDeque::from([PayloadId(first)]));
            for second in 0..3 {
                lists.push(VecDeque::from([PayloadId(first), PayloadId(second)]));
                let mut wrapped = VecDeque::with_capacity(4);
                wrapped.push_back(PayloadId(second));
                wrapped.push_front(PayloadId(first));
                assert!(!wrapped.as_slices().1.is_empty());
                lists.push(wrapped);
            }
        }
        lists
    }

    #[test]
    fn every_small_arrangement_matches_the_replaced_loops() {
        let node = |id, kind| NodeDescriptor {
            id,
            kind,
            state_slot: 0,
        };
        let nodes = [node(HOST, NodeKind::Host), node(SWITCH, NodeKind::Switch)];
        let served = [
            None,
            Some(PayloadId(0)),
            Some(PayloadId(1)),
            Some(PayloadId(2)),
        ];
        let queue = SwitchQueueState {
            egress_link: None,
            scheduler: SchedulerKind::Fifo,
            queue_capacity_packets: 0,
            drop_mark: DropMarkPolicy::TailDrop,
            pfc: None,
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
        };
        let mut switches = [SwitchState {
            physical_switch: 0,
            queues: vec![queue.clone(), queue],
            next_origin_seq: 0,
            arrived_packets: 0,
            dropped_packets: 0,
            departed_packets: 0,
        }];
        let mut hosts = [HostState {
            egress_link: LinkId(0),
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
            generators: Vec::new(),
            stages: Vec::new(),
            tcp_receivers: Vec::new().into(),
            swift_receivers: None,
            roce_receivers: None,
            roce_selective: None,
            pfc: None,
            next_origin_seq: 0,
            next_payload_seq: 0,
            sourced_packets: 0,
            departed_packets: 0,
            received_packets: 0,
        }];
        let (mut accepted, mut refused) = (0, 0);
        for at_host in waiting_lists() {
            for at_switch in waiting_lists() {
                for host_serves in served {
                    for switch_serves in served {
                        hosts[0].queue = at_host.clone();
                        hosts[0].in_service = host_serves;
                        switches[0].queues[1].queue = at_switch.clone();
                        switches[0].queues[1].in_service = switch_serves;
                        for kind in KINDS {
                            for payload in 0..3 {
                                let event = Event {
                                    key: EventKey {
                                        time_ns: 0,
                                        phase: 0,
                                        origin_node: HOST,
                                        origin_seq: 0,
                                    },
                                    target: SWITCH,
                                    kind,
                                    payload: PayloadId(payload),
                                };
                                let events = [event];
                                let found = unique_payloads(&nodes, &hosts, &switches, &events)
                                    .map_err(|refusal| refusal.report(&events).to_string());
                                let expected = reference(
                                    &[
                                        (HOST, None, &at_host, host_serves),
                                        (SWITCH, Some(1), &at_switch, switch_serves),
                                    ],
                                    &event,
                                );
                                assert_eq!(found, expected);
                                match expected {
                                    Ok(()) => accepted += 1,
                                    Err(_) => refused += 1,
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(accepted > 0 && refused > 0);
    }
}
