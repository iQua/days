//! Structural checks on the node, link and flow tables and the initial event headers.
//!
//! These run over plain slices and return typed refusals, so the Dispatch
//! admission proof extracts them (`proofs/Proof/Time/roots.d/{D1f,D1m}`). The
//! messages are built only on the error path, by `report`.

use std::fmt::Debug;

use crate::{
    Event, FlowDescriptor, LinkDescriptor, NodeDescriptor, NodeId, NodeKind, PacketDescriptor,
    event_phase, resolve_transition,
};

use super::ValidationError;

/// The first descriptor whose ID breaks a dense table, and the rule it breaks.
pub(super) enum IdRefusal {
    Duplicate(usize),
    OutOfRange(usize),
    Mismatch(usize),
}

impl IdRefusal {
    /// `table` names the `count` descriptors, and `id` returns the ID at an index.
    pub(super) fn report<T: Debug>(
        self,
        table: &str,
        count: usize,
        id: impl Fn(usize) -> T,
    ) -> ValidationError {
        ValidationError::new(match self {
            Self::Duplicate(index) => {
                format!("duplicate {table} ID {:?} at descriptor {index}", id(index))
            }
            Self::OutOfRange(index) => format!(
                "{table} ID {:?} at descriptor {index} is outside dense range 0..{count}",
                id(index)
            ),
            Self::Mismatch(index) => format!(
                "{table} ID {:?} at descriptor {index} does not match dense table index {index}",
                id(index)
            ),
        })
    }
}

/// Every descriptor's ID equals its position.
pub(super) fn node_ids(nodes: &[NodeDescriptor]) -> Result<(), IdRefusal> {
    let count = nodes.len() as u64;
    let mut index = 0;
    while index < nodes.len() {
        let id = nodes[index].id.0;
        // Every earlier descriptor passed all three checks, so its ID equals its position: the IDs
        // seen so far are exactly 0..index, and this one repeats one of them iff it is below
        // `index`.
        if id < index as u64 {
            return Err(IdRefusal::Duplicate(index));
        }
        if id >= count {
            return Err(IdRefusal::OutOfRange(index));
        }
        if id != index as u64 {
            return Err(IdRefusal::Mismatch(index));
        }
        index += 1;
    }
    Ok(())
}

/// The first node whose state slot is out of range or taken, or else a slot that no node names.
pub(super) enum SlotRefusal {
    OutOfRange(usize),
    Taken { index: usize, first: NodeId },
    Unowned { kind: NodeKind, slot: usize },
}

impl SlotRefusal {
    pub(super) fn report(
        self,
        nodes: &[NodeDescriptor],
        hosts: usize,
        switches: usize,
    ) -> ValidationError {
        ValidationError::new(match self {
            Self::OutOfRange(index) => {
                let node = nodes[index];
                let count = match node.kind {
                    NodeKind::Host => hosts,
                    NodeKind::Switch => switches,
                };
                format!(
                    "node {:?} has {:?} state slot {}, but the arena length is {count}",
                    node.id, node.kind, node.state_slot
                )
            }
            Self::Taken { index, first } => {
                let node = nodes[index];
                format!(
                    "{:?} state slot {} is owned by both node {first:?} and node {:?}",
                    node.kind, node.state_slot, node.id
                )
            }
            Self::Unowned { kind, slot } => format!("{kind:?} state slot {slot} has no owner node"),
        })
    }
}

/// Record that the node at `index` owns its slot.
fn claim_slot(
    owners: &mut [Option<NodeId>],
    nodes: &[NodeDescriptor],
    index: usize,
) -> Result<(), SlotRefusal> {
    let slot = nodes[index].state_slot as usize;
    if slot >= owners.len() {
        return Err(SlotRefusal::OutOfRange(index));
    }
    let owner = owners[slot];
    if let Some(first) = owner {
        return Err(SlotRefusal::Taken { index, first });
    }
    owners[slot] = Some(nodes[index].id);
    Ok(())
}

/// The first slot without an owner.
fn unowned_slot(owners: &[Option<NodeId>]) -> Option<usize> {
    let mut slot = 0;
    while slot < owners.len() {
        if owners[slot].is_none() {
            return Some(slot);
        }
        slot += 1;
    }
    None
}

/// Every slot of the two state arenas, of `hosts` and `switches` entries, has exactly one node.
pub(super) fn state_slots(
    nodes: &[NodeDescriptor],
    hosts: usize,
    switches: usize,
) -> Result<(), SlotRefusal> {
    let mut host_owners = vec![None; hosts];
    let mut switch_owners = vec![None; switches];
    let mut index = 0;
    while index < nodes.len() {
        match nodes[index].kind {
            NodeKind::Host => claim_slot(&mut host_owners, nodes, index)?,
            NodeKind::Switch => claim_slot(&mut switch_owners, nodes, index)?,
        }
        index += 1;
    }
    if let Some(slot) = unowned_slot(&host_owners) {
        return Err(SlotRefusal::Unowned {
            kind: NodeKind::Host,
            slot,
        });
    }
    if let Some(slot) = unowned_slot(&switch_owners) {
        return Err(SlotRefusal::Unowned {
            kind: NodeKind::Switch,
            slot,
        });
    }
    Ok(())
}

/// Every link's ID equals its position, checked as in [`node_ids`].
pub(super) fn link_ids(links: &[LinkDescriptor]) -> Result<(), IdRefusal> {
    let count = links.len() as u64;
    let mut index = 0;
    while index < links.len() {
        let id = links[index].id.0;
        if id < index as u64 {
            return Err(IdRefusal::Duplicate(index));
        }
        if id >= count {
            return Err(IdRefusal::OutOfRange(index));
        }
        if id != index as u64 {
            return Err(IdRefusal::Mismatch(index));
        }
        index += 1;
    }
    Ok(())
}

/// Every flow's ID equals its position, checked as in [`node_ids`].
pub(super) fn flow_ids(flows: &[FlowDescriptor]) -> Result<(), IdRefusal> {
    let count = flows.len() as u64;
    let mut index = 0;
    while index < flows.len() {
        let id = flows[index].id.0;
        if id < index as u64 {
            return Err(IdRefusal::Duplicate(index));
        }
        if id >= count {
            return Err(IdRefusal::OutOfRange(index));
        }
        if id != index as u64 {
            return Err(IdRefusal::Mismatch(index));
        }
        index += 1;
    }
    Ok(())
}

/// The packet at this index does not have a greater ID than the one before it.
pub(super) struct PacketIdRefusal(usize);

impl PacketIdRefusal {
    pub(super) fn report(self, packets: &[PacketDescriptor]) -> ValidationError {
        let index = self.0;
        let (previous, id) = (packets[index - 1].id, packets[index].id);
        // The preceding IDs are strictly ascending, so one of them can repeat this one only here.
        let repeats = previous == id
            || packets[..index - 1]
                .binary_search_by_key(&id, |packet| packet.id)
                .is_ok();
        ValidationError::new(if repeats {
            format!("duplicate packet ID {id:?} at descriptor {index}")
        } else {
            format!(
                "packet ID {id:?} at descriptor {index} does not advance previous packet ID {previous:?}"
            )
        })
    }
}

/// The IDs of the packets ascend strictly.
pub(super) fn packet_ids(packets: &[PacketDescriptor]) -> Result<(), PacketIdRefusal> {
    let mut index = 1;
    while index < packets.len() {
        if packets[index].id.0 <= packets[index - 1].id.0 {
            return Err(PacketIdRefusal(index));
        }
        index += 1;
    }
    Ok(())
}

/// The first link with an undeclared endpoint or no rate.
pub(super) enum LinkRefusal {
    Source(usize),
    Target(usize),
    Rate(usize),
}

impl LinkRefusal {
    pub(super) fn report(self, links: &[LinkDescriptor]) -> ValidationError {
        ValidationError::new(match self {
            Self::Source(index) => format!(
                "link {:?} names unknown source node {:?}",
                links[index].id, links[index].source
            ),
            Self::Target(index) => format!(
                "link {:?} names unknown target node {:?}",
                links[index].id, links[index].target
            ),
            Self::Rate(index) => {
                format!("link {:?} rate_bps must be positive", links[index].id)
            }
        })
    }
}

/// Every link joins two declared nodes at a positive rate.
pub(super) fn links(nodes: &[NodeDescriptor], links: &[LinkDescriptor]) -> Result<(), LinkRefusal> {
    let mut index = 0;
    while index < links.len() {
        let link = &links[index];
        if node_at(nodes, link.source).is_none() {
            return Err(LinkRefusal::Source(index));
        }
        if node_at(nodes, link.target).is_none() {
            return Err(LinkRefusal::Target(index));
        }
        if link.rate_bps == 0 {
            return Err(LinkRefusal::Rate(index));
        }
        index += 1;
    }
    Ok(())
}

/// The first header check an initial event fails.
pub(super) enum HeaderRefusal {
    /// The key does not exceed the previous one; `report` tells a duplicate apart.
    Order(usize),
    UnknownOrigin(usize),
    UnknownTarget(usize),
    Phase(usize),
    Unsupported(usize),
}

impl HeaderRefusal {
    pub(super) fn report(self, nodes: &[NodeDescriptor], events: &[Event]) -> ValidationError {
        ValidationError::new(match self {
            Self::Order(index) => {
                let key = events[index].key;
                // The accepted prefix is strictly increasing. Only an out-of-order key can
                // duplicate a previous one, and duplicates take diagnostic precedence.
                if events[..index]
                    .binary_search_by_key(&key, |prior| prior.key)
                    .is_ok()
                {
                    format!("duplicate event key {key:?} at initial event {index}")
                } else {
                    format!(
                        "initial event {index} key {key:?} does not advance previous key {:?}",
                        events[index - 1].key
                    )
                }
            }
            Self::UnknownOrigin(index) => format!(
                "initial event {index} has unknown origin node {:?}",
                events[index].key.origin_node
            ),
            Self::UnknownTarget(index) => format!(
                "initial event {index} targets unknown node {:?}",
                events[index].target
            ),
            Self::Phase(index) => {
                let event = events[index];
                format!(
                    "initial event {index} has noncanonical phase {} for {:?}; expected {}",
                    event.key.phase,
                    event.kind,
                    event_phase(event.kind)
                )
            }
            Self::Unsupported(index) => {
                let event = events[index];
                let target = node_at(nodes, event.target).expect("the header found the target");
                format!(
                    "initial event {index} targets {:?} node {:?}, which does not support {:?}",
                    target.kind, target.id, event.kind
                )
            }
        })
    }
}

/// A header refusal, or the first refusal of the caller's per-event checks.
pub(super) enum EventRefusal<E> {
    Header(HeaderRefusal),
    Body(E),
}

/// The descriptor with this ID, found at the index the ID names.
pub(super) fn node_at(nodes: &[NodeDescriptor], id: NodeId) -> Option<&NodeDescriptor> {
    if id.0 < nodes.len() as u64 {
        let found = &nodes[id.0 as usize];
        if found.id == id {
            return Some(found);
        }
    }
    None
}

/// Checks the header of the initial event at `index` and returns its origin and target.
fn header<'a>(
    nodes: &'a [NodeDescriptor],
    events: &[Event],
    index: usize,
) -> Result<(&'a NodeDescriptor, &'a NodeDescriptor), HeaderRefusal> {
    let current = &events[index];
    if index > 0 && current.key <= events[index - 1].key {
        return Err(HeaderRefusal::Order(index));
    }
    let Some(origin) = node_at(nodes, current.key.origin_node) else {
        return Err(HeaderRefusal::UnknownOrigin(index));
    };
    let Some(target) = node_at(nodes, current.target) else {
        return Err(HeaderRefusal::UnknownTarget(index));
    };
    if current.key.phase != event_phase(current.kind) {
        return Err(HeaderRefusal::Phase(index));
    }
    if resolve_transition(target.kind, current.kind).is_none() {
        return Err(HeaderRefusal::Unsupported(index));
    }
    Ok((origin, target))
}

/// Visits the initial events in order. Each event's header is checked before
/// `visit` sees it, and the first refusal of either kind ends the scan.
pub(super) fn initial_events<E>(
    nodes: &[NodeDescriptor],
    events: &[Event],
    visit: &mut impl FnMut(usize, &Event, &NodeDescriptor, &NodeDescriptor) -> Result<(), E>,
) -> Result<(), EventRefusal<E>> {
    let mut index = 0;
    while index < events.len() {
        let (origin, target) = match header(nodes, events, index) {
            Ok(found) => found,
            Err(refusal) => return Err(EventRefusal::Header(refusal)),
        };
        if let Err(error) = visit(index, &events[index], origin, target) {
            return Err(EventRefusal::Body(error));
        }
        index += 1;
    }
    Ok(())
}
