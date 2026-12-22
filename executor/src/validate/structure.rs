//! Structural checks on the node table and the initial event headers.
//!
//! These run over plain slices and return typed refusals, so the Dispatch
//! admission proof extracts them (`proofs/Proof/Time/roots.d/D1f`). The
//! messages are built only on the error path, by `report`.

use crate::{Event, NodeDescriptor, NodeId, event_phase, resolve_transition};

use super::ValidationError;

/// The first descriptor whose ID breaks the dense table, and the rule it breaks.
pub(super) enum NodeRefusal {
    Duplicate(usize),
    OutOfRange(usize),
    Mismatch(usize),
}

impl NodeRefusal {
    pub(super) fn report(self, nodes: &[NodeDescriptor]) -> ValidationError {
        let count = nodes.len() as u64;
        ValidationError::new(match self {
            Self::Duplicate(index) => {
                format!(
                    "duplicate node ID {:?} at descriptor {index}",
                    nodes[index].id
                )
            }
            Self::OutOfRange(index) => format!(
                "node ID {:?} at descriptor {index} is outside dense range 0..{count}",
                nodes[index].id
            ),
            Self::Mismatch(index) => format!(
                "node ID {:?} at descriptor {index} does not match dense table index {index}",
                nodes[index].id
            ),
        })
    }
}

/// Every descriptor's ID equals its position.
pub(super) fn node_ids(nodes: &[NodeDescriptor]) -> Result<(), NodeRefusal> {
    let count = nodes.len() as u64;
    let mut index = 0;
    while index < nodes.len() {
        let id = nodes[index].id.0;
        // Every earlier descriptor passed all three checks, so its ID equals its position: the IDs
        // seen so far are exactly 0..index, and this one repeats one of them iff it is below
        // `index`.
        if id < index as u64 {
            return Err(NodeRefusal::Duplicate(index));
        }
        if id >= count {
            return Err(NodeRefusal::OutOfRange(index));
        }
        if id != index as u64 {
            return Err(NodeRefusal::Mismatch(index));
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
