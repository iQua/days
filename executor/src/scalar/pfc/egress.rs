//! Switch selection and the waiting-byte changes of one egress step.

use super::*;
use crate::{FlowDescriptor, PfcIngressState};

#[cfg(test)]
mod tests;

/// Separate ingress counters and optional FIFO key rings share the
/// physical queue's waiting-byte debit and credit.
pub(in crate::scalar) struct Buffer<'a, K> {
    pub ingresses: &'a mut [PfcIngressState],
    pub order: Option<&'a mut PfcClassOrder<K>>,
    pub bytes: &'a mut u64,
}

pub(in crate::scalar) struct PortState<'a, C> {
    pub sets: Option<&'a [C; 8]>,
    pub link: Option<LinkId>,
    pub busy: Option<PayloadId>,
}

pub(in crate::scalar) struct Admission {
    pub choice: Option<QueueAdmissionAction>,
    pub kept: bool,
    pub mark: bool,
    pub token: Option<PayloadId>,
    pub update: threshold::Update,
}

#[inline]
fn locate(ingresses: &[PfcIngressState], link: LinkId) -> Option<usize> {
    let mut i = 0;
    while i < ingresses.len() {
        if ingresses[i].controlled_link.0 == link.0 {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline]
fn monitor(
    ingresses: &mut [PfcIngressState],
    incoming: Option<LinkId>,
) -> Option<&mut PfcIngressState> {
    let position = match incoming {
        Some(link) => locate(ingresses, link),
        None => None,
    };
    match position {
        Some(i) => Some(&mut ingresses[i]),
        None => None,
    }
}

#[inline]
fn trigger(
    parent: Event,
    queue_id: u64,
    packet: PacketDescriptor,
    priority: usize,
) -> threshold::Trigger {
    threshold::Trigger {
        key: parent.key,
        node: parent.target,
        queue_id,
        priority,
        flow: packet.flow,
        bytes: packet.size_bytes,
    }
}

/// Resolve the actual class, consult queue policy only after the byte
/// veto, then account for one arrival. Policy owns discipline insertion.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn arrive<K: order::Lane, C: reception::Controllers>(
    parent: Event,
    queue_id: u64,
    packet: PacketDescriptor,
    flow: &FlowDescriptor,
    incoming: Option<LinkId>,
    buffer: Buffer<'_, K>,
    port: PortState<'_, C>,
    pending: &mut bool,
    dropped: &mut u64,
    enqueue: impl FnOnce() -> Result<QueueAdmissionAction, ExecutionError>,
) -> Result<Admission, ExecutionError> {
    let priority = if port.sets.is_some() {
        usize::from(flow.packet_priority(packet.kind))
    } else {
        0
    };
    let (choice, update) = threshold::arrive(
        monitor(buffer.ingresses, incoming),
        trigger(parent, queue_id, packet, priority),
        enqueue,
    )?;
    let (kept, mark) = match choice {
        Some(
            QueueAdmissionAction::Enqueue | QueueAdmissionAction::High | QueueAdmissionAction::Trim,
        ) => (true, false),
        Some(QueueAdmissionAction::Mark) => (true, true),
        Some(QueueAdmissionAction::Drop) | None => (false, false),
    };
    let mut token = None;
    if kept {
        if port.link.is_some()
            && port.busy.is_none()
            && !*pending
            && order::open(port.sets, priority)
        {
            *pending = true;
            token = Some(parent.payload);
        }
        if !matches!(
            choice,
            Some(QueueAdmissionAction::High | QueueAdmissionAction::Trim)
        ) {
            *buffer.bytes = buffer
                .bytes
                .checked_add(packet.size_bytes)
                .ok_or(ExecutionError::CounterOverflow(parent.target))?;
        }
        if let Some(order) = buffer.order {
            order.push(priority);
        }
    } else {
        *dropped = dropped
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(parent.target))?;
    }
    Ok(Admission {
        choice,
        kept,
        mark,
        token,
        update,
    })
}

/// Spending the token precedes the busy check, even on a miss.
#[inline]
pub(in crate::scalar) fn claim(
    parent: Event,
    link: LinkId,
    busy: Option<PayloadId>,
    pending: &mut bool,
) -> Result<(), ExecutionError> {
    *pending = false;
    if busy.is_some() {
        return Err(ExecutionError::SwitchAlreadyTransmitting {
            node: parent.target,
            link,
        });
    }
    Ok(())
}

/// Remove by physical position. The discipline sees the remaining queue,
/// including paused waiters. Commit the same payload to service and debit
/// its incoming link, priority and size, regardless of the ready token.
#[inline(always)]
pub(in crate::scalar) fn start<K: order::Lane, Q: host::Queue>(
    parent: Event,
    queue_id: u64,
    selected: PfcSelection,
    buffer: Buffer<'_, K>,
    queue: &mut Q,
    busy: &mut Option<PayloadId>,
    discipline: impl FnOnce(&Q, PayloadId) -> Result<(), ExecutionError>,
) -> Result<(PayloadId, threshold::Update), ExecutionError> {
    let payload = queue
        .remove(selected.position)
        .ok_or(ExecutionError::InvalidSchedulerState(parent.target))?;
    discipline(queue, payload)?;
    *busy = Some(payload);
    let update = threshold::drain(
        monitor(buffer.ingresses, selected.incoming_link),
        trigger(parent, queue_id, selected.packet, selected.priority),
    )?;
    *buffer.bytes = buffer
        .bytes
        .checked_sub(selected.packet.size_bytes)
        .ok_or(ExecutionError::CounterOverflow(parent.target))?;
    if let Some(order) = buffer.order {
        let served = order.pop(selected.priority);
        debug_assert!(served.is_some(), "FIFO served a class with no key");
    }
    Ok((payload, update))
}

/// Complete only the committed packet. A reservation survives a later
/// counter error, and an existing ready event is never replaced.
#[inline(always)]
pub(in crate::scalar) fn complete(
    parent: Event,
    eligible: Option<PayloadId>,
    busy: &mut Option<PayloadId>,
    pending: &mut bool,
    departed: &mut u64,
    discipline: impl FnOnce() -> Result<(), ExecutionError>,
) -> Result<Option<PayloadId>, ExecutionError> {
    match *busy {
        Some(id) if id.0 == parent.payload.0 => {}
        _ => {
            return Err(ExecutionError::UnexpectedTxComplete {
                node: parent.target,
                expected: *busy,
                actual: parent.payload,
            });
        }
    }
    discipline()?;
    *busy = None;
    let mut next = None;
    if eligible.is_some() && !*pending {
        *pending = true;
        next = eligible;
    }
    *departed = departed
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(parent.target))?;
    Ok(next)
}

/// The threshold observation precedes any discipline record for this event.
#[inline(always)]
pub(in crate::scalar) fn record(
    sink: &mut impl reception::Sink,
    row: Option<crate::PfcThresholdTransitionRecord>,
) -> bool {
    if let ObservationMode::Full = sink.mode() {
        if let Some(row) = row {
            sink.push(crate::MechanismTransitionRecord::PfcThreshold(row));
        }
        true
    } else {
        false
    }
}

/// These are the ordinary children after a possible control assignment.
pub(in crate::scalar) enum Suffix {
    Wake(Option<PayloadId>),
    Service {
        payload: PayloadId,
        departure: u64,
        delivery: u64,
        target: Result<NodeId, ExecutionError>,
    },
}

impl Suffix {
    #[inline(always)]
    pub(in crate::scalar) fn emit(
        self,
        parent: Event,
        cursor: &mut u64,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        let origin = parent.target;
        match self {
            Self::Wake(None) => Ok(()),
            Self::Wake(Some(payload)) => ChildEmission {
                target: origin,
                kind: EventKind::TxReady,
                payload,
                time_ns: parent.key.time_ns,
            }
            .emit(origin, cursor, parent, children),
            Self::Service {
                payload,
                departure,
                delivery,
                target,
            } => {
                ChildEmission {
                    target: origin,
                    kind: EventKind::TxComplete,
                    payload,
                    time_ns: departure,
                }
                .emit(origin, cursor, parent, children)?;
                // Preserve the completion even when the forward route is malformed.
                ChildEmission {
                    target: target?,
                    kind: EventKind::RemoteArrival,
                    payload,
                    time_ns: delivery,
                }
                .emit(origin, cursor, parent, children)
            }
        }
    }
}

/// Control occupies the first cursor slot and installs a new descriptor.
/// A failure leaves the cursor and output vector at the committed prefix.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn publish(
    parent: Event,
    plan: Option<PfcFramePlan>,
    suffix: Suffix,
    channels: &[crate::RemoteChannel],
    node_count: u64,
    cursor: &mut u64,
    packets: &mut impl residency::Store,
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    if let Some(plan) = plan {
        threshold::deliver(
            plan, channels, node_count, parent, cursor, packets, children,
        )?;
    }
    suffix.emit(parent, cursor, children)
}
