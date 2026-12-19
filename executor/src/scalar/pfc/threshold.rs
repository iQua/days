//! Switch PFC occupancy and control transmission.

use super::*;
use crate::{PfcIngressState, PfcOccupancyAction, PfcThresholdTransitionRecord, RemoteChannel};

#[cfg(test)]
mod tests;

/// The arrival or service decision that changes the waiting bytes of one class.
/// On service, the flow and size belong to the selected packet.
pub(in crate::scalar) struct Trigger {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub priority: usize,
    pub flow: FlowId,
    pub bytes: u64,
}

pub(in crate::scalar) type Update = (Option<PfcFramePlan>, Option<PfcThresholdTransitionRecord>);

/// The monitor can veto a packet before any queue work. A policy drop is
/// still a queue decision (and may have an AQM row), unlike that veto.
#[inline(always)]
pub(in crate::scalar) fn arrive(
    ingress: Option<&mut PfcIngressState>,
    trigger: Trigger,
    enqueue: impl FnOnce() -> Result<QueueAdmissionAction, ExecutionError>,
) -> Result<(Option<QueueAdmissionAction>, Update), ExecutionError> {
    let Some(ingress) = ingress else {
        return Ok((Some(enqueue()?), (None, None)));
    };
    let p = trigger.priority;
    if ingress.xoff_threshold_bytes[p] == 0 {
        return Ok((Some(enqueue()?), (None, None)));
    }
    let Some(depth) = ingress.occupancy_bytes[p].checked_add(trigger.bytes) else {
        return Ok((None, (None, None)));
    };
    if depth > ingress.buffer_capacity_bytes[p] {
        return Ok((None, (None, None)));
    }
    let action = enqueue()?;
    let update = match action {
        QueueAdmissionAction::Drop => (None, None),
        _ => change(ingress, trigger, PfcOccupancyAction::Admit, depth),
    };
    Ok((Some(action), update))
}

#[inline(always)]
pub(in crate::scalar) fn drain(
    ingress: Option<&mut PfcIngressState>,
    trigger: Trigger,
) -> Result<Update, ExecutionError> {
    let Some(ingress) = ingress else {
        return Ok((None, None));
    };
    let p = trigger.priority;
    if ingress.xoff_threshold_bytes[p] == 0 {
        return Ok((None, None));
    }
    let depth = ingress.occupancy_bytes[p]
        .checked_sub(trigger.bytes)
        .ok_or(ExecutionError::CounterOverflow(trigger.node))?;
    Ok(change(ingress, trigger, PfcOccupancyAction::Drain, depth))
}

#[inline(always)]
fn change(
    ingress: &mut PfcIngressState,
    trigger: Trigger,
    action: PfcOccupancyAction,
    depth: u64,
) -> Update {
    let p = trigger.priority;
    let xoff = ingress.xoff_threshold_bytes[p];
    let xon = ingress.xon_threshold_bytes[p];
    let before = ingress.occupancy_bytes[p];
    let asserted = ingress.pause_asserted[p];
    let pause = match action {
        PfcOccupancyAction::Admit => depth >= xoff || asserted,
        PfcOccupancyAction::Drain => depth > xon && asserted,
    };
    let (frame, emitted) = if pause == asserted {
        (None, None)
    } else {
        let plan = PfcFramePlan {
            channel_index: ingress.control_channel_index,
            flow: trigger.flow,
            header: PfcHeader {
                controlled_link: ingress.controlled_link,
                priority: p as u8,
                pause,
            },
        };
        let control = if pause {
            PfcControlAction::Pause
        } else {
            PfcControlAction::Resume
        };
        (Some(plan), Some(control))
    };
    ingress.occupancy_bytes[p] = depth;
    ingress.pause_asserted[p] = pause;
    let record = PfcThresholdTransitionRecord {
        key: trigger.key,
        node: trigger.node,
        queue_id: trigger.queue_id,
        controlled_link: ingress.controlled_link,
        priority: p as u8,
        xon_bytes: xon,
        xoff_bytes: xoff,
        buffer_capacity_bytes: ingress.buffer_capacity_bytes[p],
        amount_bytes: trigger.bytes,
        action,
        before_occupancy_bytes: before,
        before_asserted: asserted,
        after_occupancy_bytes: depth,
        after_asserted: pause,
        emitted,
    };
    (frame, Some(record))
}

/// The controller shares its event cursor with the control descriptor.
/// Install the packet at the triggering instant before issuing its child.
pub(in crate::scalar) fn deliver(
    plan: PfcFramePlan,
    channels: &[RemoteChannel],
    node_count: u64,
    parent: Event,
    cursor: &mut u64,
    insert: &mut impl FnMut(PacketDescriptor, u64) -> Result<(), ExecutionError>,
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    let index = plan.channel_index as usize;
    if index >= channels.len() {
        return Err(ExecutionError::UnknownLink(plan.header.controlled_link));
    }
    let channel = channels[index];
    let origin = parent.target;
    let payload = PayloadId::from_node_sequence(origin, node_count, *cursor)
        .ok_or(ExecutionError::PayloadSequenceOverflow(origin))?;
    insert(
        PacketDescriptor {
            id: payload,
            flow: plan.flow,
            size_bytes: 64,
            ecn_marked: false,
            kind: PacketKind::Pfc(plan.header),
        },
        parent.key.time_ns,
    )?;
    let time_ns = parent
        .key
        .time_ns
        .checked_add(channel.min_delay_ns)
        .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
    ChildEmission {
        target: channel.target,
        kind: EventKind::RemoteArrival,
        payload,
        time_ns,
    }
    .emit(origin, cursor, parent, children)
}
