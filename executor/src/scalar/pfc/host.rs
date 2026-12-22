//! Transmission selection and queue-pair backpressure at a host.

use super::*;
use crate::{CreditEgressState, FlowDescriptor};
use reception::Controllers;

/// The port borrows the physical queue in ring order, removing by position.
pub(in crate::scalar) trait Queue {
    fn slices(&self) -> (&[PayloadId], &[PayloadId]);
    fn head(&self) -> Option<PayloadId>;
    fn pop(&mut self) -> Option<PayloadId>;
    fn remove(&mut self, position: usize) -> Option<PayloadId>;
}

impl Queue for std::collections::VecDeque<PayloadId> {
    #[inline]
    fn slices(&self) -> (&[PayloadId], &[PayloadId]) {
        self.as_slices()
    }

    #[inline]
    fn head(&self) -> Option<PayloadId> {
        self.front().copied()
    }

    #[inline]
    fn pop(&mut self) -> Option<PayloadId> {
        self.pop_front()
    }

    #[inline]
    fn remove(&mut self, position: usize) -> Option<PayloadId> {
        self.remove(position)
    }
}

/// Under credit flow control, the head alone can claim service.
#[inline]
pub(in crate::scalar) fn credit_head(
    queue: &impl Queue,
    credit: CreditEgressState,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
) -> Result<Option<(PayloadId, u64)>, ExecutionError> {
    let Some(head) = queue.head() else {
        return Ok(None);
    };
    let units = credit.packet_units(packet(head)?.size_bytes);
    Ok((credit.available_credits >= units).then_some((head, units)))
}

/// The host may bypass paused priorities without reordering other packets.
#[inline(never)]
fn first(
    queue: &impl Queue,
    sets: &[impl Controllers; 8],
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    class: impl Fn(FlowId, PacketKind) -> Result<usize, ExecutionError>,
) -> Result<Option<usize>, ExecutionError> {
    let (left, right) = queue.slices();
    let (hit, _) = scan(left, right, &reception::mask(sets), |id| {
        let d = packet(id)?;
        class(d.flow, d.kind)
    })?;
    match hit {
        Some((position, _)) => Ok(Some(position)),
        None => Ok(None),
    }
}

/// Spend this ready token. The port may have been paused since it was issued.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn ready(
    node: NodeId,
    link: LinkId,
    queue: &mut impl Queue,
    busy: &mut Option<PayloadId>,
    pending: &mut bool,
    sets: Option<&[impl Controllers; 8]>,
    credit: Option<&mut CreditEgressState>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    class: impl Fn(FlowId, PacketKind) -> Result<usize, ExecutionError>,
) -> Result<Option<(LinkId, PayloadId)>, ExecutionError> {
    *pending = false;
    if busy.is_some() {
        return Err(ExecutionError::HostAlreadyTransmitting(node));
    }
    let payload = match (credit, sets) {
        (Some(credit), _) => {
            let Some((_, units)) = credit_head(queue, *credit, packet)? else {
                return Ok(None);
            };
            credit.available_credits = credit
                .available_credits
                .checked_sub(units)
                .ok_or(ExecutionError::InvalidSchedulerState(node))?;
            queue
                .pop()
                .ok_or(ExecutionError::InvalidSchedulerState(node))?
        }
        (None, Some(sets)) if order::any_paused(sets) => {
            let Some(position) = first(queue, sets, packet, class)? else {
                return Ok(None);
            };
            queue
                .remove(position)
                .ok_or(ExecutionError::InvalidSchedulerState(node))?
        }
        // No class is paused, so the head may leave.
        _ => {
            let Some(id) = queue.pop() else {
                return Ok(None);
            };
            id
        }
    };
    *busy = Some(payload);
    Ok(Some((link, payload)))
}

/// Departure accounting runs after reserving service but before issuing its child.
pub(in crate::scalar) struct Completion(bool);

#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn complete(
    parent: Event,
    queue: &impl Queue,
    busy: &mut Option<PayloadId>,
    pending: &mut bool,
    departed: &mut u64,
    control: Option<(&[impl Controllers; 8], Option<CreditEgressState>)>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    class: impl Fn(FlowId, PacketKind) -> Result<usize, ExecutionError>,
) -> Result<Completion, ExecutionError> {
    if !matches!(*busy, Some(id) if id == parent.payload) {
        return Err(ExecutionError::UnexpectedTxComplete {
            node: parent.target,
            expected: *busy,
            actual: parent.payload,
        });
    }
    *busy = None;
    *departed = departed
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(parent.target))?;
    let eligible = match control {
        Some((_, Some(credit))) => credit_head(queue, credit, packet)?.is_some(),
        Some((sets, None)) if order::any_paused(sets) => {
            first(queue, sets, packet, class)?.is_some()
        }
        _ => queue.head().is_some(),
    };
    let reserve = eligible && !*pending;
    if reserve {
        *pending = true;
    }
    Ok(Completion(reserve))
}

impl Completion {
    #[inline(always)]
    pub(in crate::scalar) fn issue(
        self,
        parent: Event,
        departure: Result<(), ExecutionError>,
        cursor: &mut u64,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        departure?;
        if self.0 {
            ChildEmission {
                target: parent.target,
                kind: EventKind::TxReady,
                payload: parent.payload,
                time_ns: parent.key.time_ns,
            }
            .emit(parent.target, cursor, parent, children)?;
        }
        Ok(())
    }
}

/// The data class is always the queue pair's own priority, independent
/// of the priority of a feedback packet on the reverse path.
pub(in crate::scalar) struct Link<'a, C, P> {
    pub controllers: &'a [C; 8],
    pub parked: &'a mut [P; 8],
    pub credit: Option<CreditEgressState>,
}

/// Capture the pre-transition projection only for a full trace.
#[inline(always)]
pub(in crate::scalar) fn snapshot(
    full: bool,
    generator: &crate::FlowGeneratorState,
    sender: &crate::RoceGenerator,
) -> Option<crate::RoceSenderView> {
    if full {
        Some(crate::RoceSenderView::of(generator, sender))
    } else {
        None
    }
}

/// A phase-one timer applies controller instants through the event time.
#[inline(always)]
pub(in crate::scalar) fn phase_one(
    parent: Event,
    id: FlowId,
    full: bool,
    frozen: bool,
    controller: &mut crate::DcqcnController,
) -> Option<crate::DcqcnTransitionRecord> {
    let bound = parent.key.time_ns.saturating_add(1);
    if let Some((before, advance)) = dcqcn_materialize(controller, frozen, bound) {
        if full && advance.applied_rate_change() {
            return Some(dcqcn_record(
                parent.key,
                parent.target,
                id,
                crate::DcqcnTransitionKind::Advance,
                bound,
                advance,
                false,
                before,
                *controller,
            ));
        }
    }
    None
}

#[inline(always)]
fn data_gate(
    sets: &[impl Controllers; 8],
    credit: Option<CreditEgressState>,
    class: u8,
) -> park::Gate {
    match credit {
        Some(c) => park::Gate::Credit(c),
        None => park::Gate::Controllers(sets[usize::from(class)].len()),
    }
}

/// Reject unrelated, stale and mistimed tokens before touching the sender.
#[inline(always)]
pub(in crate::scalar) fn armed(
    parent: Event,
    id: FlowId,
    generator: &crate::FlowGeneratorState,
) -> Result<&crate::RoceGenerator, ExecutionError> {
    let unexpected = ExecutionError::UnexpectedGeneratorEmission {
        node: parent.target,
        flow: id,
        payload: parent.payload,
    };
    let FlowGeneratorKind::Roce(sender) = &generator.kind else {
        return Err(unexpected);
    };
    if !sender.pacer_armed
        || sender.pacing_timer_payload != parent.payload
        || generator.next_emission.departure_time_ns != parent.key.time_ns
    {
        return Err(unexpected);
    }
    Ok(sender)
}

/// Consume the pacing token and advance the controller before testing the link.
#[inline(always)]
pub(in crate::scalar) fn activate(
    parent: Event,
    id: FlowId,
    full: bool,
    sender: &mut crate::RoceGenerator,
) -> Option<crate::DcqcnTransitionRecord> {
    sender.pacer_armed = false;
    let complete = sender.snd_una >= sender.pacer.total_bytes;
    phase_one(parent, id, full, complete, &mut sender.controller)
}

/// Commit a link-blocked tick without testing the transport window.
#[inline(always)]
pub(in crate::scalar) fn tick<'a>(
    id: FlowId,
    position: usize,
    generator: &mut crate::FlowGeneratorState,
    sender: &crate::RoceGenerator,
    link: Option<Link<'_, impl Controllers, impl reception::Parked>>,
    flow: impl Fn(FlowId) -> Result<&'a FlowDescriptor, ExecutionError>,
) -> Result<Option<park::Blocked>, ExecutionError> {
    if let Some(link) = link {
        let class = flow(id)?.priority;
        let gate = data_gate(link.controllers, link.credit, class);
        if let Some(step) = park::tick(gate, class, position, generator, sender) {
            step.insert(link.parked);
            return Ok(Some(step));
        }
    }
    Ok(None)
}

/// Transport may have changed pacing or completed the transfer. Commit
/// the sender and discard any obsolete pause park before posting records.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn respond<T>(
    parent: Event,
    flow: &FlowDescriptor,
    feedback: Option<(bool, crate::RoceAckHeader)>,
    position: usize,
    generators: &mut ProbedTable<'_, crate::FlowGeneratorState>,
    parked: Option<&mut [impl reception::Parked; 8]>,
    sender: &crate::RoceGenerator,
    before: Option<crate::RoceSenderView>,
    update: Result<T, ExecutionError>,
) -> Result<(T, Option<crate::MechanismTransitionRecord>), ExecutionError> {
    let next = update?;
    let action = match feedback {
        Some((true, header)) => Response::Nack(header),
        Some((false, header)) => Response::Ack(header),
        None => Response::Timeout,
    };
    let mut generator = generators[position];
    let (discard, row) = action.finish(
        parent,
        flow.priority,
        parked.is_some().then_some(position),
        &mut generator,
        sender,
        before,
    );
    generators.set(position, generator);
    remove(parked, flow.priority, discard);
    Ok((next, row))
}

#[inline(always)]
fn remove(parked: Option<&mut [impl reception::Parked; 8]>, class: u8, discard: Option<usize>) {
    if let (Some(sets), Some(index)) = (parked, discard) {
        sets[usize::from(class)].remove(index);
    }
}

/// The controller row, when present, precedes the corresponding sender row.
#[inline(always)]
pub(in crate::scalar) fn publish(
    full: bool,
    advance: Option<crate::DcqcnTransitionRecord>,
    row: Option<crate::MechanismTransitionRecord>,
    records: &mut Vec<crate::MechanismTransitionRecord>,
) {
    if full {
        if let Some(a) = advance {
            records.push(crate::MechanismTransitionRecord::Dcqcn(a));
        }
        if let Some(r) = row {
            records.push(r);
        }
    }
}
