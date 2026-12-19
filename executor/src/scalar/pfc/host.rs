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
fn first<'a>(
    queue: &impl Queue,
    sets: &[impl Controllers; 8],
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a FlowDescriptor, ExecutionError>,
) -> Result<Option<usize>, ExecutionError> {
    if queue.head().is_none() {
        return Ok(None);
    }
    let (left, right) = queue.slices();
    let (hit, _) = scan(left, right, &reception::mask(sets), |id| {
        reception::class(id, &packet, &flow)
    })?;
    Ok(hit.map(|(position, _)| position))
}

/// Spend this ready token. The port may have been paused since it was issued.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn ready<'a>(
    node: NodeId,
    link: LinkId,
    queue: &mut impl Queue,
    busy: &mut Option<PayloadId>,
    pending: &mut bool,
    control: Option<(&[impl Controllers; 8], Option<&mut CreditEgressState>)>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a FlowDescriptor, ExecutionError>,
) -> Result<Option<(LinkId, PayloadId)>, ExecutionError> {
    *pending = false;
    if busy.is_some() {
        return Err(ExecutionError::HostAlreadyTransmitting(node));
    }
    let payload = match control {
        None => {
            let Some(id) = queue.pop() else {
                return Ok(None);
            };
            id
        }
        Some((_, Some(credit))) => {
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
        Some((sets, None)) => {
            let Some(position) = first(queue, sets, packet, flow)? else {
                return Ok(None);
            };
            queue
                .remove(position)
                .ok_or(ExecutionError::InvalidSchedulerState(node))?
        }
    };
    *busy = Some(payload);
    Ok(Some((link, payload)))
}

/// Departure accounting runs after reserving service but before issuing its child.
pub(in crate::scalar) struct Completion(bool);

#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn complete<'a>(
    parent: Event,
    queue: &impl Queue,
    busy: &mut Option<PayloadId>,
    pending: &mut bool,
    departed: &mut u64,
    control: Option<(&[impl Controllers; 8], Option<CreditEgressState>)>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a FlowDescriptor, ExecutionError>,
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
        Some((sets, None)) => first(queue, sets, packet, flow)?.is_some(),
        None => queue.head().is_some(),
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

pub(in crate::scalar) enum Tick {
    Open(crate::RoceGenerator, Option<crate::RoceSenderView>),
    Blocked(Option<crate::MechanismTransitionRecord>),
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

/// Consume an armed tick before testing the transport window. A blocked
/// tick installs the parked sender and produces only observations.
#[inline(always)]
pub(in crate::scalar) fn tick<'a>(
    parent: Event,
    id: FlowId,
    position: usize,
    generators: &mut ProbedTable<'_, crate::FlowGeneratorState>,
    link: Option<Link<'_, impl Controllers, impl reception::Parked>>,
    flow: impl Fn(FlowId) -> Result<&'a FlowDescriptor, ExecutionError>,
    full: bool,
) -> Result<(Tick, Option<crate::DcqcnTransitionRecord>), ExecutionError> {
    let unexpected = ExecutionError::UnexpectedGeneratorEmission {
        node: parent.target,
        flow: id,
        payload: parent.payload,
    };
    let mut generator = generators[position];
    let FlowGeneratorKind::Roce(mut sender) = generator.kind else {
        return Err(unexpected);
    };
    if !sender.pacer_armed
        || sender.pacing_timer_payload != parent.payload
        || generator.next_emission.departure_time_ns != parent.key.time_ns
    {
        return Err(unexpected);
    }
    let before = snapshot(full, &generator, &sender);
    sender.pacer_armed = false;
    let complete = sender.snd_una >= sender.pacer.total_bytes;
    let advance = phase_one(parent, id, full, complete, &mut sender.controller);
    if let Some(link) = link {
        let class = flow(id)?.priority;
        let gate = data_gate(link.controllers, link.credit, class);
        if let Some(step) = park::tick(gate, class, position, &mut generator, &sender) {
            generators.set(position, generator);
            step.insert(link.parked);
            let row = step.record(parent, &generator, &sender, before);
            return Ok((Tick::Blocked(row), advance));
        }
    }
    Ok((Tick::Open(sender, before), advance))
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
