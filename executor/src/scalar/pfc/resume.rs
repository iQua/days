//! Host control reception. Only the final RESUME of a class visits its parked pairs.

use super::*;
use crate::{FlowGeneratorState, MechanismTransitionRecord};

/// The controller edit and descriptor consumption survive a failed restart.
/// The restart rows become observable together, before the first child write.
pub(in crate::scalar) struct HostStep {
    pub record: PfcControlTransitionRecord,
    pub terminal: PayloadId,
    pub ready: bool,
    pub cursor: u64,
    pub drained: bool,
    pub records: Vec<MechanismTransitionRecord>,
    pub result: Result<(), ExecutionError>,
}

impl Port {
    /// The queue is borrowed in ring order. The parked index supplies positions
    /// in flow order, so no host table scan or temporary list of pairs is needed.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::scalar) fn receive_host(
        self,
        parent: Event,
        header: PfcHeader,
        stop: u64,
        queue: (&[PayloadId], &[PayloadId]),
        class: impl Fn(PayloadId) -> Result<usize, ExecutionError>,
        generators: ProbedTable<'_, FlowGeneratorState>,
        pairs: &Option<Box<crate::HostSelectiveRoceState>>,
        next: impl FnMut() -> Option<usize>,
        priority: impl Fn(FlowId) -> Result<u8, ExecutionError>,
        children: &mut Vec<Event>,
    ) -> HostStep {
        let change = apply(self.controllers, self.paused, self.queue_id, parent, header);
        let mut step = HostStep {
            record: change.record,
            terminal: parent.payload,
            ready: self.ready,
            cursor: self.cursor,
            drained: false,
            records: Vec::new(),
            result: Ok(()),
        };
        if !change.released {
            return step;
        }
        let first = match scan(queue.0, queue.1, &change.paused, class) {
            Ok((first, _)) => first,
            Err(error) => {
                step.result = Err(error);
                return step;
            }
        };
        let mut ready = None;
        if self.in_service.is_none() && !self.ready {
            if let Some((_, payload)) = first {
                step.ready = true;
                ready = Some(payload);
            }
        }
        step.drained = true;
        let mut records = Vec::new();
        let mut timers = Vec::new();
        step.result = match restart_all(
            parent,
            stop,
            generators,
            pairs,
            next,
            priority,
            &mut records,
            &mut timers,
        ) {
            Ok(()) => {
                step.records = records;
                issue(parent, &mut step.cursor, ready, &timers, children)
            }
            Err(error) => Err(error),
        };
        step
    }
}

/// The parked pairs of one class, in flow order.
pub(in crate::scalar) fn members(set: &std::collections::BTreeSet<usize>) -> Vec<usize> {
    let mut positions = Vec::with_capacity(set.len());
    for &position in set.iter() {
        positions.push(position);
    }
    positions
}

pub(in crate::scalar) fn next(positions: &[usize], at: &mut usize) -> Option<usize> {
    let i = *at;
    if i < positions.len() {
        *at = i + 1;
        Some(positions[i])
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::scalar) fn restart_all(
    parent: Event,
    stop: u64,
    mut generators: ProbedTable<'_, FlowGeneratorState>,
    pairs: &Option<Box<crate::HostSelectiveRoceState>>,
    mut next: impl FnMut() -> Option<usize>,
    priority: impl Fn(FlowId) -> Result<u8, ExecutionError>,
    records: &mut Vec<MechanismTransitionRecord>,
    timers: &mut Vec<(PayloadId, u64)>,
) -> Result<(), ExecutionError> {
    while let Some(position) = next() {
        let mut generator = generators[position];
        let result = restart_one(parent, stop, &mut generator, pairs, &priority, records);
        generators.set(position, generator);
        if let Some(timer) = result? {
            timers.push(timer);
        }
    }
    Ok(())
}

/// A phase-zero release applies only controller instants strictly before the frame.
fn advance_before_resume(
    parent: Event,
    flow: FlowId,
    complete: bool,
    controller: &mut crate::DcqcnController,
    records: &mut Vec<MechanismTransitionRecord>,
) {
    let now = parent.key.time_ns;
    if let Some((previous, advance)) = dcqcn_materialize(controller, complete, now) {
        if advance.applied_rate_change() {
            records.push(MechanismTransitionRecord::Dcqcn(dcqcn_record(
                parent.key,
                parent.target,
                flow,
                crate::DcqcnTransitionKind::Advance,
                now,
                advance,
                false,
                previous,
                *controller,
            )));
        }
    }
}

/// Restart one pair released by a PFC RESUME or by returned link credits.
fn restart_one(
    parent: Event,
    stop: u64,
    generator: &mut FlowGeneratorState,
    pairs: &Option<Box<crate::HostSelectiveRoceState>>,
    priority: &impl Fn(FlowId) -> Result<u8, ExecutionError>,
    records: &mut Vec<MechanismTransitionRecord>,
) -> Result<Option<(PayloadId, u64)>, ExecutionError> {
    if let Some(pair) = selective::find_sender(pairs, generator.flow) {
        return selective::resume_one(parent, stop, generator, pair, priority, records);
    }
    match generator.kind {
        FlowGeneratorKind::Roce(mut sender) => {
            let before = crate::roce::RoceSenderView::of(generator, &sender);
            let flow = generator.flow;
            let now = parent.key.time_ns;
            let complete = sender.snd_una >= sender.pacer.total_bytes;
            advance_before_resume(parent, flow, complete, &mut sender.controller, records);
            let tick = restart_roce_pacer(generator, &mut sender, now, stop, false)?;
            settle_roce_sender(generator, &sender, generator.next_emission.status);
            generator.kind = FlowGeneratorKind::Roce(sender);
            records.push(roce_sender_record(
                parent.key,
                parent.target,
                flow,
                crate::RoceSenderKind::Resume,
                None,
                priority(flow)?,
                &sender,
                None,
                None,
                None,
                before,
                crate::roce::RoceSenderView::of(generator, &sender),
            ));
            Ok(tick.map(|time| (sender.pacing_timer_payload, time)))
        }
        FlowGeneratorKind::Hpcc(mut sender) => {
            let now = parent.key.time_ns;
            let tick = hpcc::restart_pacer(generator, &mut sender, now, stop, false)?;
            hpcc::settle_sender(generator, &sender, generator.next_emission.status);
            generator.kind = FlowGeneratorKind::Hpcc(sender);
            Ok(tick.map(|time| (sender.pacing_timer_payload, time)))
        }
        _ => Err(ExecutionError::InvalidSchedulerState(parent.target)),
    }
}

pub(in crate::scalar) fn issue(
    parent: Event,
    cursor: &mut u64,
    ready: Option<PayloadId>,
    timers: &[(PayloadId, u64)],
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    if let Some(payload) = ready {
        ChildEmission {
            target: parent.target,
            kind: EventKind::TxReady,
            payload,
            time_ns: parent.key.time_ns,
        }
        .emit(parent.target, cursor, parent, children)?;
    }
    let mut i = 0;
    while i < timers.len() {
        let (payload, time_ns) = timers[i];
        ChildEmission {
            target: parent.target,
            kind: EventKind::PacingTimer,
            payload,
            time_ns,
        }
        .emit(parent.target, cursor, parent, children)?;
        i += 1;
    }
    Ok(())
}
