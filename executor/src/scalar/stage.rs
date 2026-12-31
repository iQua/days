//! A host's stage transitions. The caller owns the stage and generator lookups, publications and
//! delivery. These steps decide the sender writes and which descriptors and children to issue.

use super::*;
use crate::{ConstantGenerator, FlowGeneratorState, ScheduledEmission, StageRole};

/// The source-local part of a released stage. A compute token never leaves the host.
#[derive(Clone, Copy)]
pub(super) enum Timer {
    Compute(u64),
    Notify(ConstantGenerator),
}

pub(super) enum Opening {
    Tcp,
    Roce,
    Timer(Timer),
}

/// Select the operation performed at the release instant. A constant generator
/// represents a zero-byte local timer or a whole-chunk notification.
pub(super) fn opening(
    kind: &FlowGeneratorKind,
    stage: Option<crate::CollectiveStage>,
) -> Option<Opening> {
    match kind {
        FlowGeneratorKind::Tcp(_) => Some(Opening::Tcp),
        FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_) | FlowGeneratorKind::Falcon(_) => {
            Some(Opening::Roce)
        }
        FlowGeneratorKind::Constant(c) => {
            let timer = match stage {
                Some(crate::CollectiveStage {
                    role: StageRole::Compute(compute),
                    ..
                }) => Timer::Compute(compute.duration_ns),
                _ => Timer::Notify(*c),
            };
            Some(Opening::Timer(timer))
        }
        _ => None,
    }
}

pub(super) struct Start {
    pub next: ScheduledEmission,
    pub request: Option<(PacketDescriptor, ChildEmission)>,
}

impl Timer {
    pub(super) fn start(
        self,
        host: NodeId,
        flow: FlowId,
        now: u64,
        stop: u64,
        nodes: u64,
        cursor: &mut u64,
    ) -> Result<Start, ExecutionError> {
        let (delay, size_bytes, kind) = match self {
            Self::Compute(duration) => (duration, 0, PacketKind::Data),
            Self::Notify(c) => (c.interval_ns, c.packet_size_bytes, PacketKind::StageNotify),
        };
        let deadline = now
            .checked_add(delay)
            .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
        if deadline > stop {
            return Ok(Start {
                next: ScheduledEmission {
                    status: GeneratorStatus::Stopped,
                    departure_time_ns: deadline,
                    payload: PayloadId(0),
                },
                request: None,
            });
        }
        let payload = allocate_payload_id(host, nodes, *cursor)
            .ok_or(ExecutionError::PayloadSequenceOverflow(host))?;
        *cursor = cursor
            .checked_add(1)
            .ok_or(ExecutionError::PayloadSequenceOverflow(host))?;
        Ok(Start {
            next: ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: deadline,
                payload,
            },
            request: Some((
                PacketDescriptor {
                    id: payload,
                    flow,
                    size_bytes,
                    ecn_marked: false,
                    kind,
                },
                ChildEmission {
                    target: host,
                    kind: EventKind::PacingTimer,
                    payload,
                    time_ns: deadline,
                },
            )),
        })
    }
}

fn finish(
    emission: &mut ScheduledEmission,
    host: NodeId,
    flow: FlowId,
    parent: Event,
) -> Result<(), ExecutionError> {
    if emission.status != GeneratorStatus::Scheduled
        || emission.payload != parent.payload
        || emission.departure_time_ns != parent.key.time_ns
    {
        return Err(ExecutionError::UnexpectedGeneratorEmission {
            node: host,
            flow,
            payload: parent.payload,
        });
    }
    emission.status = GeneratorStatus::Finished;
    Ok(())
}

pub(super) fn compute(
    host: NodeId,
    flow: FlowId,
    parent: Event,
    stage: Option<crate::CollectiveStage>,
    emission: &mut ScheduledEmission,
) -> Result<CompletionSignal, ExecutionError> {
    finish(emission, host, flow, parent)?;
    let Some(crate::CollectiveStage {
        role: StageRole::Compute(compute),
        ..
    }) = stage
    else {
        return Err(ExecutionError::UnexpectedGeneratorEmission {
            node: host,
            flow,
            payload: parent.payload,
        });
    };
    let delay_ns = compute.duration_ns;
    let origin_ns = parent
        .key
        .time_ns
        .checked_sub(delay_ns)
        .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
    Ok(CompletionSignal {
        ack_number: 0,
        origin_ns,
        delay_ns,
    })
}

/// The local cause uses only the lead. The remote delivery has a further lane delay.
pub(super) fn notify(
    host: NodeId,
    flow: FlowId,
    parent: Event,
    generator: &mut FlowGeneratorState,
) -> Result<(CompletionSignal, u64), ExecutionError> {
    let FlowGeneratorKind::Constant(c) = generator.kind else {
        return Err(ExecutionError::UnexpectedGeneratorEmission {
            node: host,
            flow,
            payload: parent.payload,
        });
    };
    finish(&mut generator.next_emission, host, flow, parent)?;
    generator.packets_emitted = 1;
    generator.bytes_emitted = c.packet_size_bytes;
    let completion = CompletionSignal {
        ack_number: 0,
        origin_ns: parent.key.time_ns - c.interval_ns,
        delay_ns: c.interval_ns,
    };
    Ok((completion, c.first_departure_ns))
}

pub(super) fn delivery(
    parent: Event,
    target: NodeId,
    lane_ns: u64,
) -> Result<ChildEmission, ExecutionError> {
    let time_ns = parent
        .key
        .time_ns
        .checked_add(lane_ns)
        .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
    Ok(ChildEmission {
        target,
        kind: EventKind::RemoteArrival,
        payload: parent.payload,
        time_ns,
    })
}

pub(super) fn arrival(chunk: u64) -> InboundProgress {
    InboundProgress::Segment {
        sequence: 0,
        bytes: chunk,
        advance: chunk,
    }
}

/// Update one local edge. Replaying a completed join produces no further row.
#[inline]
pub(super) fn complete(
    deps: &mut crate::StageDependencies,
    flow: FlowId,
    completed: FlowId,
    completion: CompletionSignal,
) -> Option<PendingCollectiveProgress> {
    if deps.local_complete() {
        return None;
    }
    let before = deps.local_completed;
    deps.local_completed += 1;
    Some(PendingCollectiveProgress {
        flow,
        cause: crate::CollectiveActivationCause::LocalCompletion,
        cause_flow: completed,
        arrival_bytes: 0,
        before_local_completed: before,
        before_inbound_complete: deps.inbound_complete(),
        before_inbound_bytes: deps.inbound_bytes_received,
        segment_sequence: 0,
        segment_bytes: 0,
        completion,
    })
}

/// Advance an incomplete join by the change in the receiver's in-order frontier. This can be
/// zero, or more than the size of the arriving segment when it filled a hole.
#[inline]
pub(super) fn receive(
    deps: &mut crate::StageDependencies,
    flow: FlowId,
    inbound: FlowId,
    progress: InboundProgress,
    node: NodeId,
) -> Result<Option<PendingCollectiveProgress>, ExecutionError> {
    if deps.inbound_complete() {
        return Ok(None);
    }
    let before = deps.inbound_bytes_received;
    let InboundProgress::Segment {
        sequence,
        bytes,
        advance,
    } = progress;
    let received = before
        .checked_add(advance)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    if received > deps.inbound_predecessor_bytes {
        return Err(ExecutionError::CounterOverflow(node));
    }
    deps.inbound_bytes_received = received;
    Ok(Some(PendingCollectiveProgress {
        flow,
        cause: crate::CollectiveActivationCause::InboundArrival,
        cause_flow: inbound,
        arrival_bytes: advance,
        before_local_completed: deps.local_completed,
        before_inbound_complete: false,
        before_inbound_bytes: before,
        segment_sequence: sequence,
        segment_bytes: bytes,
        completion: CompletionSignal::default(),
    }))
}

/// The generator has been prepared. Publication must wait until after the
/// progress row, including on the TCP path where there may be many packets.
pub(super) enum Publication {
    Tcp(TcpSendPlan),
    Bbr(super::host::bbr::Step),
    Timer(Option<(PacketDescriptor, ChildEmission)>),
    Pace(ChildEmission),
}

/// One host event whose stage progress is being published.
pub(super) struct Work {
    pub node: NodeDescriptor,
    pub parent: Event,
    pub causes: PendingCauses,
    pub children: Vec<Event>,
}

/// The engine that publishes one host event's stage progress. Each step visits one ready stage
/// or one unused cause.
pub(super) trait Batch {
    fn ready(
        &mut self,
        work: &mut Work,
    ) -> Result<Option<PendingCollectiveProgress>, ExecutionError>;
    fn prepare(&mut self, work: &mut Work, flow: FlowId) -> Result<Publication, ExecutionError>;
    fn record(
        &mut self,
        work: &mut Work,
        cause: PendingCollectiveProgress,
        ordinal: u64,
        activated: bool,
    ) -> Result<(), ExecutionError>;
    fn publish<const SPRAY: bool>(
        &mut self,
        work: &mut Work,
        plan: Publication,
    ) -> Result<(), ExecutionError>;
}

#[inline]
pub(super) fn activate<B: Batch, const SPRAY: bool>(
    batch: &mut B,
    work: &mut Work,
) -> Result<u64, ExecutionError> {
    let mut ordinal = 0_u64;
    while let Some(cause) = batch.ready(work)? {
        let plan = batch.prepare(work, cause.flow)?;
        batch.record(work, cause, ordinal, true)?;
        batch.publish::<SPRAY>(work, plan)?;
        ordinal = ordinal
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(work.node.id))?;
    }
    Ok(ordinal)
}

#[inline]
pub(super) fn finish_progress(
    batch: &mut impl Batch,
    work: &mut Work,
    mut ordinal: u64,
    mut next: impl FnMut() -> Option<PendingCollectiveProgress>,
) -> Result<(), ExecutionError> {
    while let Some(cause) = next() {
        batch.record(work, cause, ordinal, false)?;
        ordinal = ordinal
            .checked_add(1)
            .ok_or(ExecutionError::CounterOverflow(work.node.id))?;
    }
    Ok(())
}

/// Search the sorted suffix, skipping causes already taken. Count the
/// same prefix (including the terminal test) on a hit and on a miss.
pub(super) fn take(
    causes: &mut [Option<PendingCollectiveProgress>],
    flow: FlowId,
    mut next: impl FnMut() -> Option<(FlowId, usize)>,
) -> (Option<PendingCollectiveProgress>, usize) {
    let mut examined = 1_usize;
    while let Some((key, position)) = next() {
        if key != flow {
            break;
        }
        if let Some(cause) = causes[position].take() {
            return (Some(cause), examined);
        }
        examined += 1;
    }
    (None, examined)
}

pub(super) fn start_roce(
    generator: &mut FlowGeneratorState,
    pairs: &mut Option<Box<crate::HostSelectiveRoceState>>,
    host: NodeId,
    now: u64,
) -> Option<ChildEmission> {
    match generator.kind {
        FlowGeneratorKind::Roce(mut sender) => {
            if let Some((_, Some(c))) = selective::find_sender_mut(pairs, generator.flow) {
                c.state = crate::nscc::NsccState::new(&c.config, now);
            }
            sender.pacer.first_pacing_time_ns = now;
            sender.pacer_armed = true;
            generator.next_emission = ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: now,
                payload: sender.pacing_timer_payload,
            };
            generator.kind = FlowGeneratorKind::Roce(sender);
            Some(ChildEmission {
                target: host,
                kind: EventKind::PacingTimer,
                payload: sender.pacing_timer_payload,
                time_ns: now,
            })
        }
        FlowGeneratorKind::Hpcc(mut sender) => {
            sender.pacer.first_pacing_time_ns = now;
            sender.pacer_armed = true;
            generator.next_emission.departure_time_ns = now;
            generator.next_emission.payload = sender.pacing_timer_payload;
            generator.next_emission.status = GeneratorStatus::Scheduled;
            generator.kind = FlowGeneratorKind::Hpcc(sender);
            Some(ChildEmission {
                target: host,
                kind: EventKind::PacingTimer,
                payload: sender.pacing_timer_payload,
                time_ns: now,
            })
        }
        FlowGeneratorKind::Falcon(mut handle) => {
            handle.pacer_armed = true;
            generator.next_emission = ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: now,
                payload: handle.pacing_timer_payload,
            };
            generator.kind = FlowGeneratorKind::Falcon(handle);
            Some(ChildEmission {
                target: host,
                kind: EventKind::PacingTimer,
                payload: handle.pacing_timer_payload,
                time_ns: now,
            })
        }
        _ => None,
    }
}

pub(super) fn append_progress(
    rows: &mut Vec<crate::MechanismTransitionRecord>,
    record: Option<crate::CollectiveProgressRecord>,
) -> Option<()> {
    if let Some(row) = record {
        rows.push(crate::MechanismTransitionRecord::Collective(row));
        Some(())
    } else {
        None
    }
}
