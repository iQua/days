//! Prototype E: the static worker pool in the form that a proof needs.
//!
//! The worker and the coordinator are plain functions over a trait for their channels. Each
//! function has at most one loop. Waiting, sending, clocks, threads and panics are outside, in the
//! implementations of the two traits and in the runner. A batch carries all that a worker sends to
//! an owner in a round. Counters are plain integers that no decision reads.
//!
//! It takes the default variant only (static owners, `Totals`, no viewer, no fault injection, no
//! outbox bound). Every other caller keeps the code of the parent module.

use super::*;
use crate::fel::{Pending, PendingHeap, TimerMap};
use crate::scalar::TimerSearch;

/// What a worker receives.
enum Inbound {
    Command(Command),
    Batch(Batch),
}

#[derive(Clone, Copy)]
enum Command {
    /// Handle every event before `horizon_ns`, once `batches` batches of the round before are merged.
    Run { horizon_ns: u64, batches: u64 },
    /// Merge the last batches and report.
    Finish { batches: u64 },
}

/// All that one worker sends to an owner in a round.
struct Batch {
    round: u64,
    envelopes: Vec<RemoteEnvelope>,
    /// Sprayed and HPCC images only.
    side: Option<Box<SideData>>,
}

/// What some packets of a batch carry beside their descriptor.
struct SideData {
    spray: Vec<(NodeId, crate::SprayPacketChoice)>,
    hpcc: Vec<OutboundHpccInt>,
}

/// What a worker says after a round.
struct RoundReply {
    worker: u32,
    active: u32,
    round: u64,
    /// The least time of an event that is pending here or was sent in this round.
    least_ns: Option<u64>,
    owners: OwnerSet,
    events: u64,
}

/// `L` is what a worker hands over at the end: its processes.
enum Reply<L> {
    Ready {
        worker: usize,
        least_ns: Option<u64>,
    },
    Round(RoundReply),
    Finished(Box<Report<L>>),
    Failed(Box<ExecutionError>),
}

struct Report<L> {
    worker: usize,
    lps: Vec<L>,
    counters: Counters,
}

/// The channels and the clock of a worker.
trait WorkerLinks {
    /// Waits for the next message. `None` when the coordinator is gone.
    fn next(&mut self) -> Option<Inbound>;
    /// False when the receiver is gone.
    fn send(&mut self, owner: usize, batch: Batch) -> bool;
    fn reply(&mut self, reply: RoundReply) -> bool;
    /// A merged batch without its envelopes, for the next batches of this worker. How much memory
    /// it keeps is decided here.
    fn emptied(&mut self, batch: Batch) -> Batch;
    /// Nanoseconds since the start of the run, or zero unless a caller asked for times.
    fn now(&mut self) -> u64;
    /// A round starts. `first_ns` is the least pending time here.
    fn open(&mut self, first_ns: Option<u64>);
    /// A process ran in this round and sent `sent` events to others. An error ends the run.
    fn ran(
        &mut self,
        node: NodeId,
        events: u64,
        continuations: u64,
        sent: u64,
    ) -> Result<(), ExecutionError>;
}

/// The channels and the clock of the coordinator.
trait CoordinatorLinks<L> {
    fn command(&mut self, worker: usize, command: Command) -> bool;
    fn next(&mut self) -> Option<Reply<L>>;
    fn now(&mut self) -> u64;
    /// Tells the caller about a round.
    fn completed(&mut self, horizon_ns: u64, events: u64);
}

/// One worker's counters over the run.
#[derive(Clone, Copy, Default)]
struct Counters {
    active: u64,
    events: u64,
    envelopes: u64,
    most_events: u64,
    continuations: u64,
    probes: u64,
    pops: u64,
    batches_sent: u64,
    batches_merged: u64,
    early_batches: u64,
    busy_ns: u64,
    merge_ns: u64,
    early_merge_ns: u64,
}

// ---------------------------------------------------------------------------------------------
// The outgoing batches of a round
// ---------------------------------------------------------------------------------------------

/// The batch being filled for every owner.
struct Outgoing {
    batches: Vec<Batch>,
    /// Emptied batches that this worker merged, for its own next batches.
    spare: Vec<Batch>,
    /// The least time among the envelopes of this round.
    least_ns: Option<u64>,
    /// Envelopes of the run.
    envelopes: u64,
}

/// The earlier of two times, either of which may be missing.
#[inline(always)]
fn earlier(left: Option<u64>, right: Option<u64>) -> Option<u64> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.min(right)),
        (None, right) => right,
        (left, None) => left,
    }
}

/// The `round` of a batch that has no buffer yet.
const NO_BUFFER: u64 = u64::MAX;

fn empty_batch() -> Batch {
    Batch {
        round: NO_BUFFER,
        envelopes: Vec::new(),
        side: None,
    }
}

/// The worker that owns `target`.
#[inline(always)]
fn owner_of(placement: &StaticPlacement, target: NodeId) -> Result<(usize, usize), ExecutionError> {
    match usize::try_from(target.0) {
        Ok(slot) => match placement.locate(slot) {
            Some(owner) => Ok(owner),
            None => Err(ExecutionError::UnknownNode(target)),
        },
        Err(_) => Err(ExecutionError::UnknownNode(target)),
    }
}

impl Outgoing {
    /// Gives every owner a buffer, the ones merged last first: they are most likely in the cache.
    fn open(&mut self) {
        self.least_ns = None;
        let mut owner = 0;
        while owner < self.batches.len() {
            if self.batches[owner].round == NO_BUFFER {
                if let Some(spare) = self.spare.pop() {
                    self.batches[owner] = spare;
                }
            }
            owner += 1;
        }
    }

    #[inline(always)]
    fn put(&mut self, owner: usize, envelope: RemoteEnvelope) {
        self.least_ns = earlier(self.least_ns, Some(envelope.event.key.time_ns));
        self.envelopes += 1;
        self.batches[owner].envelopes.push(envelope);
    }

    fn side(&mut self, owner: usize) -> &mut SideData {
        let side = &mut self.batches[owner].side;
        if side.is_none() {
            *side = Some(Box::new(SideData {
                spray: Vec::new(),
                hpcc: Vec::new(),
            }));
        }
        match side {
            Some(side) => side,
            None => unreachable!("a side was just put there"),
        }
    }

    /// Keeps an emptied batch.
    fn keep(&mut self, batch: Batch) {
        if self.spare.len() < 2 * self.batches.len() {
            self.spare.push(batch);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// One process
// ---------------------------------------------------------------------------------------------

/// Buffers of the event loop, reused for every process.
#[derive(Default)]
struct Buffers {
    children: Vec<Event>,
    superseded: Vec<crate::scalar::SupersededTimer>,
    hpcc: Vec<OutboundHpccInt>,
}

/// The next event of a process: the child that continues its parent, or the least pending event
/// if it is due.
#[inline(always)]
fn next_event<H: PendingHeap, M: TimerMap + TimerSearch>(
    lp: &mut CpuLp<'_, H, M>,
    continuation: Option<Event>,
    horizon_ns: u64,
) -> Result<Option<Event>, ExecutionError> {
    if continuation.is_some() {
        return Ok(continuation);
    }
    match lp.futures.peek_key() {
        Some(key) if key.time_ns < horizon_ns => lp.futures.pop(),
        _ => Ok(None),
    }
}

/// Calls the handler of one event. Returns the packet of the event if it is pinned.
#[inline(always)]
fn call<
    const HPCC: bool,
    const SPRAY: bool,
    const SWIFT: bool,
    H: PendingHeap,
    M: TimerMap + TimerSearch,
>(
    lp: &mut CpuLp<'_, H, M>,
    parent: Event,
    buffers: &mut Buffers,
) -> Result<Option<PayloadId>, ExecutionError> {
    let kept = if lp.pinned_packets.contains(&parent.payload) {
        Some(lp.transitions.packet_descriptor(parent.payload)?)
    } else {
        None
    };
    if HPCC {
        lp.transitions.dispatch_inner::<HPCC, SPRAY, SWIFT>(
            parent,
            &mut buffers.children,
            Some(&mut buffers.hpcc),
        )?;
    } else {
        lp.transitions
            .dispatch_inner::<HPCC, SPRAY, SWIFT>(parent, &mut buffers.children, None)?;
    }
    match kept {
        Some(packet) => {
            lp.transitions.install_packet(packet)?;
            Ok(Some(packet.id))
        }
        None => Ok(None),
    }
}

/// Removes the timers that the call replaced. They are timers of this process.
#[inline(always)]
fn withdraw_timers<H: PendingHeap, M: TimerMap + TimerSearch>(
    lp: &mut CpuLp<'_, H, M>,
    buffers: &mut Buffers,
) -> Result<(), ExecutionError> {
    lp.transitions
        .take_superseded_timers(&mut buffers.superseded);
    while let Some(timer) = buffers.superseded.pop() {
        lp.futures.remove_superseded_timer(timer)?;
    }
    Ok(())
}

/// The only child of `event`, if it can run at once without passing through the event list.
#[inline(always)]
fn continues<H: PendingHeap, M: TimerMap + TimerSearch>(
    lp: &CpuLp<'_, H, M>,
    parent: Event,
    children: &[Event],
) -> Option<Event> {
    if children.len() == 1 {
        let child = children[0];
        if is_same_time_tx_ready_continuation(parent, child, lp.node.id, lp.futures.peek_key()) {
            return Some(child);
        }
    }
    None
}

/// Puts one event for another process into the batch of its owner. The packet goes with it, unless
/// this process still transmits it. A packet that leaves without a transmission is the one of the
/// parent or a new one, so only the one of the parent can be `pinned`.
#[inline(always)]
fn send_child<const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    lp: &mut CpuLp<'_, H, M>,
    child: Event,
    pinned: Option<PayloadId>,
    placement: &StaticPlacement,
    outgoing: &mut Outgoing,
) -> Result<(), ExecutionError> {
    let kept = match pinned {
        Some(payload) => payload == child.payload,
        None => false,
    };
    let packet = lp.transitions.hand_over(child.payload, kept)?;
    let (owner, _) = owner_of(placement, child.target)?;
    if SPRAY {
        if let Some(value) = lp.transitions.spray_packet_choice(child.payload) {
            let choice = crate::SprayPacketChoice {
                payload: child.payload,
                value,
            };
            outgoing.side(owner).spray.push((child.target, choice));
        }
    }
    outgoing.put(
        owner,
        RemoteEnvelope {
            event: child,
            packet,
        },
    );
    Ok(())
}

/// Takes the children of one call. A trait for the same reason as `Process`: the loop over the
/// children must not name the lifetime of the process.
trait Children<const SPRAY: bool> {
    fn place(
        &mut self,
        child: Event,
        pinned: Option<PayloadId>,
        placement: &StaticPlacement,
        outgoing: &mut Outgoing,
    ) -> Result<(), ExecutionError>;
}

impl<const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch> Children<SPRAY>
    for CpuLp<'_, H, M>
{
    /// Puts one child into this process's event list or into a batch.
    #[inline(always)]
    fn place(
        &mut self,
        child: Event,
        pinned: Option<PayloadId>,
        placement: &StaticPlacement,
        outgoing: &mut Outgoing,
    ) -> Result<(), ExecutionError> {
        if child.target == self.node.id {
            self.futures.insert(child)
        } else {
            send_child::<SPRAY, _, _>(self, child, pinned, placement, outgoing)
        }
    }
}

/// Places the children of one call.
#[inline(always)]
fn place_children<const SPRAY: bool, P: Children<SPRAY>>(
    process: &mut P,
    children: &mut Vec<Event>,
    pinned: Option<PayloadId>,
    placement: &StaticPlacement,
    outgoing: &mut Outgoing,
) -> Result<(), ExecutionError> {
    let mut read = 0;
    while read < children.len() {
        process.place(children[read], pinned, placement, outgoing)?;
        read += 1;
    }
    children.clear();
    Ok(())
}

/// Moves the telemetry of one process's calls into the batches.
fn place_telemetry(
    buffers: &mut Buffers,
    placement: &StaticPlacement,
    outgoing: &mut Outgoing,
) -> Result<(), ExecutionError> {
    while let Some(item) = buffers.hpcc.pop() {
        let (owner, _) = owner_of(placement, item.target)?;
        outgoing.side(owner).hpcc.push(item);
    }
    Ok(())
}

/// Handles one event of a process. Returns the child that continues it, if there is one.
#[inline(always)]
fn run_event<
    const HPCC: bool,
    const SPRAY: bool,
    const SWIFT: bool,
    H: PendingHeap,
    M: TimerMap + TimerSearch,
>(
    lp: &mut CpuLp<'_, H, M>,
    parent: Event,
    buffers: &mut Buffers,
    placement: &StaticPlacement,
    outgoing: &mut Outgoing,
) -> Result<Option<Event>, ExecutionError> {
    let pinned = call::<HPCC, SPRAY, SWIFT, _, _>(lp, parent, buffers)?;
    withdraw_timers(lp, buffers)?;
    let continuation = continues(lp, parent, &buffers.children);
    if continuation.is_some() {
        buffers.children.clear();
    } else {
        place_children::<SPRAY, _>(lp, &mut buffers.children, pinned, placement, outgoing)?;
    }
    Ok(continuation)
}

/// A process as its event loop sees it. Aeneas does not translate a loop that passes on a
/// `&mut CpuLp<'_>` and gets a value back, so the loop is generic and never names the lifetime.
trait Process<const HPCC: bool, const SPRAY: bool, const SWIFT: bool> {
    fn next(
        &mut self,
        continuation: Option<Event>,
        horizon_ns: u64,
    ) -> Result<Option<Event>, ExecutionError>;
    fn run(
        &mut self,
        parent: Event,
        buffers: &mut Buffers,
        placement: &StaticPlacement,
        outgoing: &mut Outgoing,
    ) -> Result<Option<Event>, ExecutionError>;
}

impl<
    const HPCC: bool,
    const SPRAY: bool,
    const SWIFT: bool,
    H: PendingHeap,
    M: TimerMap + TimerSearch,
> Process<HPCC, SPRAY, SWIFT> for CpuLp<'_, H, M>
{
    #[inline(always)]
    fn next(
        &mut self,
        continuation: Option<Event>,
        horizon_ns: u64,
    ) -> Result<Option<Event>, ExecutionError> {
        next_event(self, continuation, horizon_ns)
    }

    #[inline(always)]
    fn run(
        &mut self,
        parent: Event,
        buffers: &mut Buffers,
        placement: &StaticPlacement,
        outgoing: &mut Outgoing,
    ) -> Result<Option<Event>, ExecutionError> {
        run_event::<HPCC, SPRAY, SWIFT, _, _>(self, parent, buffers, placement, outgoing)
    }
}

/// Handles every due event of one process. Returns the number of events and of continuations.
fn run_process<
    const HPCC: bool,
    const SPRAY: bool,
    const SWIFT: bool,
    P: Process<HPCC, SPRAY, SWIFT>,
>(
    process: &mut P,
    horizon_ns: u64,
    buffers: &mut Buffers,
    placement: &StaticPlacement,
    outgoing: &mut Outgoing,
) -> Result<(u64, u64), ExecutionError> {
    let mut events = 0;
    let mut continuations = 0;
    let mut continuation = None;
    while let Some(parent) = process.next(continuation, horizon_ns)? {
        continuation = process.run(parent, buffers, placement, outgoing)?;
        events += 1;
        if continuation.is_some() {
            continuations += 1;
        }
    }
    if HPCC {
        place_telemetry(buffers, placement, outgoing)?;
    }
    Ok((events, continuations))
}

// ---------------------------------------------------------------------------------------------
// The worker
// ---------------------------------------------------------------------------------------------

struct Worker<'image, H = BinaryHeap<Pending>, M = BTreeMap<EventKey, Event>> {
    worker: usize,
    lps: Vec<CpuLp<'image, H, M>>,
    index: OwnerFrontierIndex,
    buffers: Buffers,
    outgoing: Outgoing,
    counters: Counters,
    /// The round to run next.
    round: u64,
    /// The horizon of the round before: a batch holds no earlier event.
    past_ns: Option<u64>,
    /// The command to carry out, once its batches are merged.
    command: Option<Command>,
    /// Batches of the round before that are merged.
    merged: u64,
    /// Batches of the current round that arrived before its command.
    early: Vec<Batch>,
}

/// Builds the worker `worker` of `workers` from its processes.
fn open_worker<'image, H: PendingHeap, M: TimerMap + TimerSearch>(
    worker: usize,
    workers: usize,
    lps: Vec<CpuLp<'image, H, M>>,
) -> Result<Worker<'image, H, M>, ExecutionError> {
    let mut opened = Worker {
        worker,
        index: OwnerFrontierIndex::new(lps.len()),
        lps,
        buffers: Buffers {
            children: Vec::new(),
            superseded: Vec::new(),
            hpcc: Vec::new(),
        },
        outgoing: Outgoing {
            batches: empty_batches(workers),
            spare: Vec::new(),
            least_ns: None,
            envelopes: 0,
        },
        counters: Counters::default(),
        round: 0,
        past_ns: None,
        command: None,
        merged: 0,
        early: Vec::new(),
    };
    fill_index(&mut opened)?;
    Ok(opened)
}

fn empty_batches(workers: usize) -> Vec<Batch> {
    let mut batches = Vec::new();
    while batches.len() < workers {
        batches.push(empty_batch());
    }
    batches
}

/// Enters the least pending time of every process.
fn fill_index<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
) -> Result<(), ExecutionError> {
    let mut slot = 0;
    while slot < state.lps.len() {
        enter(state, slot)?;
        slot += 1;
    }
    Ok(())
}

/// Enters the least pending time of the process in `slot`.
fn enter<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    slot: usize,
) -> Result<(), ExecutionError> {
    let (node, next) = (state.lps[slot].node.id, state.lps[slot].next_key());
    state
        .index
        .update(slot, node, next, &mut state.counters.probes)
}

/// Installs one event from another process and its packet.
#[inline(always)]
fn merge_envelope<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    envelope: &RemoteEnvelope,
    past_ns: u64,
    placement: &StaticPlacement,
) -> Result<(), ExecutionError> {
    let target = envelope.event.target;
    let (owner, slot) = owner_of(placement, target)?;
    if owner != state.worker {
        return Err(ExecutionError::UnknownNode(target));
    }
    let time_ns = envelope.event.key.time_ns;
    if time_ns < past_ns {
        return Err(ExecutionError::RemoteEventBeforeHorizon {
            key: envelope.event.key,
            exclusive_horizon_ns: u128::from(past_ns),
        });
    }
    match state.lps.get_mut(slot) {
        Some(lp) if lp.node.id == target => {
            lp.transitions.install_packet(envelope.packet)?;
            lp.futures.insert(envelope.event)?;
            state
                .index
                .lower(slot, target, envelope.event.key, &mut state.counters.probes)
        }
        _ => Err(ExecutionError::UnknownNode(target)),
    }
}

/// The process that `target` names, if this worker owns it. No `?` here and at its callers: the
/// library model of `?` cannot give a reference back.
fn owned<'state, 'image, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &'state mut Worker<'image, H, M>,
    target: NodeId,
    placement: &StaticPlacement,
) -> Result<&'state mut CpuLp<'image, H, M>, ExecutionError> {
    let worker = state.worker;
    match owner_of(placement, target) {
        Ok((owner, slot)) => match state.lps.get_mut(slot) {
            Some(lp) if owner == worker && lp.node.id == target => Ok(lp),
            _ => Err(ExecutionError::UnknownNode(target)),
        },
        Err(error) => Err(error),
    }
}

#[inline(always)]
fn merge_record<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    item: OutboundHpccInt,
    placement: &StaticPlacement,
) -> Result<(), ExecutionError> {
    match owned(state, item.target, placement) {
        Ok(lp) => lp.transitions.install_hpcc_int(item.packet, item.record),
        Err(error) => Err(error),
    }
}

fn merge_telemetry<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    items: &mut Vec<OutboundHpccInt>,
    placement: &StaticPlacement,
) -> Result<(), ExecutionError> {
    while let Some(item) = items.pop() {
        merge_record(state, item, placement)?;
    }
    Ok(())
}

#[inline(always)]
fn merge_choice<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    (target, choice): (NodeId, crate::SprayPacketChoice),
    placement: &StaticPlacement,
) -> Result<(), ExecutionError> {
    match owned(state, target, placement) {
        Ok(lp) => {
            lp.transitions
                .install_spray_choice(choice.payload, choice.value);
            Ok(())
        }
        Err(error) => Err(error),
    }
}

fn merge_choices<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    choices: &mut Vec<(NodeId, crate::SprayPacketChoice)>,
    placement: &StaticPlacement,
) -> Result<(), ExecutionError> {
    while let Some(choice) = choices.pop() {
        merge_choice(state, choice, placement)?;
    }
    Ok(())
}

fn merge_envelopes<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    envelopes: &[RemoteEnvelope],
    past_ns: u64,
    placement: &StaticPlacement,
) -> Result<(), ExecutionError> {
    let mut read = 0;
    while read < envelopes.len() {
        merge_envelope(state, &envelopes[read], past_ns, placement)?;
        read += 1;
    }
    Ok(())
}

/// Merges one batch of the round before and keeps its buffer.
fn merge_batch<const HPCC: bool, const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    mut batch: Batch,
    past_ns: u64,
    placement: &StaticPlacement,
    links: &mut impl WorkerLinks,
) -> Result<(), ExecutionError> {
    let started = links.now();
    if HPCC || SPRAY {
        if let Some(side) = &mut batch.side {
            merge_telemetry(state, &mut side.hpcc, placement)?;
            merge_choices(state, &mut side.spray, placement)?;
        }
    }
    merge_envelopes(state, &batch.envelopes, past_ns, placement)?;
    state.outgoing.keep(links.emptied(batch));
    state.merged += 1;
    let spent = links.now() - started;
    state.counters.batches_merged += 1;
    state.counters.merge_ns += spent;
    if state.command.is_none() {
        state.counters.early_batches += 1;
        state.counters.early_merge_ns += spent;
    }
    Ok(())
}

/// Handles the due events of the process in `slot`, which is the first of the index. It keeps its
/// place there while it runs and gets its new time once.
#[inline(always)]
fn run_first<const HPCC: bool, const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    slot: usize,
    horizon_ns: u64,
    placement: &StaticPlacement,
    links: &mut impl WorkerLinks,
) -> Result<(), ExecutionError> {
    let before = state.outgoing.envelopes;
    let lp = &mut state.lps[slot];
    let (events, continuations) = if !HPCC && !SPRAY && lp.transitions.has_swift() {
        run_process::<false, false, true, _>(
            lp,
            horizon_ns,
            &mut state.buffers,
            placement,
            &mut state.outgoing,
        )?
    } else {
        run_process::<HPCC, SPRAY, false, _>(
            lp,
            horizon_ns,
            &mut state.buffers,
            placement,
            &mut state.outgoing,
        )?
    };
    let (node, next) = (lp.node.id, lp.next_key());
    state
        .index
        .update(slot, node, next, &mut state.counters.probes)?;
    state.counters.active += 1;
    state.counters.events += events;
    state.counters.continuations += continuations;
    state.counters.most_events = state.counters.most_events.max(events);
    links.ran(
        node,
        events,
        continuations,
        state.outgoing.envelopes - before,
    )
}

/// The process with the least next time, if it is due.
#[inline(always)]
fn first_due<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    horizon_ns: u64,
) -> Option<usize> {
    match state
        .index
        .peek_min(&mut state.counters.pops, &mut state.counters.probes)
    {
        Some(first) if first.time_ns < horizon_ns => Some(first.owner_slot),
        _ => None,
    }
}

/// Handles every process that is due, the least next time first.
fn run_processes<const HPCC: bool, const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    horizon_ns: u64,
    placement: &StaticPlacement,
    links: &mut impl WorkerLinks,
) -> Result<(), ExecutionError> {
    while let Some(slot) = first_due(state, horizon_ns) {
        run_first::<HPCC, SPRAY, _, _>(state, slot, horizon_ns, placement, links)?;
    }
    Ok(())
}

/// The least pending time of this worker's processes.
#[inline(always)]
fn least_pending<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
) -> Option<u64> {
    match state
        .index
        .peek_min(&mut state.counters.pops, &mut state.counters.probes)
    {
        Some(first) => Some(first.time_ns),
        None => None,
    }
}

/// Sends every batch of the round. Returns the owners sent to.
fn send_batches<H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    links: &mut impl WorkerLinks,
) -> Result<OwnerSet, ExecutionError> {
    let mut owners = OwnerSet::new(state.outgoing.batches.len());
    let mut owner = 0;
    while owner < state.outgoing.batches.len() {
        if !state.outgoing.batches[owner].envelopes.is_empty() {
            let mut batch = std::mem::replace(&mut state.outgoing.batches[owner], empty_batch());
            batch.round = state.round;
            if !links.send(owner, batch) {
                return Err(ExecutionError::WorkerChannelDisconnected);
            }
            owners.insert(owner);
            state.counters.batches_sent += 1;
        }
        owner += 1;
    }
    Ok(owners)
}

/// One round: run, send, reply.
fn run_round<const HPCC: bool, const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    horizon_ns: u64,
    placement: &StaticPlacement,
    links: &mut impl WorkerLinks,
) -> Result<(), ExecutionError> {
    links.open(state.index.first_ns());
    let started = links.now();
    let (active, events) = (state.counters.active, state.counters.events);
    state.outgoing.open();
    run_processes::<HPCC, SPRAY, _, _>(state, horizon_ns, placement, links)?;
    let least_ns = earlier(least_pending(state), state.outgoing.least_ns);
    if least_ns.is_some_and(|least_ns| least_ns < horizon_ns) {
        return Err(ExecutionError::WorkerFailed {
            worker: state.worker,
            round: state.round,
        });
    }
    let owners = send_batches(state, links)?;
    state.counters.busy_ns += links.now() - started;
    let reply = RoundReply {
        worker: state.worker as u32,
        active: (state.counters.active - active) as u32,
        round: state.round,
        least_ns,
        owners,
        events: state.counters.events - events,
    };
    state.round += 1;
    state.past_ns = Some(horizon_ns);
    state.command = None;
    state.merged = 0;
    if links.reply(reply) {
        Ok(())
    } else {
        Err(ExecutionError::WorkerChannelDisconnected)
    }
}

/// Merges the batches that arrived before this worker finished the round they belong to.
fn merge_early<const HPCC: bool, const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    past_ns: u64,
    placement: &StaticPlacement,
    links: &mut impl WorkerLinks,
) -> Result<(), ExecutionError> {
    while let Some(batch) = state.early.pop() {
        merge_batch::<HPCC, SPRAY, _, _>(state, batch, past_ns, placement, links)?;
    }
    Ok(())
}

/// Takes one message. A batch belongs to the round before, or it is one round early.
#[inline(always)]
fn take<const HPCC: bool, const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    message: Inbound,
    placement: &StaticPlacement,
    links: &mut impl WorkerLinks,
) -> Result<(), ExecutionError> {
    match (message, state.past_ns) {
        (Inbound::Command(command), _) if state.command.is_none() => {
            state.command = Some(command);
            Ok(())
        }
        (Inbound::Batch(batch), Some(past_ns)) if batch.round + 1 == state.round => {
            merge_batch::<HPCC, SPRAY, _, _>(state, batch, past_ns, placement, links)
        }
        (Inbound::Batch(batch), _) if batch.round == state.round => {
            state.early.push(batch);
            Ok(())
        }
        _ => Err(ExecutionError::WorkerChannelDisconnected),
    }
}

/// The number of batches that `command` waits for.
#[inline(always)]
fn announced(command: Command) -> u64 {
    match command {
        Command::Run { batches, .. } => batches,
        Command::Finish { batches } => batches,
    }
}

/// The command to carry out now, if all its batches are merged.
#[inline(always)]
fn ready(command: Option<Command>, merged: u64) -> Result<Option<Command>, ExecutionError> {
    match command {
        Some(waiting) => {
            let batches = announced(waiting);
            if merged > batches {
                Err(ExecutionError::WorkerChannelDisconnected)
            } else if merged == batches {
                Ok(command)
            } else {
                Ok(None)
            }
        }
        None => Ok(None),
    }
}

/// The whole life of a worker. Returns when the coordinator says so.
fn work<const HPCC: bool, const SPRAY: bool, H: PendingHeap, M: TimerMap + TimerSearch>(
    state: &mut Worker<'_, H, M>,
    placement: &StaticPlacement,
    links: &mut impl WorkerLinks,
) -> Result<(), ExecutionError> {
    loop {
        match ready(state.command, state.merged)? {
            Some(Command::Run { horizon_ns, .. }) => {
                run_round::<HPCC, SPRAY, _, _>(state, horizon_ns, placement, links)?;
                merge_early::<HPCC, SPRAY, _, _>(state, horizon_ns, placement, links)?;
            }
            Some(Command::Finish { .. }) => return Ok(()),
            None => match links.next() {
                Some(message) => take::<HPCC, SPRAY, _, _>(state, message, placement, links)?,
                None => return Err(ExecutionError::WorkerChannelDisconnected),
            },
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The coordinator
// ---------------------------------------------------------------------------------------------

struct Coordinator<L> {
    /// The least pending or sent time that each worker reported.
    least_ns: Vec<Option<u64>>,
    /// The batches that each owner must merge before the next round. The owners are the workers
    /// and, in a partition, the runner that takes the exports.
    batches: Vec<u64>,
    replied: Vec<bool>,
    round: u64,
    /// The horizon of the round before.
    before_ns: Option<u64>,
    /// Events and active processes of the current round.
    events: u64,
    active: u64,
    lps: Vec<L>,
    totals: CpuRunTotals,
}

/// Sends one command to every worker, with the number of batches it must merge first.
fn command_all<L>(
    state: &mut Coordinator<L>,
    links: &mut impl CoordinatorLinks<L>,
    horizon_ns: Option<u64>,
) -> Result<(), ExecutionError> {
    let mut worker = 0;
    while worker < state.replied.len() {
        let batches = state.batches[worker];
        state.batches[worker] = 0;
        let command = match horizon_ns {
            Some(horizon_ns) => Command::Run {
                horizon_ns,
                batches,
            },
            None => Command::Finish { batches },
        };
        if !links.command(worker, command) {
            return Err(ExecutionError::WorkerChannelDisconnected);
        }
        state.replied[worker] = false;
        worker += 1;
    }
    Ok(())
}

/// Counts one batch for every owner in the set.
#[inline(always)]
fn count_batches(batches: &mut [u64], owners: &OwnerSet) {
    let words = owners.words();
    let mut index = 0;
    while index < words.len() {
        count_word(batches, index * 64, words[index]);
        index += 1;
    }
}

/// Adds one batch for each owner in one word of the set.
#[inline(always)]
fn count_word(batches: &mut [u64], first: usize, word: u64) {
    let mut rest = word;
    while rest != 0 {
        batches[first + rest.trailing_zeros() as usize] += 1;
        rest &= rest - 1;
    }
}

/// Takes one reply of the current round.
#[inline(always)]
fn take_reply<L>(state: &mut Coordinator<L>, reply: Reply<L>) -> Result<(), ExecutionError> {
    match reply {
        Reply::Ready { worker, least_ns } if !state.replied[worker] => {
            state.replied[worker] = true;
            state.least_ns[worker] = least_ns;
            Ok(())
        }
        Reply::Round(reply)
            if reply.round == state.round && !state.replied[reply.worker as usize] =>
        {
            state.replied[reply.worker as usize] = true;
            state.least_ns[reply.worker as usize] = reply.least_ns;
            state.active += u64::from(reply.active);
            state.events += reply.events;
            count_batches(&mut state.batches, &reply.owners);
            Ok(())
        }
        Reply::Finished(mut report) if !state.replied[report.worker] => {
            state.replied[report.worker] = true;
            add_report(&mut state.totals, &report.counters);
            state.lps.append(&mut report.lps);
            Ok(())
        }
        Reply::Failed(error) => Err(*error),
        _ => Err(ExecutionError::WorkerChannelDisconnected),
    }
}

/// Waits for one reply and takes it.
#[inline(always)]
fn take_next<L>(
    state: &mut Coordinator<L>,
    links: &mut impl CoordinatorLinks<L>,
) -> Result<(), ExecutionError> {
    match links.next() {
        Some(reply) => take_reply(state, reply),
        None => Err(ExecutionError::WorkerChannelDisconnected),
    }
}

/// Takes one reply of every worker.
fn take_replies<L>(
    state: &mut Coordinator<L>,
    links: &mut impl CoordinatorLinks<L>,
) -> Result<(), ExecutionError> {
    let mut left = state.replied.len();
    while left != 0 {
        take_next(state, links)?;
        left -= 1;
    }
    Ok(())
}

/// One round up to `horizon_ns`: its commands, its replies, its counters.
fn command_round<L>(
    state: &mut Coordinator<L>,
    links: &mut impl CoordinatorLinks<L>,
    first_ns: u64,
    horizon_ns: u64,
) -> Result<(), ExecutionError> {
    let started = links.now();
    command_all(state, links, Some(horizon_ns))?;
    let commanded = links.now();
    take_replies(state, links)?;
    let done = links.now();
    let before_ns = match state.before_ns {
        Some(before_ns) => before_ns,
        None => first_ns,
    };
    let totals = &mut state.totals;
    totals.rounds += 1;
    totals.events += u128::from(state.events);
    totals.active_lps += u128::from(state.active);
    totals.max_events_per_round = totals.max_events_per_round.max(state.events);
    totals.max_active_lps = totals.max_active_lps.max(state.active as usize);
    totals.horizon_advance_ns += u128::from(horizon_ns - before_ns);
    totals.coordinator_partition_ns += u128::from(commanded - started);
    totals.worker_wait_ns += u128::from(done - commanded);
    totals.round_wall_time_ns += u128::from(done - started);
    links.completed(horizon_ns, state.events);
    state.before_ns = Some(horizon_ns);
    state.round += 1;
    state.events = 0;
    state.active = 0;
    Ok(())
}

/// Rounds until nothing is pending before `run_end`, which is at most the largest `u64`.
fn command_rounds<L>(
    state: &mut Coordinator<L>,
    links: &mut impl CoordinatorLinks<L>,
    lookahead_ns: Option<u64>,
    run_end: u128,
) -> Result<(), ExecutionError> {
    while let Some((first_ns, horizon_ns)) = next_horizon(&state.least_ns, lookahead_ns, run_end) {
        command_round(state, links, first_ns, horizon_ns as u64)?;
    }
    Ok(())
}

/// Every round of the run, then the final reports.
fn coordinate<L>(
    state: &mut Coordinator<L>,
    links: &mut impl CoordinatorLinks<L>,
    lookahead_ns: Option<u64>,
    run_end: u128,
) -> Result<(), ExecutionError> {
    take_replies(state, links)?;
    command_rounds(state, links, lookahead_ns, run_end)?;
    command_all(state, links, None)?;
    take_replies(state, links)
}

fn add_report(totals: &mut CpuRunTotals, counters: &Counters) {
    totals.max_lp_events = totals.max_lp_events.max(counters.most_events);
    totals.remote_events += u128::from(counters.envelopes);
    totals.same_time_continuations += u128::from(counters.continuations);
    totals.physical_lp_probes += u128::from(counters.active);
    totals.owner_batch_messages += u128::from(counters.batches_sent);
    totals.owner_delivery_messages += u128::from(counters.batches_sent);
    totals.owner_batches_merged += u128::from(counters.batches_merged);
    totals.early_owner_batches_merged += u128::from(counters.early_batches);
    totals.owner_merge_ns += u128::from(counters.merge_ns);
    totals.early_owner_merge_ns += u128::from(counters.early_merge_ns);
    totals.worker_busy_ns += u128::from(counters.busy_ns) + u128::from(counters.merge_ns);
}

// ---------------------------------------------------------------------------------------------
// Outside the proof: channels, clock, threads, panics
// ---------------------------------------------------------------------------------------------

struct Clock(Option<Instant>);

impl Clock {
    #[inline(always)]
    fn now(&self) -> u64 {
        self.0.map_or(0, elapsed_ns)
    }
}

/// What a caller asked for beside the simulation. A run without it pays one test per round and
/// per process.
struct Watch {
    worker: usize,
    round: u64,
    fault: Option<CpuFaultInjection>,
    sent_bound: Option<usize>,
}

impl Watch {
    fn new(worker: usize, config: CpuConfig) -> Option<Box<Self>> {
        let fault = config
            .fault_injection
            .filter(|fault| fault.worker == worker);
        let sent_bound = config.max_outbox_events_per_lp;
        (fault.is_some() || sent_bound.is_some()).then(|| {
            Box::new(Self {
                worker,
                round: 0,
                fault,
                sent_bound,
            })
        })
    }

    #[cold]
    fn ran(&mut self, node: NodeId, events: u64, sent: u64) -> Result<(), ExecutionError> {
        let (worker, round) = (self.worker, self.round);
        if let Some(fault) = self.fault {
            if fault.round == round && events > fault.after_events {
                match fault.kind {
                    CpuFaultKind::Failure => {
                        return Err(ExecutionError::WorkerFailed { worker, round });
                    }
                    CpuFaultKind::Panic => panic!("injected CPU worker panic"),
                }
            }
        }
        match self.sent_bound {
            Some(capacity) if sent > capacity as u64 => {
                Err(ExecutionError::OutboxCapacityExceeded { node, capacity })
            }
            _ => Ok(()),
        }
    }
}

struct WorkerChannels<'run, 'image> {
    commands: Receiver<Command>,
    inbox: Receiver<Batch>,
    routes: &'run [Sender<Batch>],
    replies: &'run Sender<Reply<CpuLp<'image>>>,
    spin_before_park: u32,
    /// Polls left before this worker parks. Refilled once per round, as in the parent module.
    polls: u32,
    clock: Clock,
    watch: Option<Box<Watch>>,
}

impl WorkerLinks for WorkerChannels<'_, '_> {
    fn next(&mut self) -> Option<Inbound> {
        loop {
            // A closed inbox cannot happen while this worker holds a route to itself.
            if let Ok(batch) = self.inbox.try_recv() {
                return Some(Inbound::Batch(batch));
            }
            match self.commands.try_recv() {
                Ok(command) => return Some(Inbound::Command(command)),
                Err(TryRecvError::Empty) => {}
                Err(TryRecvError::Disconnected) => return None,
            }
            if self.polls == 0 {
                break;
            }
            self.polls -= 1;
            spin_loop();
        }
        let mut select = Select::new();
        let inbox = select.recv(&self.inbox);
        select.recv(&self.commands);
        let selected = select.select();
        if selected.index() == inbox {
            selected.recv(&self.inbox).ok().map(Inbound::Batch)
        } else {
            selected.recv(&self.commands).ok().map(Inbound::Command)
        }
    }

    #[inline(always)]
    fn send(&mut self, owner: usize, batch: Batch) -> bool {
        self.routes[owner].send(batch).is_ok()
    }

    #[inline(always)]
    fn reply(&mut self, reply: RoundReply) -> bool {
        self.polls = self.spin_before_park;
        if let Some(watch) = &mut self.watch {
            watch.round += 1;
        }
        self.replies.send(Reply::Round(reply)).is_ok()
    }

    /// A buffer far larger than its batch is cut, so a burst does not pin memory after it.
    fn emptied(&mut self, mut batch: Batch) -> Batch {
        let used = batch.envelopes.len().max(256);
        batch.envelopes.clear();
        if batch.envelopes.capacity() > 16 * used {
            batch.envelopes.shrink_to(8 * used);
        }
        batch
    }

    #[inline(always)]
    fn now(&mut self) -> u64 {
        self.clock.now()
    }

    #[inline(always)]
    fn open(&mut self, _first_ns: Option<u64>) {}

    #[inline(always)]
    fn ran(
        &mut self,
        node: NodeId,
        events: u64,
        _continuations: u64,
        sent: u64,
    ) -> Result<(), ExecutionError> {
        match &mut self.watch {
            Some(watch) => watch.ran(node, events, sent),
            None => Ok(()),
        }
    }
}

struct CoordinatorChannels<'run, 'image, 'sink> {
    commands: &'run [Sender<Command>],
    replies: &'run Receiver<Reply<CpuLp<'image>>>,
    spin_before_park: u32,
    clock: Clock,
    progress: Option<RoundProgress<'sink>>,
}

impl<'image> CoordinatorLinks<CpuLp<'image>> for CoordinatorChannels<'_, 'image, '_> {
    #[inline(always)]
    fn command(&mut self, worker: usize, command: Command) -> bool {
        self.commands[worker].send(command).is_ok()
    }

    #[inline(always)]
    fn next(&mut self) -> Option<Reply<CpuLp<'image>>> {
        receive_spin_then_park(self.replies, self.spin_before_park).ok()
    }

    fn completed(&mut self, horizon_ns: u64, events: u64) {
        if let Some(progress) = &mut self.progress {
            progress.completed(u128::from(horizon_ns), events);
        }
    }

    #[inline(always)]
    fn now(&mut self) -> u64 {
        self.clock.now()
    }
}

/// Whether a run can take this path.
pub(super) fn takes(config: CpuConfig, run_end: u128) -> bool {
    run_end <= u128::from(u64::MAX) && config.round_records == CpuRoundRecords::Totals
}

fn worker_thread<'image>(
    shard: WorkerShard<'image>,
    placement: &StaticPlacement,
    mut channels: WorkerChannels<'_, 'image>,
) {
    let worker = shard.worker;
    let (hpcc, spray) = (shard.hpcc_enabled, shard.has_spray);
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        let mut state = open_worker(worker, placement.workers, shard.into_lps()?)?;
        let least_ns = least_pending(&mut state);
        let _ = channels.replies.send(Reply::Ready { worker, least_ns });
        // The one choice between the workers of this run. Validation refuses HPCC with spraying.
        if hpcc {
            work::<true, false, _, _>(&mut state, placement, &mut channels)?;
        } else if spray {
            work::<false, true, _, _>(&mut state, placement, &mut channels)?;
        } else {
            work::<false, false, _, _>(&mut state, placement, &mut channels)?;
        }
        state.counters.envelopes = state.outgoing.envelopes;
        Ok(Report {
            worker,
            lps: state.lps,
            counters: state.counters,
        })
    }));
    let reply = match outcome {
        Ok(Ok(report)) => Reply::Finished(Box::new(report)),
        Ok(Err(error)) => Reply::Failed(Box::new(error)),
        Err(_) => {
            // An injected panic also tests that its own report wins over a disconnect.
            if channels.watch.is_some_and(|watch| watch.fault.is_some()) {
                let error = ExecutionError::WorkerChannelDisconnected;
                let _ = channels.replies.send(Reply::Failed(Box::new(error)));
            }
            Reply::Failed(Box::new(ExecutionError::WorkerPanicked { worker }))
        }
    };
    let _ = channels.replies.send(reply);
}

fn first_error(replies: &Receiver<Reply<CpuLp<'_>>>, initial: ExecutionError) -> ExecutionError {
    let mut selected = initial;
    while let Ok(reply) = replies.recv() {
        if let Reply::Failed(error) = reply {
            selected = prefer_worker_error(selected, *error);
        }
    }
    selected
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run<'image>(
    image: &'image SimulationImage,
    config: CpuConfig,
    run_end: u128,
    lookahead_ns: Option<u64>,
    shards: Vec<WorkerShard<'image>>,
    placement: &StaticPlacement,
    observation_mode: ObservationMode,
    progress: Option<RoundProgress<'_>>,
) -> Result<CollectedCpuRun, ExecutionError> {
    let workers = config.workers;
    let origin = config.timings.then(Instant::now);
    crossbeam::scope(|scope| {
        let (reply_tx, reply_rx) = bounded(workers.saturating_mul(2).max(1));
        let (routes, inboxes): (Vec<_>, Vec<_>) = (0..workers).map(|_| unbounded()).unzip();
        let mut commands = Vec::with_capacity(workers);
        for (shard, inbox) in shards.into_iter().zip(inboxes) {
            let (command_tx, command_rx) = bounded(1);
            commands.push(command_tx);
            let (routes, replies) = (routes.clone(), reply_tx.clone());
            scope.spawn(move |_| {
                let channels = WorkerChannels {
                    commands: command_rx,
                    inbox,
                    routes: &routes,
                    replies: &replies,
                    spin_before_park: config.spin_before_park,
                    polls: config.spin_before_park,
                    clock: Clock(origin),
                    watch: Watch::new(shard.worker, config),
                };
                worker_thread(shard, placement, channels);
            });
        }
        drop(reply_tx);
        drop(routes);
        let mut state = Coordinator {
            least_ns: vec![None; workers],
            batches: vec![0; workers],
            replied: vec![false; workers],
            round: 0,
            before_ns: None,
            events: 0,
            active: 0,
            lps: Vec::with_capacity(image.nodes.len()),
            totals: CpuRunTotals::default(),
        };
        let result = coordinate(
            &mut state,
            &mut CoordinatorChannels {
                commands: &commands,
                replies: &reply_rx,
                spin_before_park: config.spin_before_park,
                clock: Clock(origin),
                progress,
            },
            lookahead_ns,
            run_end,
        );
        drop(commands);
        if let Err(error) = result {
            return Err(first_error(&reply_rx, error));
        }
        let mut totals = state.totals;
        let crossings = u128::from(totals.rounds) * workers as u128;
        totals.worker_wake_messages = crossings;
        totals.worker_completion_messages = crossings;
        totals.pool_messages = 2 * crossings + totals.owner_delivery_messages;
        totals.worker_idle_ns =
            (totals.round_wall_time_ns * workers as u128).saturating_sub(totals.worker_busy_ns);
        let mut metrics = CpuMetricsCollector::new(config.round_records);
        metrics.totals = totals;
        Ok(CollectedCpuRun {
            result: assemble_result(image, state.lps, observation_mode)?,
            metrics,
        })
    })
    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?
}

#[cfg(test)]
#[test]
fn messages_keep_their_size() {
    assert!(std::mem::size_of::<Batch>() <= 40);
    assert!(
        std::mem::size_of::<Reply<CpuLp<'static>>>() <= 56,
        "{}",
        std::mem::size_of::<Reply<CpuLp<'static>>>()
    );
}
