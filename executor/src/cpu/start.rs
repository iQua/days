//! The processes of the multicore engine before its first round.
//!
//! Aeneas translates this file to Lean, so each function has at most one loop. The image is called
//! `input` and an event `pending`, because `image` and `event` would hide the Lean modules of these
//! names.

use super::*;
use crate::EventKind;
use crate::fel::{PendingHeap, TimerMap};
use crate::packet_store::{PacketStore, Resident};

/// Where the list of the image has a packet.
#[derive(Clone, Copy)]
struct Entry {
    id: PayloadId,
    index: usize,
}

impl Resident for Entry {
    fn payload(&self) -> PayloadId {
        self.id
    }
}

/// What the events and ports of the image say about a packet.
#[derive(Clone, Copy)]
struct Found {
    /// The lowest slot of a process that holds it.
    holder: Option<usize>,
    /// A queue holds it, or a pending arrival or pacing timer names it.
    waits: bool,
    in_service: bool,
    /// A pending end of a transmission names it.
    completes: bool,
}

/// The packets of the image. `found` has their order; `entries` finds those that events and ports
/// name.
struct Listed {
    entries: PacketStore<Entry>,
    found: Vec<Found>,
}

/// How an event or a port of the image uses a packet.
#[derive(Clone, Copy)]
enum Use {
    Waits,
    InService,
    Completes,
    Other,
}

/// What one process starts with.
#[derive(Default)]
pub(super) struct Share<H = BinaryHeap<Pending>, M = BTreeMap<EventKey, Event>> {
    futures: FutureEvents<H, M>,
    packets: BTreeMap<PayloadId, PacketDescriptor>,
    pinned: BTreeSet<PayloadId>,
    /// The segments that the flows of its host have sent.
    tcp_segments: Vec<PacketDescriptor>,
}

/// Opens the processes on the worker that runs them.
pub(super) fn build_owned_lps<'image, H: PendingHeap, M: TimerMap>(
    input: &'image SimulationImage,
    observation_mode: ObservationMode,
    shares: Vec<(usize, Share<H, M>)>,
) -> Result<Vec<CpuLp<'image, H, M>>, ExecutionError> {
    let mut opened = Opened {
        input,
        observation_mode,
        lps: Vec::with_capacity(shares.len()),
    };
    open_owned(&mut opened, shares)?;
    Ok(opened.lps)
}

/// The shares of all processes, and the number of events in those that `owned` accepts.
pub(super) fn share_all<H: PendingHeap, M: TimerMap>(
    input: &SimulationImage,
    owned: &impl Fn(usize) -> bool,
) -> Result<(Vec<Share<H, M>>, u64), ExecutionError> {
    let mut listed = list_packets(&input.initial_packets)?;
    let mut shares = empty_shares(input.nodes.len());
    let events = share_events(input, owned, &mut listed, &mut shares)?;
    share_ports(input, &mut listed, &mut shares)?;
    share_packets(input, &listed.found, &mut shares)?;
    Ok((shares, events))
}

fn list_packets(packets: &[PacketDescriptor]) -> Result<Listed, ExecutionError> {
    let mut entries = PacketStore::new();
    let mut found = Vec::with_capacity(packets.len());
    let mut index = 0;
    while index < packets.len() {
        let id = packets[index].id;
        if entries.insert(Entry { id, index }).is_some() {
            return Err(ExecutionError::DuplicatePayload(id));
        }
        found.push(Found {
            holder: None,
            waits: false,
            in_service: false,
            completes: false,
        });
        index += 1;
    }
    Ok(Listed { entries, found })
}

fn empty_share<H: PendingHeap, M: TimerMap>() -> Share<H, M> {
    Share {
        futures: FutureEvents::with_capacity(0),
        packets: BTreeMap::new(),
        pinned: BTreeSet::new(),
        tcp_segments: Vec::new(),
    }
}

fn empty_shares<H: PendingHeap, M: TimerMap>(count: usize) -> Vec<Share<H, M>> {
    let mut shares = Vec::with_capacity(count);
    while shares.len() < count {
        shares.push(empty_share());
    }
    shares
}

/// Gives every pending event to its process, and the packet it names too.
fn share_events<H: PendingHeap, M: TimerMap>(
    input: &SimulationImage,
    owned: &impl Fn(usize) -> bool,
    listed: &mut Listed,
    shares: &mut [Share<H, M>],
) -> Result<u64, ExecutionError> {
    let packets = &input.initial_packets;
    let mut keys = BTreeSet::new();
    let mut events = 0;
    let mut i = 0;
    while i < input.initial_events.len() {
        let pending = input.initial_events[i];
        if !keys.insert(pending.key) {
            return Err(ExecutionError::DuplicateEventKey(pending.key));
        }
        let slot = slot_of(input, pending.target)?;
        if owned(slot) {
            shares[slot].futures.insert(pending)?;
            events += 1;
        }
        // A retransmission timeout names no packet.
        if pending.kind != EventKind::RetransmissionTimeout {
            let used = match pending.kind {
                EventKind::PacketArrival | EventKind::RemoteArrival | EventKind::PacingTimer => {
                    Use::Waits
                }
                EventKind::TxComplete => Use::Completes,
                _ => Use::Other,
            };
            hold(
                packets,
                listed,
                &mut shares[slot],
                slot,
                pending.payload,
                used,
            )?;
        }
        i += 1;
    }
    Ok(events)
}

/// Gives a packet to the process `slot`, whose share is `share`.
fn hold<H, M>(
    packets: &[PacketDescriptor],
    listed: &mut Listed,
    share: &mut Share<H, M>,
    slot: usize,
    payload: PayloadId,
    used: Use,
) -> Result<(), ExecutionError> {
    let Some(entry) = listed.entries.get(&payload) else {
        return Err(ExecutionError::UnknownPacket(payload));
    };
    let index = entry.index;
    let found = &mut listed.found[index];
    found.holder = match found.holder {
        Some(first) if first < slot => Some(first),
        _ => Some(slot),
    };
    match used {
        Use::Waits => found.waits = true,
        Use::InService => found.in_service = true,
        Use::Completes => found.completes = true,
        Use::Other => {}
    }
    share.packets.insert(payload, packets[index]);
    Ok(())
}

/// Gives the packets in the queues and transmitters of every node to its process.
fn share_ports<H, M>(
    input: &SimulationImage,
    listed: &mut Listed,
    shares: &mut [Share<H, M>],
) -> Result<(), ExecutionError> {
    let packets = &input.initial_packets;
    let mut slot = 0;
    while slot < input.nodes.len() {
        let node = input.nodes[slot];
        let state = node.state_slot as usize;
        let states = match node.kind {
            NodeKind::Host => input.host_states.len(),
            NodeKind::Switch => input.switch_states.len(),
        };
        if state >= states {
            return Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            });
        }
        let share = &mut shares[slot];
        match node.kind {
            NodeKind::Host => {
                let host = &input.host_states[state];
                hold_port(
                    packets,
                    listed,
                    share,
                    slot,
                    host.queue.as_slices(),
                    host.in_service,
                )?;
            }
            NodeKind::Switch => {
                hold_ports(
                    packets,
                    listed,
                    share,
                    slot,
                    &input.switch_states[state].queues,
                )?;
            }
        }
        slot += 1;
    }
    Ok(())
}

fn hold_ports<H, M>(
    packets: &[PacketDescriptor],
    listed: &mut Listed,
    share: &mut Share<H, M>,
    slot: usize,
    ports: &[crate::SwitchQueueState],
) -> Result<(), ExecutionError> {
    let mut port = 0;
    while port < ports.len() {
        let (waiting, in_service) = (ports[port].queue.as_slices(), ports[port].in_service);
        hold_port(packets, listed, share, slot, waiting, in_service)?;
        if let Some(trim) = ports[port].trim_state() {
            hold_port(packets, listed, share, slot, trim.high.as_slices(), None)?;
        }
        port += 1;
    }
    Ok(())
}

fn hold_port<H, M>(
    packets: &[PacketDescriptor],
    listed: &mut Listed,
    share: &mut Share<H, M>,
    slot: usize,
    waiting: (&[PayloadId], &[PayloadId]),
    in_service: Option<PayloadId>,
) -> Result<(), ExecutionError> {
    hold_all(packets, listed, share, slot, waiting.0)?;
    hold_all(packets, listed, share, slot, waiting.1)?;
    if let Some(payload) = in_service {
        hold(packets, listed, share, slot, payload, Use::InService)?;
    }
    Ok(())
}

fn hold_all<H, M>(
    packets: &[PacketDescriptor],
    listed: &mut Listed,
    share: &mut Share<H, M>,
    slot: usize,
    waiting: &[PayloadId],
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < waiting.len() {
        hold(packets, listed, share, slot, waiting[i], Use::Waits)?;
        i += 1;
    }
    Ok(())
}

/// Gives a process to every packet that no event and no port uses.
fn share_packets<H, M>(
    input: &SimulationImage,
    found: &[Found],
    shares: &mut [Share<H, M>],
) -> Result<(), ExecutionError> {
    let tokens = queue_pair_tokens(input);
    let mut i = 0;
    while i < input.initial_packets.len() {
        share_packet(input, found[i], &tokens, shares, input.initial_packets[i])?;
        i += 1;
    }
    Ok(())
}

fn share_packet<H, M>(
    input: &SimulationImage,
    found: Found,
    tokens: &BTreeMap<PayloadId, usize>,
    shares: &mut [Share<H, M>],
    packet: PacketDescriptor,
) -> Result<(), ExecutionError> {
    // A parked RoCE pacer can restart on a later NACK. As in Scalar, both timer tokens stay at the
    // source of the queue pair even when no pending event names them.
    if packet.kind.is_timer_token() {
        if let Some(slot) = tokens.get(&packet.id) {
            keep(&mut shares[*slot], packet);
            return Ok(());
        }
    }
    if let crate::PacketKind::TcpData(_) = packet.kind {
        if input.sack_sender(packet.flow).is_none() {
            let source = source_slot(input, packet.flow)?;
            shares[source].tcp_segments.push(packet);
        }
        if !found.waits && !found.in_service {
            return Ok(());
        }
    }
    if found.waits || (found.in_service && !found.completes) {
        return Ok(());
    }
    let slot = match found.holder {
        Some(slot) => slot,
        None => source_slot(input, packet.flow)?,
    };
    keep(&mut shares[slot], packet);
    Ok(())
}

/// Gives a packet to a process for the whole run.
fn keep<H, M>(share: &mut Share<H, M>, packet: PacketDescriptor) {
    share.packets.insert(packet.id, packet);
    share.pinned.insert(packet.id);
}

/// Every RoCE/Swift/Falcon queue pair's pacing token and the token of a BBR sender (on its source
/// LP), and the drain token of Swift and the ACK token of Falcon (on its target LP).
fn queue_pair_tokens(input: &SimulationImage) -> BTreeMap<PayloadId, usize> {
    let mut tokens = BTreeMap::new();
    let mut slot = 0;
    while slot < input.nodes.len() {
        let state = input.nodes[slot].state_slot as usize;
        if input.nodes[slot].kind == NodeKind::Host && state < input.host_states.len() {
            let host = &input.host_states[state];
            pacing_tokens(&host.generators, slot, &mut tokens);
            if let Some(swift) = &host.swift_receivers {
                drain_tokens(&swift.receivers, slot, &mut tokens);
            }
        }
        slot += 1;
    }
    if input.has_falcon() {
        ack_tokens(input, &mut tokens);
    }
    if input.has_bbr() {
        departure_tokens(input, &mut tokens);
    }
    tokens
}

fn ack_tokens(input: &SimulationImage, tokens: &mut BTreeMap<PayloadId, usize>) {
    let mut i = 0;
    while i < input.flows.len() {
        let slot = input.flows[i].target.0 as usize;
        if let Some(token) = ack_token(input, slot, input.flows[i].id) {
            tokens.insert(token, slot);
        }
        i += 1;
    }
}

#[allow(clippy::manual_map)]
fn ack_token(input: &SimulationImage, slot: usize, flow: crate::FlowId) -> Option<PayloadId> {
    if slot >= input.nodes.len() || input.nodes[slot].kind != NodeKind::Host {
        return None;
    }
    let state = input.nodes[slot].state_slot as usize;
    if state >= input.host_states.len() {
        return None;
    }
    match input.host_states[state].falcon() {
        Some(ends) => match ends.receivers.get(&flow) {
            Some(receiver) => Some(receiver.ack_timer_payload),
            None => None,
        },
        None => None,
    }
}

fn departure_tokens(input: &SimulationImage, tokens: &mut BTreeMap<PayloadId, usize>) {
    let mut i = 0;
    while i < input.flows.len() {
        let slot = input.flows[i].source.0 as usize;
        if let Some(token) = departure_token(input, input.flows[i].id) {
            tokens.insert(token, slot);
        }
        i += 1;
    }
}

#[allow(clippy::manual_map)]
fn departure_token(input: &SimulationImage, flow: crate::FlowId) -> Option<PayloadId> {
    match input.bbr_sender(flow) {
        Some(sender) => Some(sender.token),
        None => None,
    }
}

fn pacing_tokens(
    generators: &[crate::FlowGeneratorState],
    slot: usize,
    tokens: &mut BTreeMap<PayloadId, usize>,
) {
    let mut i = 0;
    while i < generators.len() {
        let token = match &generators[i].kind {
            FlowGeneratorKind::Roce(roce) => Some(roce.pacing_timer_payload),
            FlowGeneratorKind::Hpcc(hpcc) => Some(hpcc.pacing_timer_payload),
            FlowGeneratorKind::Swift(swift) => Some(swift.pacing_timer_payload),
            FlowGeneratorKind::Falcon(falcon) => Some(falcon.pacing_timer_payload),
            _ => None,
        };
        if let Some(token) = token {
            tokens.insert(token, slot);
        }
        i += 1;
    }
}

fn drain_tokens(
    receivers: &[crate::SwiftReceiverState],
    slot: usize,
    tokens: &mut BTreeMap<PayloadId, usize>,
) {
    let mut i = 0;
    while i < receivers.len() {
        tokens.insert(receivers[i].drain_timer_payload, slot);
        i += 1;
    }
}

fn slot_of(input: &SimulationImage, node: NodeId) -> Result<usize, ExecutionError> {
    match node_slot(input, node) {
        Some(slot) => Ok(slot),
        None => Err(ExecutionError::UnknownNode(node)),
    }
}

/// The process of the host where `flow` starts.
fn source_slot(input: &SimulationImage, flow: crate::FlowId) -> Result<usize, ExecutionError> {
    let index = flow.0 as usize;
    if index < input.flows.len() && input.flows[index].id == flow {
        return slot_of(input, input.flows[index].source);
    }
    Err(ExecutionError::UnknownFlow(flow))
}

/// Builds the process of a slot from its share. A trait, because Aeneas takes no loop that passes on
/// values with a borrow of the image.
trait Open<H, M> {
    fn open(&mut self, slot: usize, share: Share<H, M>) -> Result<(), ExecutionError>;
}

/// The processes built so far.
struct Opened<'image, H, M> {
    input: &'image SimulationImage,
    observation_mode: ObservationMode,
    lps: Vec<CpuLp<'image, H, M>>,
}

impl<H, M> Open<H, M> for Opened<'_, H, M> {
    fn open(&mut self, slot: usize, share: Share<H, M>) -> Result<(), ExecutionError> {
        let (input, node) = (self.input, self.input.nodes[slot]);
        let mut packets = share.packets.into_values();
        let next = move || packets.next();
        let segments = &share.tcp_segments;
        let transitions =
            TransitionState::new_local(input, node, next, segments, self.observation_mode)?;
        self.lps.push(CpuLp {
            lp_slot: slot,
            node,
            transitions,
            futures: share.futures,
            pinned_packets: share.pinned,
        });
        Ok(())
    }
}

fn open_owned<H, M>(
    opened: &mut impl Open<H, M>,
    shares: Vec<(usize, Share<H, M>)>,
) -> Result<(), ExecutionError> {
    for (slot, share) in shares {
        opened.open(slot, share)?;
    }
    Ok(())
}

/// A process, as far as its placement needs it.
pub(super) trait Placed {
    /// The slot and the identity of its node.
    fn node(&self) -> (usize, NodeId);
}

impl Placed for (usize, NodeId) {
    fn node(&self) -> (usize, NodeId) {
        *self
    }
}

/// Gives each worker its processes. Without `loads` the slot of a process names its worker. With
/// them the heaviest process comes first, and each goes to the worker with the least load.
pub(super) fn deal<P: Placed>(
    mut lps: Vec<P>,
    loads: Option<&[u128]>,
    workers: usize,
) -> Vec<Vec<P>> {
    if let Some(loads) = loads {
        lps.sort_unstable_by_key(|lp| {
            let (slot, id) = lp.node();
            (u128::MAX - load_of(loads, slot), id)
        });
    }
    let mut owned = nothing_owned(workers);
    if workers == 1 {
        // One worker takes the list itself. A copy would raise the peak memory.
        owned[0] = lps;
    } else {
        deal_all(lps, loads, &mut owned);
    }
    owned
}

fn nothing_owned<P>(workers: usize) -> Vec<Vec<P>> {
    let mut owned = Vec::with_capacity(workers);
    while owned.len() < workers {
        owned.push(Vec::new());
    }
    owned
}

fn load_of(loads: &[u128], slot: usize) -> u128 {
    match loads.get(slot) {
        Some(load) => *load,
        None => 0,
    }
}

fn deal_all<P: Placed>(lps: Vec<P>, loads: Option<&[u128]>, owned: &mut [Vec<P>]) {
    let mut busy = vec![0; owned.len()];
    for lp in lps {
        let slot = lp.node().0;
        let worker = match loads {
            Some(loads) => {
                let worker = least_busy(&busy, owned);
                busy[worker] = u128::saturating_add(busy[worker], load_of(loads, slot));
                worker
            }
            None => slot % owned.len(),
        };
        owned[worker].push(lp);
    }
}

/// The worker with the least load, then the fewest processes, then the least number.
fn least_busy<P>(busy: &[u128], owned: &[Vec<P>]) -> usize {
    let mut least = 0;
    let mut worker = 1;
    while worker < busy.len() {
        if (busy[worker], owned[worker].len()) < (busy[least], owned[least].len()) {
            least = worker;
        }
        worker += 1;
    }
    least
}

/// The table with worker and slot of each process. With `foreign_owner`, a process that no worker
/// has belongs to the runner, which counts as one more worker.
pub(super) fn locate<P: Placed>(
    owned: &[Vec<P>],
    lp_count: usize,
    foreign_owner: bool,
) -> Result<StaticPlacement, ExecutionError> {
    let (no_worker, no_slot) = if foreign_owner {
        (owned.len(), 0)
    } else {
        (usize::MAX, usize::MAX)
    };
    let mut table = StaticPlacement {
        owner_workers: vec![no_worker; lp_count],
        owner_slots: vec![no_slot; lp_count],
    };
    let mut worker = 0;
    while worker < owned.len() {
        locate_worker(worker, &owned[worker], &mut table)?;
        worker += 1;
    }
    if table.owner_workers.contains(&usize::MAX) {
        return Err(ExecutionError::UnknownNode(NodeId(0)));
    }
    Ok(table)
}

fn locate_worker<P: Placed>(
    worker: usize,
    lps: &[P],
    table: &mut StaticPlacement,
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < lps.len() {
        let (slot, id) = lps[i].node();
        if slot >= table.owner_workers.len() {
            return Err(ExecutionError::UnknownNode(id));
        }
        table.owner_workers[slot] = worker;
        table.owner_slots[slot] = i;
        i += 1;
    }
    Ok(())
}
