//! Egress storage and effects of a PFC control arrival.

use super::*;
use crate::{FlowDescriptor, MechanismTransitionRecord};

#[cfg(test)]
mod tests;

/// Ordered set operations shared by egress service and control reception.
pub(in crate::scalar) trait Controllers {
    fn len(&self) -> usize;
    fn members(&self) -> Vec<NodeId>;
    fn matches(&self, row: &[NodeId]) -> bool;
    fn insert(&mut self, id: NodeId);
    fn remove(&mut self, id: NodeId);
}

impl Controllers for BTreeSet<NodeId> {
    #[inline]
    fn len(&self) -> usize {
        self.len()
    }

    fn members(&self) -> Vec<NodeId> {
        let mut row = Vec::with_capacity(self.len());
        for id in self.iter() {
            row.push(*id);
        }
        row
    }

    fn matches(&self, row: &[NodeId]) -> bool {
        let mut i = 0;
        let mut same = true;
        for id in self.iter() {
            same = same && i < row.len() && row[i] == *id;
            i += 1;
        }
        same && i == row.len()
    }

    fn insert(&mut self, id: NodeId) {
        self.insert(id);
    }

    fn remove(&mut self, id: NodeId) {
        self.remove(&id);
    }
}

/// Generator positions parked at one host, ordered by flow.
pub(in crate::scalar) trait Parked {
    fn insert(&mut self, i: usize);
    fn remove(&mut self, i: usize);
    fn clear(&mut self);
}

impl Parked for BTreeSet<usize> {
    fn insert(&mut self, i: usize) {
        self.insert(i);
    }

    fn remove(&mut self, i: usize) {
        self.remove(&i);
    }

    fn clear(&mut self) {
        *self = BTreeSet::new();
    }
}

#[inline]
pub(in crate::scalar) fn mask(sets: &[impl Controllers; 8]) -> [bool; 8] {
    let mut paused = [false; 8];
    let mut p = 0;
    while p < 8 {
        paused[p] = sets[p].len() != 0;
        p += 1;
    }
    paused
}

#[inline(always)]
pub(in crate::scalar) fn class<'a>(
    payload: PayloadId,
    packet: &impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: &impl Fn(FlowId) -> Result<&'a crate::FlowDescriptor, ExecutionError>,
) -> Result<usize, ExecutionError> {
    let d = packet(payload)?;
    Ok(usize::from(flow(d.flow)?.packet_priority(d.kind)))
}

pub(in crate::scalar) fn controlled<T>(
    node: NodeId,
    state: Option<T>,
) -> Result<T, ExecutionError> {
    state.ok_or(ExecutionError::InvalidSchedulerState(node))
}

fn snapshot(
    queue_id: u64,
    sets: &[impl Controllers; 8],
    priority: usize,
    in_service: Option<PayloadId>,
    ready: bool,
    cursor: u64,
) -> Port {
    Port {
        queue_id,
        controllers: sets[priority].members(),
        paused: mask(sets),
        in_service,
        ready,
        cursor,
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::scalar) fn host<'a, 'b, C: Controllers, P: 'b, It: FnMut() -> Option<usize>>(
    parent: Event,
    header: PfcHeader,
    stop: u64,
    sets: &[C; 8],
    parked: &'b [P; 8],
    positions: impl FnOnce(&'b P) -> It,
    in_service: Option<PayloadId>,
    pending: bool,
    cursor: u64,
    queue: (&[PayloadId], &[PayloadId]),
    generators: ProbedTable<'_, crate::FlowGeneratorState>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a crate::FlowDescriptor, ExecutionError>,
    children: &mut Vec<Event>,
) -> resume::HostStep {
    let p = usize::from(header.priority);
    let port = snapshot(0, sets, p, in_service, pending, cursor);
    let next = positions(&parked[p]);
    port.receive_host(
        parent,
        header,
        stop,
        queue,
        |id| class(id, &packet, &flow),
        generators,
        next,
        |id| Ok(flow(id)?.priority),
        children,
    )
}

/// The control and optional sender rows precede descriptor consumption.
/// A failed child allocation is reported only after these writes.
pub(in crate::scalar) struct Receipt {
    record: PfcControlTransitionRecord,
    restarts: Vec<MechanismTransitionRecord>,
    terminal: PayloadId,
    result: Result<(), ExecutionError>,
}

impl resume::HostStep {
    /// Closing the ordered iterator makes the parked set writable again.
    pub(in crate::scalar) fn store(
        self,
        sets: &mut [impl Controllers; 8],
        parked: &mut [impl Parked; 8],
        pending: &mut bool,
        cursor: &mut u64,
    ) -> Receipt {
        let p = usize::from(self.record.priority);
        commit(&mut sets[p], &self.record);
        if self.drained {
            parked[p].clear();
        }
        *pending = self.ready;
        *cursor = self.cursor;
        Receipt {
            record: self.record,
            restarts: self.records,
            terminal: self.terminal,
            result: self.result,
        }
    }
}

pub(in crate::scalar) trait Sink {
    fn mode(&self) -> ObservationMode;
    fn push(&mut self, row: MechanismTransitionRecord);
    fn extend(&mut self, rows: Vec<MechanismTransitionRecord>);
    fn terminal(&mut self, payload: PayloadId) -> Result<(), ExecutionError>;
}

impl Sink for TransitionState<'_> {
    fn mode(&self) -> ObservationMode {
        self.observation_mode
    }

    fn push(&mut self, row: MechanismTransitionRecord) {
        self.mechanism_transitions.push(row);
    }

    fn extend(&mut self, mut rows: Vec<MechanismTransitionRecord>) {
        self.mechanism_transitions.append(&mut rows);
    }

    fn terminal(&mut self, payload: PayloadId) -> Result<(), ExecutionError> {
        self.mark_terminal(payload)
    }
}

impl Receipt {
    pub(in crate::scalar) fn finish(self, sink: &mut impl Sink) -> Result<(), ExecutionError> {
        if let ObservationMode::Full = sink.mode() {
            sink.push(MechanismTransitionRecord::PfcControl(self.record));
            sink.extend(self.restarts);
        }
        sink.terminal(self.terminal)?;
        self.result
    }
}

pub(in crate::scalar) struct PortRead<'a, C> {
    sets: Option<&'a [C; 8]>,
    in_service: Option<PayloadId>,
    ready: bool,
    cursor: u64,
    fifo: bool,
    payloads: (&'a [PayloadId], &'a [PayloadId]),
}

pub(in crate::scalar) struct PortWrite<'a, C> {
    sets: Option<&'a mut [C; 8]>,
    ready: &'a mut bool,
    cursor: &'a mut u64,
}

/// All queue operations address the same validated local switch slot.
pub(in crate::scalar) trait SwitchStore: Sink {
    type Set: Controllers;
    type Keys: order::Lane;
    fn count(&self, slot: usize) -> usize;
    fn link(&self, slot: usize, queue: usize) -> Option<LinkId>;
    fn read(&self, slot: usize, queue: usize) -> PortRead<'_, Self::Set>;
    fn write(&mut self, slot: usize, queue: usize) -> PortWrite<'_, Self::Set>;
    fn packet(&self, id: PayloadId) -> Result<PacketDescriptor, ExecutionError>;
    fn flow(&self, id: FlowId) -> Result<&FlowDescriptor, ExecutionError>;
    fn order(&self, slot: usize, queue: usize) -> Option<&PfcClassOrder<Self::Keys>>;
    fn empty_keys(&self) -> [Self::Keys; 8];
    fn install(&mut self, slot: usize, queue: usize, order: PfcClassOrder<Self::Keys>);
    fn note(&mut self, node: NodeDescriptor, slot: usize, queue: usize, reads: usize);
}

impl SwitchStore for TransitionState<'_> {
    type Set = BTreeSet<NodeId>;
    type Keys = std::collections::VecDeque<u64>;

    fn count(&self, slot: usize) -> usize {
        self.switch_states[slot].queues.len()
    }

    fn link(&self, slot: usize, queue: usize) -> Option<LinkId> {
        self.switch_states[slot].queues[queue].egress_link
    }

    fn read(&self, slot: usize, queue: usize) -> PortRead<'_, Self::Set> {
        let state = &self.switch_states[slot];
        let egress = &state.queues[queue];
        PortRead {
            sets: match egress.pfc_state() {
                Some(pfc) => Some(&pfc.paused_by_controller),
                None => None,
            },
            in_service: egress.in_service,
            ready: egress.tx_ready_pending,
            cursor: state.next_origin_seq,
            fifo: matches!(egress.scheduler, SchedulerKind::Fifo),
            payloads: egress.queue.as_slices(),
        }
    }

    fn write(&mut self, slot: usize, queue: usize) -> PortWrite<'_, Self::Set> {
        let state = &mut self.switch_states[slot];
        let egress = &mut state.queues[queue];
        let ready = &mut egress.tx_ready_pending;
        let sets = match crate::SwitchLinkControl::pfc_in_mut::<true>(&mut egress.pfc) {
            Some(pfc) => Some(&mut pfc.paused_by_controller),
            None => None,
        };
        PortWrite {
            sets,
            ready,
            cursor: &mut state.next_origin_seq,
        }
    }

    fn packet(&self, id: PayloadId) -> Result<PacketDescriptor, ExecutionError> {
        self.packet(id)
    }

    fn flow(&self, id: FlowId) -> Result<&FlowDescriptor, ExecutionError> {
        self.flow(id)
    }

    fn order(&self, slot: usize, queue: usize) -> Option<&PfcClassOrder<Self::Keys>> {
        self.pfc_order(slot, queue)
    }

    fn empty_keys(&self) -> [Self::Keys; 8] {
        Default::default()
    }

    fn install(&mut self, slot: usize, queue: usize, order: PfcClassOrder<Self::Keys>) {
        if self.switch_pfc_orders.is_none() {
            self.switch_pfc_orders = Some(Box::new(PfcClassOrders(BTreeMap::new())));
        }
        if let Some(orders) = &mut self.switch_pfc_orders {
            orders.0.insert((slot, queue), order);
        }
    }

    fn note(&mut self, node: NodeDescriptor, slot: usize, queue: usize, reads: usize) {
        self.pfc_service_probe.note_reads(reads);
        self.debug_assert_switch_queue_aux(node, slot, queue);
    }
}

fn locate(
    store: &impl SwitchStore,
    slot: usize,
    node: NodeId,
    link: LinkId,
) -> Result<usize, ExecutionError> {
    let mut q = 0;
    while q < store.count(slot) {
        if let Some(id) = store.link(slot, q) {
            if id.0 == link.0 {
                return Ok(q);
            }
        }
        q += 1;
    }
    Err(ExecutionError::MissingSwitchQueue {
        node,
        egress_link: Some(link),
    })
}

fn packet_class(store: &impl SwitchStore, id: PayloadId) -> Result<usize, ExecutionError> {
    let packet = store.packet(id)?;
    let flow = store.flow(packet.flow)?;
    Ok(usize::from(flow.packet_priority(packet.kind)))
}

/// Build the order only once, either at restore or at the first PAUSE.
pub(in crate::scalar) fn ensure(
    store: &mut impl SwitchStore,
    slot: usize,
    queue: usize,
) -> Result<usize, ExecutionError> {
    let port = store.read(slot, queue);
    if !order::needed(
        port.sets.is_some(),
        port.fifo,
        store.order(slot, queue).is_some(),
    ) {
        return Ok(0);
    }
    let (left, right) = port.payloads;
    let order = PfcClassOrder::build(store.empty_keys(), left, right, |id| {
        packet_class(store, id)
    })?;
    let reads = left.len() + right.len();
    store.install(slot, queue, order);
    Ok(reads)
}

/// PAUSE cannot release a class. Only a RESUME can need the key rings.
fn wake_order<S: SwitchStore>(
    store: &S,
    slot: usize,
    queue: usize,
    pause: bool,
) -> Option<&PfcClassOrder<S::Keys>> {
    if pause {
        return None;
    }
    store.order(slot, queue)
}

fn prepare(
    store: &impl SwitchStore,
    slot: usize,
    node: NodeDescriptor,
    parent: Event,
    header: PfcHeader,
    children: &mut Vec<Event>,
) -> Result<(usize, Step), ExecutionError> {
    let q = locate(store, slot, node.id, header.controlled_link)?;
    let port = store.read(slot, q);
    let priority = usize::from(header.priority);
    let before = snapshot(
        q as u64,
        controlled(node.id, port.sets)?,
        priority,
        port.in_service,
        port.ready,
        port.cursor,
    );
    let order = wake_order(store, slot, q, header.pause);
    let step = before.receive(
        parent,
        header,
        Waiting::from_slices(port.payloads, order),
        |id| packet_class(store, id),
        children,
    )?;
    Ok((q, step))
}

pub(in crate::scalar) fn switch(
    store: &mut impl SwitchStore,
    slot: usize,
    node: NodeDescriptor,
    parent: Event,
    header: PfcHeader,
    children: &mut Vec<Event>,
) -> Result<(), ExecutionError> {
    let (q, step) = prepare(store, slot, node, parent, header, children)?;
    let priority = usize::from(step.record.priority);
    let out = store.write(slot, q);
    *out.cursor = step.cursor;
    *out.ready = step.ready;
    let Some(sets) = out.sets else {
        return Err(ExecutionError::InvalidSchedulerState(node.id));
    };
    let pause = commit(&mut sets[priority], &step.record);
    let reads = if pause {
        ensure(store, slot, q)?
    } else {
        step.reads
    };
    store.note(node, slot, q, reads);
    Receipt {
        record: step.record,
        restarts: Vec::new(),
        terminal: step.terminal,
        result: step.emission,
    }
    .finish(store)
}
