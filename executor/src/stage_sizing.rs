//! Stage-aware and window-aware arena sizing, shared by the host projection and both device
//! planners (P16 G2; design note `evidence/P16/colldev-design.md` §4.2, rulings G7 and G8).
//!
//! # Stages (ruling G7)
//!
//! The planners size the remote-staging, legacy event-heap and host-queue arenas by summing a
//! per-flow bound over every flow. A host that sources `k` stages of one collective is then charged
//! as if all `k` ran at once, although a stage is released only once its local predecessors (stages
//! on the same host) are complete. G7 bounded a host's active stages by the leaves of its stage
//! forest; a join (the stage after an all-to-all or a multi-channel ring, P16 H1) makes the graph a
//! DAG whose one leaf hides the many stages before it, so the bound is now the host's *width*
//! (ruling R11 (a), [`WidthScratch::width`]): the stages of one operation (a collective, or a
//! compute group) at the host form chains below its roots, an operation that follows another
//! there starts only once that one completed, so a greedy chain cover of the operations sums each
//! chain's widest operation. An image without a join is a forest (every P14 and P15 image) and
//! keeps G7's leaf count, computed as G2 did, so its plan and its planning cost are unchanged; on
//! a forest of single-root operations the two counts agree. Finished and stopped stages send nothing
//! more and are left out. Each active stage can leave at most one completed generation of stale
//! resends behind it (the next stage's completion needs its own last packet acknowledged, and that
//! packet left the same FIFO class queue after the stale ones). So the stages of one host occupy
//! an arena slot for at most `2 × width` stages at once, each within its own per-flow bound:
//!
//! ```text
//! charge(host, slot, class) = min(sum of the bounds, 2 × width × max of the bounds)
//! ```
//!
//! The `min` keeps every charge at or below today's sum. Non-stage flows are charged as before, and
//! an image without stages builds nothing here, so its plan is unchanged byte for byte.
//!
//! A compute stage's timer is one fallback-heap event at its source while the stage runs; at most
//! `min(width, unfinished compute stages)` of a host's timers are pending at once.
//!
//! The host queue is the exception (fix rounds 1 to 3, review F1, R1-F1 and R2-F1). The per-flow
//! host-queue bound of a windowless queue pair or a TCP stage is a lookahead horizon bound, which
//! fails whenever its host queue backs up (behind a PFC pause or a busier pacer, with Go-back-N
//! copies or a congestion window that the backlog does not limit). The summed bounds of a host's
//! stages absorbed that; one chain's charge did not, and the retries grew with chain length. So
//! only a queue pair whose window bound survives a backlog (a window and no retransmission
//! timeout, below) has its host-queue charge grouped; every other stage keeps its summed
//! host-queue charge. Remote staging, the event heap and the outbox stay grouped for every stage.
//!
//! # Windows (ruling G8)
//!
//! A queue pair with a window keeps `next_psn − snd_una < w ≤ window_bytes`, so at most
//! `ceil(window_bytes / mtu) + 1` of its data packets are unacknowledged at once. Its receiver
//! sends at most one ACK or NACK per data packet, and the sender has heard of none that still wait
//! in the receiver's host queue. Those counts bound the pair's host queues only while it never
//! rewinds: a retransmission timeout that fires while its packets wait behind a backlog sends again
//! from `snd_una` and leaves the old copies queued (fix round 3, re-review R2-F1). So the window
//! bound applies only to a windowed pair whose retransmission timeout is off. For such a pair it
//! replaces the horizon bound in the source host's queue, its feedback joins the receiver's host
//! queue, and a windowed stage's bounds are charged with its host's chains. Every other queue pair
//! and TCP keep today's bound. A pair on a lossy class can still rewind on a NACK with the timeout
//! off; typed capacity retries remain the recovery path for that.
//!
//! The same window bounds such a pair's remote staging on every link of its routes (ruling R11
//! (b)): at most `ceil(window_bytes / mtu) + 1` of its data packets, and as many feedback packets,
//! are in the network at once, so each per-link charge is the smaller of that and the round bound.
//!
//! Everything here is decided once per plan, with sorted vectors and no map iteration order.

use crate::{FlowGeneratorKind, GeneratorStatus, PacketKind, SimulationImage, StageRole};

const NO_GROUP: u32 = u32::MAX;

/// Arena-charge classes: the same slot is charged separately per class.
pub(crate) const CLASS_DATA: u8 = 0;
pub(crate) const CLASS_FEEDBACK: u8 = 1;

/// The charge class of a packet kind: data, or the feedback that travels the reverse route.
pub(crate) fn charge_class(kind: PacketKind) -> u8 {
    if kind.is_data() {
        CLASS_DATA
    } else {
        CLASS_FEEDBACK
    }
}

/// Which flows of an image share a concurrency bound, decided once per plan.
///
/// `None` from [`SizingConcurrency::for_image`] means neither rule applies (no stage and no
/// windowed queue pair), and every planner then takes its unchanged path.
pub(crate) struct SizingConcurrency {
    /// Per flow: the concurrency group of an unfinished stage (one group per source host), or
    /// [`NO_GROUP`]. Empty when the image has no stage.
    groups: Vec<u32>,
    /// Per group: the stage generations that may hold packets at once, `2 × width`.
    generations: Vec<usize>,
    /// Per group: the source node and its pending compute-timer bound,
    /// `min(width, unfinished compute stages)`.
    compute_timers: Vec<(usize, usize)>,
    /// Per flow: `ceil(window_bytes / mtu) + 1` for a windowed queue pair with its retransmission
    /// timeout off, else zero. Empty when the image has no such pair.
    window_packets: Vec<usize>,
    /// Future stage-notify and compute-timer transitions not already in `initial_events`:
    /// `2 × blocked notifies + scheduled notifies + blocked computes`.
    stage_events: usize,
    /// Whether any host carries a stage (the stage region is planned exactly then).
    has_stages: bool,
}

impl SizingConcurrency {
    /// Builds the groups and windows, or returns `None` (allocating nothing) when no host carries
    /// a stage and no queue pair has a window.
    pub(crate) fn for_image(image: &SimulationImage) -> Option<Self> {
        let mut has_stages = false;
        let mut has_queue_pairs = false;
        for state in &image.host_states {
            has_stages |= !state.stages.is_empty();
            // Every queue pair has a receiver, so a host walk finds them without the generators.
            has_queue_pairs |= state.roce_receivers.is_some();
        }
        let window_packets = if has_queue_pairs {
            window_packets(image)
        } else {
            Vec::new()
        };
        if !has_stages && window_packets.is_empty() {
            return None;
        }
        let mut concurrency = Self {
            groups: Vec::new(),
            generations: Vec::new(),
            compute_timers: Vec::new(),
            window_packets,
            stage_events: 0,
            has_stages,
        };
        if has_stages {
            concurrency.group_stages(image);
        }
        Some(concurrency)
    }

    fn group_stages(&mut self, image: &SimulationImage) {
        let flow_count = image.flows.len();
        // Without a join every stage has at most one local predecessor, so a host's stages form
        // a forest whose leaves are its width (G7's count, kept so such plans cost what G2's
        // did); with joins, the width rule ([`WidthScratch::width`]).
        let joins = !image.stage_joins.is_empty();
        let mut has_successor = Vec::new();
        if !joins {
            // Whether a stage names the flow as its local predecessor (always a stage of the same
            // host). A successor of an unfinished stage is itself unfinished: it is released only
            // once its predecessor completes.
            has_successor = vec![false; flow_count];
            for state in &image.host_states {
                for stage in state.stages.iter().flatten() {
                    if let Some(predecessor) = stage.dependencies.local.one() {
                        if let Some(slot) = has_successor.get_mut(predecessor.0 as usize) {
                            *slot = true;
                        }
                    }
                }
            }
        }
        let mut stage_events = 0_usize;
        let mut groups = vec![NO_GROUP; flow_count];
        let mut scratch = WidthScratch::default();
        for state in &image.host_states {
            if state.stages.is_empty() {
                continue;
            }
            let group = u32::try_from(self.generations.len()).unwrap_or(NO_GROUP - 1);
            let mut leaves = 0_usize;
            let mut compute = 0_usize;
            let mut source = None;
            scratch.unfinished.clear();
            for (position, generator) in state.generators.iter().enumerate() {
                let Some(stage) = state.stage(position) else {
                    continue;
                };
                if !matches!(
                    generator.next_emission.status,
                    GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                ) {
                    continue;
                }
                let flow = generator.flow.0 as usize;
                groups[flow] = group;
                source.get_or_insert(image.flows[flow].source.0 as usize);
                match stage.role {
                    StageRole::Compute(_) => {
                        compute += 1;
                        if generator.next_emission.status == GeneratorStatus::Blocked {
                            stage_events = stage_events.saturating_add(1);
                        }
                    }
                    StageRole::Collective(_)
                        if matches!(generator.kind, FlowGeneratorKind::Constant(_)) =>
                    {
                        let events = if generator.next_emission.status == GeneratorStatus::Blocked {
                            2
                        } else {
                            1
                        };
                        stage_events = stage_events.saturating_add(events);
                    }
                    StageRole::Collective(_) => {}
                }
                if joins {
                    scratch
                        .unfinished
                        .push((generator.flow, operation(stage), stage));
                } else {
                    leaves += usize::from(!has_successor[flow]);
                }
            }
            if let Some(source) = source {
                let width = if joins {
                    scratch.width(&image.stage_joins, &image.stage_streams)
                } else {
                    leaves
                };
                self.generations.push(width.saturating_mul(2));
                self.compute_timers.push((source, width.min(compute)));
            }
        }
        self.groups = groups;
        self.stage_events = stage_events;
    }

    /// Whether any host carries a stage.
    pub(crate) fn has_stages(&self) -> bool {
        self.has_stages
    }

    /// Future stage-notify and compute-timer transitions not already in `initial_events`.
    #[allow(dead_code)]
    pub(crate) fn stage_event_bound(&self) -> usize {
        self.stage_events
    }

    /// The concurrency group of `flow` if it is an unfinished stage.
    pub(crate) fn group(&self, flow: usize) -> Option<u32> {
        self.groups
            .get(flow)
            .copied()
            .filter(|group| *group != NO_GROUP)
    }

    /// The concurrency group in which `flow`'s host-queue source bound is charged: its stage group
    /// for a windowed queue pair with its retransmission timeout off, whose window bound survives a
    /// backlog; otherwise none, so the bound is charged alone (fix rounds 1 to 3, review F1, R1-F1
    /// and R2-F1).
    pub(crate) fn host_queue_group(&self, flow: usize) -> Option<u32> {
        self.window_packets(flow).and_then(|_| self.group(flow))
    }

    /// `ceil(window_bytes / mtu) + 1` if `flow` is a windowed queue pair with its retransmission
    /// timeout off.
    pub(crate) fn window_packets(&self, flow: usize) -> Option<usize> {
        self.window_packets
            .get(flow)
            .copied()
            .filter(|packets| *packets != 0)
    }

    /// Adds each host's pending compute-timer bound to its fallback-heap capacity.
    pub(crate) fn add_compute_timers(&self, capacities: &mut [usize]) {
        for &(source, timers) in &self.compute_timers {
            capacities[source] = capacities[source].saturating_add(timers);
        }
    }
}

/// Each host's width (the stages it may run at once) in host order, for tests of the sizing rule;
/// empty when the image has no stage.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn stage_widths_for_testing(image: &SimulationImage) -> Vec<usize> {
    SizingConcurrency::for_image(image).map_or_else(Vec::new, |concurrency| {
        concurrency
            .generations
            .iter()
            .map(|generations| generations / 2)
            .collect()
    })
}

/// The operation a stage belongs to: its collective, or its compute group (one stage per host).
fn operation(stage: crate::CollectiveStage) -> u64 {
    match stage.role {
        StageRole::Collective(identity) => identity.collective_id.saturating_mul(2),
        StageRole::Compute(compute) => compute.compute_id.saturating_mul(2).saturating_add(1),
    }
}

/// Reused buffers of the per-host width computation (ruling R11 (a)).
#[derive(Default)]
struct WidthScratch {
    /// The host's unfinished stages in ascending flow order, with their operations.
    unfinished: Vec<(crate::FlowId, u64, crate::CollectiveStage)>,
    /// The distinct operations, ascending.
    operations: Vec<u64>,
    /// Per operation: its local roots on the host (its width) and its predecessor count.
    roots: Vec<usize>,
    indegree: Vec<usize>,
    /// `(predecessor operation, operation)` edges, sorted and distinct; and the same edges as
    /// `(operation, predecessor operation)`, sorted.
    edges: Vec<(usize, usize)>,
    edges_in: Vec<(usize, usize)>,
    /// Per operation: the chain it extends, and per chain whether its end is still open.
    chain_of: Vec<usize>,
    /// Per operation: its issue stream (0 unless the image lists it).
    streams: Vec<u32>,
    chain_end: Vec<usize>,
    chain_weight: Vec<usize>,
    ready: std::collections::BinaryHeap<std::cmp::Reverse<usize>>,
}

impl WidthScratch {
    /// A bound on how many of the host's unfinished stages are active at once.
    ///
    /// The stages of one operation at a host form chains below its roots (a stage that waits for
    /// no stage of its own operation): a ring channel's steps, an all-to-all's pairs, one compute
    /// stage. An operation that follows another at the host (a local predecessor in it) starts
    /// only once that one completed there. So the operations, ordered by those edges, are covered
    /// by chains whose operations never run at once; a greedy cover in topological order gives
    /// each operation the chain of a predecessor on its own issue stream whose chain still ends
    /// there. At most one operation per chain runs at a time, with at most its roots active, so
    /// the width is the sum over chains of their widest operation. With the image's streams (one
    /// chain per stream, ruling R11 (a)) this is the sum of each stream's widest operation: an
    /// operation never takes another stream's chain, which would leave its own stream's rest on a
    /// second chain and count that stream's widest operation twice (review F9). The cover follows
    /// only real ordering edges, so it stays sound whatever the streams say. On a forest of single-root operations (every P14 and
    /// P15 collective) this is G7's leaf count; a join (the stage after an all-to-all or a
    /// multi-channel ring) does not hide its predecessors' concurrency.
    fn width(&mut self, joins: &[crate::FlowId], streams: &[crate::StageStream]) -> usize {
        let operation_of = |unfinished: &[(crate::FlowId, u64, crate::CollectiveStage)],
                            flow: crate::FlowId| {
            unfinished
                .binary_search_by_key(&flow, |entry| entry.0)
                .ok()
                .map(|index| unfinished[index].1)
        };
        self.operations.clear();
        self.operations
            .extend(self.unfinished.iter().map(|entry| entry.1));
        self.operations.sort_unstable();
        self.operations.dedup();
        let count = self.operations.len();
        self.streams.clear();
        self.streams
            .extend(self.operations.iter().map(|&operation| {
                let id = operation / 2;
                let operation = if operation % 2 == 0 {
                    crate::StageOperation::Collective(id)
                } else {
                    crate::StageOperation::Compute(id)
                };
                streams
                    .binary_search_by_key(&operation, |entry| entry.operation)
                    .map_or(0, |index| streams[index].stream)
            }));
        self.roots.clear();
        self.roots.resize(count, 0);
        self.edges.clear();
        for &(_, operation, stage) in &self.unfinished {
            let index = self
                .operations
                .binary_search(&operation)
                .expect("every unfinished stage's operation is listed");
            let mut own_predecessor = false;
            for predecessor in stage.dependencies.local.iter(joins) {
                match operation_of(&self.unfinished, predecessor) {
                    Some(other) if other == operation => own_predecessor = true,
                    Some(other) => {
                        let from = self
                            .operations
                            .binary_search(&other)
                            .expect("every unfinished stage's operation is listed");
                        self.edges.push((from, index));
                    }
                    // A finished predecessor runs no more.
                    None => {}
                }
            }
            if !own_predecessor {
                self.roots[index] += 1;
            }
        }
        self.edges.sort_unstable();
        self.edges.dedup();
        self.edges_in.clear();
        self.edges_in
            .extend(self.edges.iter().map(|&(from, to)| (to, from)));
        self.edges_in.sort_unstable();
        self.indegree.clear();
        self.indegree.resize(count, 0);
        for &(_, to) in &self.edges {
            self.indegree[to] += 1;
        }
        self.ready.clear();
        for (index, &degree) in self.indegree.iter().enumerate() {
            if degree == 0 {
                self.ready.push(std::cmp::Reverse(index));
            }
        }
        self.chain_of.clear();
        self.chain_of.resize(count, usize::MAX);
        self.chain_end.clear();
        self.chain_weight.clear();
        // An operation's successors and predecessors are contiguous runs of the sorted edges.
        let mut processed = 0_usize;
        while let Some(std::cmp::Reverse(index)) = self.ready.pop() {
            processed += 1;
            let mut chain = None;
            let start = self.edges_in.partition_point(|&(to, _)| to < index);
            for &(to, from) in &self.edges_in[start..] {
                if to != index {
                    break;
                }
                if self.streams[from] == self.streams[index]
                    && self.chain_end[self.chain_of[from]] == from
                {
                    chain = Some(self.chain_of[from]);
                    break;
                }
            }
            let chain = chain.unwrap_or_else(|| {
                self.chain_end.push(index);
                self.chain_weight.push(0);
                self.chain_end.len() - 1
            });
            self.chain_of[index] = chain;
            self.chain_end[chain] = index;
            self.chain_weight[chain] = self.chain_weight[chain].max(self.roots[index]);
            let start = self.edges.partition_point(|&(from, _)| from < index);
            for position in start..self.edges.len() {
                let (from, to) = self.edges[position];
                if from != index {
                    break;
                }
                self.indegree[to] -= 1;
                if self.indegree[to] == 0 {
                    self.ready.push(std::cmp::Reverse(to));
                }
            }
        }
        let width = self.chain_weight.iter().sum::<usize>();
        if processed == count {
            return width;
        }
        // A cycle (which lowering never builds) leaves operations unordered: count all their
        // roots, so the bound stays sound.
        width.saturating_add(
            (0..count)
                .filter(|&index| self.chain_of[index] == usize::MAX)
                .map(|index| self.roots[index])
                .sum::<usize>(),
        )
    }
}

/// Per flow, `ceil(window_bytes / mtu) + 1` for each windowed queue pair whose retransmission
/// timeout is off and zero otherwise; empty when there is no such pair.
fn window_packets(image: &SimulationImage) -> Vec<usize> {
    let mut packets = Vec::new();
    for generator in image.host_states.iter().flat_map(|state| &state.generators) {
        let FlowGeneratorKind::Roce(roce) = generator.kind else {
            continue;
        };
        // A timeout rewinds the pair behind a backlog, so its window bounds nothing there.
        if roce.window_bytes == 0 || roce.rto_ns != 0 {
            continue;
        }
        if packets.is_empty() {
            packets = vec![0; image.flows.len()];
        }
        packets[generator.flow.0 as usize] =
            usize::try_from(roce.window_bytes.div_ceil(roce.pacer.mtu_bytes.max(1)))
                .unwrap_or(usize::MAX)
                .saturating_add(1);
    }
    packets
}

/// Per-flow arena bounds of stage flows, gathered so each host's stages are charged together.
#[derive(Default)]
pub(crate) struct ConcurrentCharges {
    entries: Vec<(u32, usize, u8, usize)>,
}

impl ConcurrentCharges {
    /// Records the bound `bound` of a stage of `group` on arena slot `slot`.
    pub(crate) fn push(&mut self, group: u32, slot: usize, class: u8, bound: usize) {
        if bound != 0 {
            self.entries.push((group, slot, class, bound));
        }
    }

    /// Adds each `(group, slot, class)`'s charge, `min(sum, 2 × width × max)`, to its slot.
    pub(crate) fn apply(mut self, concurrency: &SizingConcurrency, capacities: &mut [usize]) {
        // The fold is a sum and a maximum, so the order inside one key does not matter.
        self.entries
            .sort_unstable_by_key(|&(group, slot, class, _)| (group, slot, class));
        let mut start = 0;
        while start < self.entries.len() {
            let (group, slot, class, _) = self.entries[start];
            let mut sum = 0_usize;
            let mut max = 0_usize;
            let mut end = start;
            while end < self.entries.len() && self.entries[end].0 == group {
                let entry = self.entries[end];
                if (entry.1, entry.2) != (slot, class) {
                    break;
                }
                sum = sum.saturating_add(entry.3);
                max = max.max(entry.3);
                end += 1;
            }
            let concurrent = max.saturating_mul(concurrency.generations[group as usize]);
            capacities[slot] = capacities[slot].saturating_add(sum.min(concurrent));
            start = end;
        }
    }
}

/// Charges one per-flow bound on `slot`: directly for a flow outside every group, or to `charges`
/// for an unfinished stage.
#[inline]
pub(crate) fn charge(
    capacities: &mut [usize],
    charges: &mut ConcurrentCharges,
    group: Option<u32>,
    slot: usize,
    class: u8,
    bound: usize,
) {
    match group {
        None => capacities[slot] = capacities[slot].saturating_add(bound),
        Some(group) => charges.push(group, slot, class, bound),
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{
        CollectiveStage, ComputeStage, ConstantGenerator, FlowDescriptor, FlowGeneratorKind,
        FlowGeneratorState, FlowId, GeneratorFeedbackState, GeneratorTermination, HostState,
        LinkId, NodeId, PayloadId, ScheduledEmission, StageDependencies,
    };

    fn generator(flow: u64, status: GeneratorStatus) -> FlowGeneratorState {
        FlowGeneratorState {
            flow: FlowId(flow),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status,
                departure_time_ns: 0,
                payload: PayloadId(0),
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Constant(ConstantGenerator {
                first_departure_ns: 0,
                interval_ns: 1,
                packet_size_bytes: 0,
                termination: GeneratorTermination::Bytes(0),
            }),
        }
    }

    fn stage(local: Option<u64>) -> CollectiveStage {
        CollectiveStage {
            role: StageRole::Compute(ComputeStage {
                compute_id: 0,
                group_size: 2,
                rank: 0,
                duration_ns: 1,
            }),
            dependencies: StageDependencies {
                local: local.map_or(crate::StagePredecessors::None, |flow| {
                    crate::StagePredecessors::One(FlowId(flow))
                }),
                inbound: crate::StagePredecessors::None,
                inbound_predecessor_bytes: 0,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated: local.is_none(),
        }
    }

    fn host(
        generators: Vec<FlowGeneratorState>,
        stages: Vec<Option<CollectiveStage>>,
    ) -> HostState {
        HostState {
            egress_link: LinkId(0),
            queue: std::collections::VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
            generators,
            stages,
            tcp_receivers: Vec::new(),
            dcqcn_receivers: Vec::new(),
            roce_receivers: None,
            pfc: None,
            next_origin_seq: 0,
            next_payload_seq: 0,
            sourced_packets: 0,
            departed_packets: 0,
            received_packets: 0,
        }
    }

    /// Host A (node 0) owns flow 0 (a finished root), flows 1 and 4 (both after flow 0), flow 7
    /// (after flow 1) and flow 5 (no stage): its unfinished stages 1, 4 and 7 form two chains,
    /// 1 -> 7 and 4. Host B (node 1) owns flow 2 (a running root) and flow 3 (after flow 2): one
    /// chain. Host C owns flow 6 and no stage.
    fn image() -> SimulationImage {
        use GeneratorStatus::{Blocked, Finished, Scheduled};
        let a = host(
            vec![
                generator(0, Finished),
                generator(1, Blocked),
                generator(4, Blocked),
                generator(5, Scheduled),
                generator(7, Blocked),
            ],
            vec![
                Some(stage(None)),
                Some(stage(Some(0))),
                Some(stage(Some(0))),
                None,
                Some(stage(Some(1))),
            ],
        );
        let b = host(
            vec![generator(2, Scheduled), generator(3, Blocked)],
            vec![Some(stage(None)), Some(stage(Some(2)))],
        );
        let sources = [0, 0, 1, 1, 0, 0, 2, 0];
        SimulationImage {
            stop_time_ns: 0,
            nodes: Vec::new(),
            host_states: vec![a, b, host(vec![generator(6, Scheduled)], Vec::new())],
            switch_states: Vec::new(),
            flows: (0..8)
                .map(|id| FlowDescriptor {
                    id: FlowId(id),
                    source: NodeId(sources[id as usize]),
                    target: NodeId(2),
                    priority: 0,
                    feedback_priority: 0,
                    route: Vec::new(),
                    reverse_route: Vec::new(),
                })
                .collect(),
            initial_packets: Vec::new(),
            links: Vec::new(),
            channels: Vec::new(),
            initial_events: Vec::new(),
            seed: 0,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Vec::new(),
        }
    }

    #[test]
    fn a_stageless_image_builds_nothing() {
        let mut stageless = image();
        for state in &mut stageless.host_states {
            state.stages.clear();
        }
        assert!(SizingConcurrency::for_image(&stageless).is_none());
    }

    #[test]
    fn unfinished_stages_group_by_host_and_count_their_chains() {
        let concurrency = SizingConcurrency::for_image(&image()).expect("stages");
        assert!(concurrency.has_stages());
        // The finished root and the plain flow are charged alone.
        let groups = (0..8)
            .map(|flow| concurrency.group(flow))
            .collect::<Vec<_>>();
        assert_eq!(
            groups,
            [
                None,
                Some(0),
                Some(1),
                Some(1),
                Some(0),
                None,
                None,
                Some(0)
            ]
        );
        // Host A: two chains (1 -> 7 and 4); host B: one chain (2 -> 3).
        assert_eq!(concurrency.generations, [4, 2]);
        // Pending compute timers: min(chains, unfinished compute stages).
        assert_eq!(concurrency.compute_timers, [(0, 2), (1, 1)]);
        let mut timers = vec![0; 3];
        concurrency.add_compute_timers(&mut timers);
        assert_eq!(timers, [2, 1, 0]);
    }

    #[test]
    fn only_windowed_queue_pairs_get_a_window_bound() {
        let mut image = image();
        for state in &mut image.host_states {
            state.stages.clear();
        }
        let roce = |window_bytes, rto_ns| {
            FlowGeneratorKind::Roce(crate::RoceGenerator {
                pacer: crate::RocePacer {
                    first_pacing_time_ns: 0,
                    pacing_interval_ns: 1,
                    mtu_bytes: 1_000,
                    total_bytes: 1_000_000,
                    credit_quanta: 0,
                },
                controller: crate::DcqcnController::pristine(crate::DcqcnControllerConfig {
                    initial_rate_bps: 1,
                    minimum_rate_bps: 1,
                    maximum_rate_bps: 1,
                    additive_rate_bps: 1,
                    hyper_rate_bps: 1,
                    g_q63: 1,
                    alpha_interval_ns: 1,
                    decrease_interval_ns: 1,
                    increase_interval_ns: 1,
                    fast_recovery_steps: 1,
                    clamp_target_rate: false,
                }),
                pacing_timer_payload: PayloadId(9),
                next_psn: 0,
                snd_una: 0,
                rto_deadline_ns: 0,
                rto_ns,
                window_bytes,
                pacer_armed: true,
                variable_window: false,
                window_parked: false,
                congestion_control: crate::RoceCongestionControl::Dcqcn,
            })
        };
        image.host_states[0].generators[1].kind = roce(0, 0);
        image.host_states[0].roce_receivers = Some(Box::new([]));
        // A queue pair without a window: neither rule applies.
        assert!(SizingConcurrency::for_image(&image).is_none());
        // A windowed pair with a retransmission timeout rewinds behind a backlog: no bound.
        image.host_states[0].generators[2].kind = roce(50_001, 100_000);
        assert!(SizingConcurrency::for_image(&image).is_none());
        image.host_states[0].generators[2].kind = roce(50_001, 0);
        let concurrency = SizingConcurrency::for_image(&image).expect("a windowed pair");
        assert!(!concurrency.has_stages());
        assert_eq!(concurrency.window_packets(1), None);
        // ceil(50,001 / 1,000) + 1.
        assert_eq!(concurrency.window_packets(4), Some(52));
        assert_eq!(concurrency.group(4), None);
        assert_eq!(concurrency.stage_event_bound(), 0);
    }

    #[test]
    fn stage_event_bound_counts_future_notify_and_compute_events() {
        use crate::{
            CollectiveAlgorithm, CollectiveChannelPolicy, CollectiveChunkPolicy, CollectivePhase,
            CollectiveStageIdentity, TcpCongestionControl, TcpGenerator,
        };
        use GeneratorStatus::{Blocked, Finished, Scheduled, Stopped};

        let collective_stage = |step: u32, activated: bool| CollectiveStage {
            role: StageRole::Collective(CollectiveStageIdentity {
                collective_id: 1,
                algorithm: CollectiveAlgorithm::SendRecv,
                channel: 0,
                group_size: 2,
                declared_total_bytes: 1_000,
                rank: 0,
                phase: CollectivePhase::AllGather,
                step,
                chunk_policy: CollectiveChunkPolicy::EqualRemainderLast,
                channel_policy: CollectiveChannelPolicy::Pair,
                chunk_offset_bytes: 0,
                chunk_bytes: 1_000,
            }),
            dependencies: StageDependencies {
                local: crate::StagePredecessors::None,
                inbound: crate::StagePredecessors::None,
                inbound_predecessor_bytes: 0,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated,
        };
        let compute_stage = |compute_id: u64, activated: bool| CollectiveStage {
            role: StageRole::Compute(ComputeStage {
                compute_id,
                group_size: 1,
                rank: 0,
                duration_ns: 10,
            }),
            dependencies: StageDependencies {
                local: crate::StagePredecessors::None,
                inbound: crate::StagePredecessors::None,
                inbound_predecessor_bytes: 0,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated,
        };
        let tcp_generator = |flow: u64, status: GeneratorStatus| {
            let mut gen = generator(flow, status);
            gen.kind = FlowGeneratorKind::Tcp(TcpGenerator::new(
                1_000,
                1_000,
                40,
                TcpCongestionControl::reno(1_000),
            ));
            gen
        };

        // Flow 0: blocked notify (+2)
        // Flow 1: scheduled notify (+1)
        // Flow 2: finished notify (+0)
        // Flow 3: stopped notify (+0)
        // Flow 4: blocked compute (+1)
        // Flow 5: scheduled compute (+0)
        // Flow 6: finished compute (+0)
        // Flow 7: stopped compute (+0)
        // Flow 8: blocked TCP collective (+0)
        // Flow 9: scheduled TCP collective (+0)
        // Flow 10: plain (non-stage) constant (+0)
        let host0 = host(
            vec![
                generator(0, Blocked),
                generator(1, Scheduled),
                generator(2, Finished),
                generator(3, Stopped),
                generator(4, Blocked),
                generator(5, Scheduled),
                generator(6, Finished),
                generator(7, Stopped),
                tcp_generator(8, Blocked),
                tcp_generator(9, Scheduled),
                generator(10, Scheduled),
            ],
            vec![
                Some(collective_stage(0, false)),
                Some(collective_stage(1, true)),
                Some(collective_stage(2, true)),
                Some(collective_stage(3, true)),
                Some(compute_stage(0, false)),
                Some(compute_stage(1, true)),
                Some(compute_stage(2, true)),
                Some(compute_stage(3, true)),
                Some(collective_stage(4, false)),
                Some(collective_stage(5, true)),
                None,
            ],
        );
        let image = SimulationImage {
            stop_time_ns: 10_000,
            nodes: Vec::new(),
            host_states: vec![host0],
            switch_states: Vec::new(),
            flows: (0..11)
                .map(|id| FlowDescriptor {
                    id: FlowId(id),
                    source: NodeId(0),
                    target: NodeId(1),
                    priority: 0,
                    feedback_priority: 0,
                    route: Vec::new(),
                    reverse_route: Vec::new(),
                })
                .collect(),
            initial_packets: Vec::new(),
            links: Vec::new(),
            channels: Vec::new(),
            initial_events: Vec::new(),
            seed: 0,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Vec::new(),
        };

        let concurrency = SizingConcurrency::for_image(&image).expect("stages");
        // 2 * 1 blocked notify + 1 * 1 scheduled notify + 1 * 1 blocked compute = 4.
        assert_eq!(concurrency.stage_event_bound(), 4);

        // From the existing helper image(): 4 blocked compute stages (flows 1, 3, 4, 7),
        // 1 scheduled compute stage (flow 2), 1 finished compute stage (flow 0), 2 plain flows.
        let helper = SizingConcurrency::for_image(&self::image()).expect("stages");
        assert_eq!(helper.stage_event_bound(), 4);

        let local = local_request_reply_image();
        crate::validate(&local, crate::Backend::Scalar).expect("valid local request/reply image");
        assert_eq!(
            SizingConcurrency::for_image(&local)
                .expect("stages")
                .stage_event_bound(),
            4
        );

        let no_channel = no_channel_compute_chain_image(5);
        crate::validate(&no_channel, crate::Backend::Scalar)
            .expect("valid no-channel compute chain image");
        assert_eq!(
            SizingConcurrency::for_image(&no_channel)
                .expect("stages")
                .stage_event_bound(),
            5
        );

        let tcp_image = routed_tcp_image();
        crate::validate(&tcp_image, crate::Backend::Scalar).expect("valid routed TCP image");
        assert!(SizingConcurrency::for_image(&tcp_image).is_none());
    }

    /// Valid two-host local request (scheduled notify) -> compute (blocked) -> reply (blocked
    /// notify) image with zero routed packets, matching `tests/fixtures/p19/notify_round_bound.toml`.
    pub(crate) fn local_request_reply_image() -> SimulationImage {
        use crate::{
            CollectiveAlgorithm, CollectiveChannelPolicy, CollectiveChunkPolicy, CollectivePhase,
            CollectiveStageIdentity, Event, EventKey, EventKind, LinkDescriptor, NodeDescriptor,
            NodeKind, PacketDescriptor, RemoteChannel, StagePredecessors,
        };
        use GeneratorStatus::{Blocked, Scheduled};

        let request_stage = CollectiveStage {
            role: StageRole::Collective(CollectiveStageIdentity {
                collective_id: 0,
                algorithm: CollectiveAlgorithm::SendRecv,
                channel: 0,
                group_size: 2,
                declared_total_bytes: 1_000,
                rank: 0,
                phase: CollectivePhase::SendRecv,
                step: 1,
                chunk_policy: CollectiveChunkPolicy::EqualRemainderLast,
                channel_policy: CollectiveChannelPolicy::Pair,
                chunk_offset_bytes: 0,
                chunk_bytes: 1_000,
            }),
            dependencies: StageDependencies {
                local: StagePredecessors::None,
                inbound: StagePredecessors::None,
                inbound_predecessor_bytes: 0,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated: true,
        };
        let work_stage = CollectiveStage {
            role: StageRole::Compute(ComputeStage {
                compute_id: 0,
                group_size: 1,
                rank: 0,
                duration_ns: 1_000,
            }),
            dependencies: StageDependencies {
                local: StagePredecessors::None,
                inbound: StagePredecessors::One(FlowId(0)),
                inbound_predecessor_bytes: 1_000,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated: false,
        };
        let reply_stage = CollectiveStage {
            role: StageRole::Collective(CollectiveStageIdentity {
                collective_id: 1,
                algorithm: CollectiveAlgorithm::SendRecv,
                channel: 0,
                group_size: 2,
                declared_total_bytes: 1_000,
                rank: 0,
                phase: CollectivePhase::SendRecv,
                step: 1,
                chunk_policy: CollectiveChunkPolicy::EqualRemainderLast,
                channel_policy: CollectiveChannelPolicy::Pair,
                chunk_offset_bytes: 0,
                chunk_bytes: 1_000,
            }),
            dependencies: StageDependencies {
                local: StagePredecessors::One(FlowId(1)),
                inbound: StagePredecessors::None,
                inbound_predecessor_bytes: 0,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated: false,
        };

        let request_gen = FlowGeneratorState {
            flow: FlowId(0),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: Scheduled,
                departure_time_ns: 4,
                payload: PayloadId(2),
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Constant(ConstantGenerator {
                first_departure_ns: 25,
                interval_ns: 4,
                packet_size_bytes: 1_000,
                termination: GeneratorTermination::Bytes(1_000),
            }),
        };
        let work_gen = FlowGeneratorState {
            flow: FlowId(1),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: Blocked,
                departure_time_ns: 0,
                payload: PayloadId(0),
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Constant(ConstantGenerator {
                first_departure_ns: 0,
                interval_ns: 1_000,
                packet_size_bytes: 0,
                termination: GeneratorTermination::Bytes(0),
            }),
        };
        let reply_gen = FlowGeneratorState {
            flow: FlowId(2),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: Blocked,
                departure_time_ns: 0,
                payload: PayloadId(0),
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Constant(ConstantGenerator {
                first_departure_ns: 25,
                interval_ns: 4,
                packet_size_bytes: 1_000,
                termination: GeneratorTermination::Bytes(1_000),
            }),
        };

        let mut host0 = host(vec![request_gen], vec![Some(request_stage)]);
        host0.egress_link = LinkId(0);
        host0.next_origin_seq = 1;
        host0.next_payload_seq = 2;
        let mut host1 = host(
            vec![work_gen, reply_gen],
            vec![Some(work_stage), Some(reply_stage)],
        );
        host1.egress_link = LinkId(1);

        SimulationImage {
            stop_time_ns: 10_000_000,
            nodes: vec![
                NodeDescriptor {
                    id: NodeId(0),
                    kind: NodeKind::Host,
                    state_slot: 0,
                },
                NodeDescriptor {
                    id: NodeId(1),
                    kind: NodeKind::Host,
                    state_slot: 1,
                },
            ],
            host_states: vec![host0, host1],
            switch_states: Vec::new(),
            flows: vec![
                FlowDescriptor {
                    id: FlowId(0),
                    source: NodeId(0),
                    target: NodeId(1),
                    priority: 0,
                    feedback_priority: 0,
                    route: Vec::new(),
                    reverse_route: Vec::new(),
                },
                FlowDescriptor {
                    id: FlowId(1),
                    source: NodeId(1),
                    target: NodeId(1),
                    priority: 0,
                    feedback_priority: 0,
                    route: Vec::new(),
                    reverse_route: Vec::new(),
                },
                FlowDescriptor {
                    id: FlowId(2),
                    source: NodeId(1),
                    target: NodeId(0),
                    priority: 0,
                    feedback_priority: 0,
                    route: Vec::new(),
                    reverse_route: Vec::new(),
                },
            ],
            initial_packets: vec![PacketDescriptor {
                id: PayloadId(2),
                flow: FlowId(0),
                size_bytes: 1_000,
                kind: PacketKind::StageNotify,
                ecn_marked: false,
            }],
            links: vec![
                LinkDescriptor {
                    id: LinkId(0),
                    source: NodeId(0),
                    target: NodeId(1),
                    rate_bps: 2_400_000_000_000,
                    propagation_ns: 25,
                },
                LinkDescriptor {
                    id: LinkId(1),
                    source: NodeId(1),
                    target: NodeId(0),
                    rate_bps: 2_400_000_000_000,
                    propagation_ns: 25,
                },
            ],
            channels: vec![
                RemoteChannel {
                    source: NodeId(0),
                    target: NodeId(1),
                    link: LinkId(0),
                    event_kind: EventKind::RemoteArrival,
                    min_delay_ns: 25,
                },
                RemoteChannel {
                    source: NodeId(1),
                    target: NodeId(0),
                    link: LinkId(1),
                    event_kind: EventKind::RemoteArrival,
                    min_delay_ns: 25,
                },
            ],
            initial_events: vec![Event {
                key: EventKey {
                    time_ns: 4,
                    phase: crate::event_phase(EventKind::PacingTimer),
                    origin_node: NodeId(0),
                    origin_seq: 0,
                },
                target: NodeId(0),
                kind: EventKind::PacingTimer,
                payload: PayloadId(2),
            }],
            seed: 11,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Vec::new(),
        }
    }

    /// Valid single-host compute chain with zero channels (`channels.is_empty()`), 1 scheduled root
    /// compute stage and `blocked_count` chained blocked compute stages.
    pub(crate) fn no_channel_compute_chain_image(blocked_count: usize) -> SimulationImage {
        use crate::{
            Event, EventKey, EventKind, LinkDescriptor, NodeDescriptor, NodeKind, PacketDescriptor,
            StagePredecessors,
        };
        use GeneratorStatus::{Blocked, Scheduled};

        let mut generators = Vec::with_capacity(blocked_count + 1);
        let mut stages = Vec::with_capacity(blocked_count + 1);
        let mut flows = Vec::with_capacity(blocked_count + 1);
        for index in 0..=blocked_count {
            let id = index as u64;
            let is_root = index == 0;
            generators.push(FlowGeneratorState {
                flow: FlowId(id),
                packets_emitted: 0,
                bytes_emitted: 0,
                next_emission: ScheduledEmission {
                    status: if is_root { Scheduled } else { Blocked },
                    departure_time_ns: u64::from(is_root),
                    payload: PayloadId(u64::from(is_root)),
                },
                rng_state: 0,
                feedback: GeneratorFeedbackState {
                    arrivals: 0,
                    outstanding_bytes: 0,
                    unacknowledged_bytes: 0,
                },
                kind: FlowGeneratorKind::Constant(ConstantGenerator {
                    first_departure_ns: 0,
                    interval_ns: 1,
                    packet_size_bytes: 0,
                    termination: GeneratorTermination::Bytes(0),
                }),
            });
            stages.push(Some(CollectiveStage {
                role: StageRole::Compute(ComputeStage {
                    compute_id: id,
                    group_size: 1,
                    rank: 0,
                    duration_ns: 1,
                }),
                dependencies: StageDependencies {
                    local: if is_root {
                        StagePredecessors::None
                    } else {
                        StagePredecessors::One(FlowId(id - 1))
                    },
                    inbound: StagePredecessors::None,
                    inbound_predecessor_bytes: 0,
                    inbound_bytes_received: 0,
                    local_completed: 0,
                },
                activated: is_root,
            }));
            flows.push(FlowDescriptor {
                id: FlowId(id),
                source: NodeId(0),
                target: NodeId(0),
                priority: 0,
                feedback_priority: 0,
                route: Vec::new(),
                reverse_route: Vec::new(),
            });
        }
        let mut host0 = host(generators, stages);
        host0.egress_link = LinkId(0);
        host0.next_origin_seq = 1;
        host0.next_payload_seq = 2;

        SimulationImage {
            stop_time_ns: 10_000,
            nodes: vec![NodeDescriptor {
                id: NodeId(0),
                kind: NodeKind::Host,
                state_slot: 0,
            }],
            host_states: vec![host0],
            switch_states: Vec::new(),
            flows,
            initial_packets: vec![PacketDescriptor {
                id: PayloadId(1),
                flow: FlowId(0),
                size_bytes: 0,
                kind: PacketKind::Data,
                ecn_marked: false,
            }],
            links: vec![LinkDescriptor {
                id: LinkId(0),
                source: NodeId(0),
                target: NodeId(0),
                rate_bps: 100_000_000_000,
                propagation_ns: 10,
            }],
            channels: Vec::new(),
            initial_events: vec![Event {
                key: EventKey {
                    time_ns: 1,
                    phase: crate::event_phase(EventKind::PacingTimer),
                    origin_node: NodeId(0),
                    origin_seq: 0,
                },
                target: NodeId(0),
                kind: EventKind::PacingTimer,
                payload: PayloadId(1),
            }],
            seed: 11,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Vec::new(),
        }
    }

    /// Valid two-host routed TCP image (`stop_time_ns = 10_000 s`) for pinning horizon-aware TCP
    /// round/dispatch bounds independently of arena and Full observation sizing.
    pub(crate) fn routed_tcp_image() -> SimulationImage {
        use crate::{
            Event, EventKey, EventKind, LinkDescriptor, NodeDescriptor, NodeKind, PacketDescriptor,
            RemoteChannel, TcpCongestionControl, TcpDataHeader, TcpGenerator, TcpReceiverState,
        };

        let tcp = TcpGenerator::new(1_000, 1_000, 40, TcpCongestionControl::reno(1_000));
        let first_packet = PacketDescriptor {
            id: PayloadId(2),
            flow: FlowId(0),
            size_bytes: 1_000,
            kind: PacketKind::TcpData(TcpDataHeader {
                sequence: 0,
                sent_time_ns: 0,
                retransmission: false,
            }),
            ecn_marked: false,
        };
        let forward = LinkDescriptor {
            id: LinkId(0),
            source: NodeId(0),
            target: NodeId(1),
            rate_bps: 100_000_000_000,
            propagation_ns: 500,
        };
        let reverse = LinkDescriptor {
            id: LinkId(1),
            source: NodeId(1),
            target: NodeId(0),
            rate_bps: 100_000_000_000,
            propagation_ns: 500,
        };
        let mut host0 = host(
            vec![FlowGeneratorState {
                flow: FlowId(0),
                packets_emitted: 0,
                bytes_emitted: 0,
                next_emission: ScheduledEmission {
                    status: GeneratorStatus::Scheduled,
                    departure_time_ns: 0,
                    payload: first_packet.id,
                },
                rng_state: 0,
                feedback: GeneratorFeedbackState {
                    arrivals: 0,
                    outstanding_bytes: 0,
                    unacknowledged_bytes: 0,
                },
                kind: FlowGeneratorKind::Tcp(tcp),
            }],
            Vec::new(),
        );
        host0.egress_link = LinkId(0);
        host0.next_origin_seq = 1;
        host0.next_payload_seq = 2;

        let mut host1 = host(Vec::new(), Vec::new());
        host1.egress_link = LinkId(1);
        host1.tcp_receivers = vec![TcpReceiverState {
            flow: FlowId(0),
            ack_size_bytes: 40,
            next_expected_sequence: 0,
            out_of_order: Vec::new(),
        }];

        SimulationImage {
            stop_time_ns: 10_000_000_000_000,
            nodes: vec![
                NodeDescriptor {
                    id: NodeId(0),
                    kind: NodeKind::Host,
                    state_slot: 0,
                },
                NodeDescriptor {
                    id: NodeId(1),
                    kind: NodeKind::Host,
                    state_slot: 1,
                },
            ],
            host_states: vec![host0, host1],
            switch_states: Vec::new(),
            flows: vec![FlowDescriptor {
                id: FlowId(0),
                source: NodeId(0),
                target: NodeId(1),
                priority: 0,
                feedback_priority: 0,
                route: vec![LinkId(0)],
                reverse_route: vec![LinkId(1)],
            }],
            initial_packets: vec![first_packet],
            links: vec![forward, reverse],
            channels: vec![
                RemoteChannel::for_packet_link(forward, 1).unwrap(),
                RemoteChannel::for_packet_link(reverse, 40).unwrap(),
            ],
            initial_events: vec![Event {
                key: EventKey {
                    time_ns: 0,
                    phase: crate::event_phase(EventKind::PacketArrival),
                    origin_node: NodeId(0),
                    origin_seq: 0,
                },
                target: NodeId(0),
                kind: EventKind::PacketArrival,
                payload: first_packet.id,
            }],
            seed: 11,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Vec::new(),
        }
    }

    #[test]
    fn a_group_is_charged_the_lesser_of_its_sum_and_its_concurrent_generations() {
        let concurrency = SizingConcurrency::for_image(&image()).expect("stages");
        let mut capacities = vec![1; 3];
        let mut charges = ConcurrentCharges::default();
        // Host A's three stages fit under four generations of the largest: their sum.
        for bound in [5, 7, 3] {
            charge(&mut capacities, &mut charges, Some(0), 2, CLASS_DATA, bound);
        }
        // Host B's three equal bounds exceed two generations: two of them. Its feedback and a
        // second slot are charged apart, and a flow outside every group is added directly.
        for bound in [10, 10, 10] {
            charge(&mut capacities, &mut charges, Some(1), 2, CLASS_DATA, bound);
        }
        charge(&mut capacities, &mut charges, Some(1), 2, CLASS_FEEDBACK, 4);
        charge(&mut capacities, &mut charges, Some(1), 0, CLASS_DATA, 6);
        charge(&mut capacities, &mut charges, None, 1, CLASS_DATA, 9);
        assert_eq!(capacities, [1, 10, 1]);
        charges.apply(&concurrency, &mut capacities);
        assert_eq!(capacities, [1 + 6, 10, 1 + 15 + 20 + 4]);
    }
}
