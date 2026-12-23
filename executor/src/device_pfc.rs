//! Device PFC plane codec shared by Metal and CUDA.
//!
//! The planner appends a PFC region to the scheduler plane only for images with PFC state.
//! The shared `P_PFC_OFFSET` word holds its offset, a tagged credit-region offset on credit
//! images, or [`NONE`] when neither form of link control is present.
//!
//! Region layout, as absolute word offsets from the region start `R`:
//!
//! - `R + node`: the node's PFC queue row offset (absolute in the plane), or [`NONE`].
//! - `R + node_count + flow`: the flow's PFC class word, `priority | ((feedback_priority ^
//!   priority) << 8) | (slot << 16)`. Bits 0..8 hold the data class. A CNP, RoCE ACK or RoCE NACK
//!   uses `(word ^ (word >> 8)) & 0xff` for its feedback class. Bits 16..64 hold a queue pair's
//!   slot in its host's queue-pair list when the host has a PFC row and are zero for every other
//!   flow. If the classes agree and the slot is zero, the word equals `priority`.
//! - One row per switch queue carrying `PfcQueueState`:
//!   - `+0` controller count `C`
//!   - `+1` ingress-monitor count `I`
//!   - `+2` bitset words per priority `W` (image-wide)
//!   - `+3` absolute offset of the pause bitsets
//!   - `+4` absolute offset of the ingress records
//!   - `+5 ..+5+C` controller node ids, ascending
//!   - the pause bitsets: priority-major, `8 * W` words. Bit `b` of priority `p` is set while
//!     controller `b` asserts pause. A priority is paused while any bit of its words is set.
//!   - `I` ingress records of [`PFC_INGRESS_WORDS`] words, in image order
//!
//! - Each host with egress pause state (`HostPfcState`) uses the same header. Hosts have no
//!   monitors, so `+1` is zero. Word `+4` gives the absolute offset of the host's queue-pair
//!   list `[Q, flow_0 .. flow_{Q-1}]` in generator-position (`FlowId`) order. The list is
//!   followed by eight parked bitsets in class order, each `B = ceil(Q / 64)` words long.
//!   Hosts without queue pairs need no parked bitsets.
//!
//!   The planner maps the generator positions in `pause_parked[c]` to slots. A paused tick
//!   sets bit `s` of class `c` when it parks the pair at `list[1 + s]` with packets left to
//!   send. Feedback or a timeout can restart a pair or leave it finished with its bit still
//!   set. The RESUME that unpauses the class walks only set bits and clears the class's words.
//!   It rechecks each candidate against the same conditions as `expected_pause_parked`, so it
//!   restarts exactly Scalar's set in ascending generator order. Readback also recomputes
//!   `pause_parked` because the device bits can include stale entries.
//!
//! Scalar keeps `paused_by_controller: [BTreeSet<NodeId>; 8]`. A queue's possible controllers are
//! static image data: the downstream LPs with an ingress monitor on the queue's egress link, which
//! validation requires to be the only pause holders. The bitset is therefore an exact, fixed-width
//! encoding of every reachable set.

#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]

use std::collections::BTreeSet;

use crate::{
    FlowGeneratorKind, HostState, LinkId, NodeId, NodeKind, PfcQueueState, SimulationImage,
    SwitchQueueState,
};

pub(crate) const NONE: u64 = u64::MAX;

#[cfg(all(feature = "cuda", feature = "planner-test-hooks"))]
std::thread_local! {
    /// Test-only: whole-fabric PFC-state scans on this thread ([`image_has_pfc`] and
    /// [`pfc_control_lane_producers`]). Per thread, so parallel tests never share it. Its only
    /// reader is the CUDA planner hook, so it exists only in CUDA builds with planner test hooks.
    static PFC_STATE_SCANS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Test-only: counts one whole-fabric PFC-state scan on this thread.
fn count_pfc_state_scan() {
    #[cfg(all(feature = "cuda", feature = "planner-test-hooks"))]
    PFC_STATE_SCANS.with(|scans| scans.set(scans.get() + 1));
}

/// Test-only: returns this thread's PFC-state scan count and resets it to zero.
#[cfg(all(feature = "cuda", feature = "planner-test-hooks"))]
pub(crate) fn take_pfc_state_scans_for_testing() -> usize {
    PFC_STATE_SCANS.with(|scans| scans.replace(0))
}
/// Test-only RESUME counters per LP, in order of RESUMEs scanned, queue pairs examined and
/// parked-bitset words read. The instrumented kernels
/// (`DAYS_RESUME_SCAN_COUNT`, compiled only with `metal-test-hooks` or `cuda-test-hooks`) add to a
/// row of this many words per LP, appended to `scheduler_state` after planning; each host LP
/// writes only its own row, so the counters need no atomics.
#[cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]
pub(crate) const RESUME_SCAN_COUNT_WORDS: usize = 3;

/// Test-only totals for the device RESUME scans in one run, summed over all LPs.
#[cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ResumeScanCounts {
    /// RESUMEs that unpaused a class at a host and scanned for its parked queue pairs.
    pub resumes: u64,
    /// Queue pairs the scans examined (each one restarted or skipped).
    pub pairs_examined: u64,
    /// Parked-bitset words the scans read.
    pub words_read: u64,
}

#[cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]
std::thread_local! {
    /// Test-only: the RESUME-scan counters of this thread's last successful device run.
    static RESUME_SCAN_COUNTS: std::cell::Cell<Option<ResumeScanCounts>> =
        const { std::cell::Cell::new(None) };
}

/// Test-only: sums the per-LP counter rows `words` (`RESUME_SCAN_COUNT_WORDS` per LP) and keeps
/// them as this thread's last run's counts.
#[cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]
pub(crate) fn record_resume_scan_counts(words: &[u64]) {
    let counts = words.as_chunks::<RESUME_SCAN_COUNT_WORDS>().0.iter().fold(
        ResumeScanCounts::default(),
        |sum, [resumes, pairs_examined, words_read]| ResumeScanCounts {
            resumes: sum.resumes + resumes,
            pairs_examined: sum.pairs_examined + pairs_examined,
            words_read: sum.words_read + words_read,
        },
    );
    RESUME_SCAN_COUNTS.set(Some(counts));
}

/// Test-only: the RESUME-scan counters of this thread's last successful Metal or CUDA run, summed
/// over its LPs; clears them.
#[cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]
#[doc(hidden)]
pub fn take_resume_scan_counts_for_testing() -> Option<ResumeScanCounts> {
    RESUME_SCAN_COUNTS.take()
}

pub(crate) const PFC_ROW_HEADER_WORDS: usize = 5;
pub(crate) const PFC_INGRESS_WORDS: usize = 43;
const INGRESS_LINK: usize = 0;
const INGRESS_TARGET: usize = 1;
const INGRESS_DELAY: usize = 2;
const INGRESS_CAPACITY: usize = 3;
const INGRESS_XOFF: usize = 11;
const INGRESS_XON: usize = 19;
const INGRESS_OCCUPANCY: usize = 27;
const INGRESS_ASSERTED: usize = 35;

/// The controllers that may hold pause on an egress link: every switch LP whose PFC ingress
/// monitors control that link, ascending by node id, plus any residual holder in `paused`.
fn link_controllers(
    image: &SimulationImage,
    egress: Option<LinkId>,
    paused: &[BTreeSet<NodeId>; 8],
) -> Vec<NodeId> {
    let mut controllers = BTreeSet::new();
    if let Some(egress) = egress {
        for node in image
            .nodes
            .iter()
            .filter(|node| node.kind == NodeKind::Switch)
        {
            let monitors = image.switch_states[node.state_slot as usize]
                .queues
                .iter()
                .filter_map(|queue| queue.pfc_state())
                .flat_map(|pfc| &pfc.ingresses);
            if monitors
                .into_iter()
                .any(|ingress| ingress.controlled_link == egress)
            {
                controllers.insert(node.id);
            }
        }
    }
    // Validation admits pause state only for declared controllers; keeping any residue here makes
    // the encoding total rather than silently dropping a holder.
    controllers.extend(paused.iter().flatten().copied());
    controllers.into_iter().collect()
}

/// One row of the PFC region: a switch LP's first queue, or a host with egress pause state.
#[derive(Clone, Copy)]
enum PfcRow<'a> {
    Switch(&'a SwitchQueueState),
    Host(&'a HostState),
}

impl PfcRow<'_> {
    fn paused(&self) -> &[BTreeSet<NodeId>; 8] {
        match self {
            Self::Switch(queue) => &queue.pfc_state().expect("a PFC row").paused_by_controller,
            Self::Host(state) => &state.pfc_state().expect("a PFC row").paused_by_controller,
        }
    }

    fn controllers(&self, image: &SimulationImage) -> Vec<NodeId> {
        let egress = match self {
            Self::Switch(queue) => queue.egress_link,
            Self::Host(state) => Some(state.egress_link),
        };
        link_controllers(image, egress, self.paused())
    }

    fn ingress_count(&self) -> usize {
        match self {
            Self::Switch(queue) => queue.pfc_state().map_or(0, |pfc| pfc.ingresses.len()),
            Self::Host(_) => 0,
        }
    }
}

/// The flows of a host's queue-pair generators: RoCE pairs in generator order, followed by any
/// Swift pairs in generator order (matching Scalar's PFC resume order).
fn host_queue_pairs(state: &HostState) -> impl Iterator<Item = u64> + '_ {
    state
        .generators
        .iter()
        .filter(|generator| {
            matches!(
                generator.kind,
                FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_)
            )
        })
        .chain(
            state
                .generators
                .iter()
                .filter(|generator| matches!(generator.kind, FlowGeneratorKind::Swift(_))),
        )
        .map(|generator| generator.flow.0)
}

/// Words of one class's parked bitset in a host row listing `pairs` queue pairs.
pub(crate) const fn parked_bitset_words(pairs: usize) -> usize {
    pairs.div_ceil(64)
}

/// Words of a host row's tail: the queue-pair list `[Q, flow_0 .. flow_{Q-1}]` and the parked
/// bitsets of the eight classes.
const fn host_row_tail_words(pairs: usize) -> usize {
    1 + pairs + 8 * parked_bitset_words(pairs)
}

/// Every PFC row in node order: each switch LP's first queue with PFC state (the only queue a
/// lowered LP owns and the only one the device kernels model) and each host with egress pause
/// state. One pass over the nodes.
fn pfc_rows(image: &SimulationImage) -> impl Iterator<Item = (usize, PfcRow<'_>)> {
    image.nodes.iter().filter_map(|node| {
        let lp = node.id.0 as usize;
        match node.kind {
            NodeKind::Switch => image.switch_states[node.state_slot as usize]
                .queues
                .first()
                .filter(|queue| queue.pfc_state().is_some())
                .map(|queue| (lp, PfcRow::Switch(queue))),
            NodeKind::Host => image
                .host_states
                .get(node.state_slot as usize)
                .filter(|state| state.pfc_state().is_some())
                .map(|state| (lp, PfcRow::Host(state))),
        }
    })
}

/// Whether the image carries any hop-by-hop credit flow-control state or in-flight credit returns.
pub(crate) fn image_has_credit(image: &SimulationImage) -> bool {
    hosts_have_credit(&image.host_states)
        || switches_have_credit(&image.switch_states)
        || packets_return_credit(&image.initial_packets)
}

fn hosts_have_credit(hosts: &[crate::HostState]) -> bool {
    let mut host = 0;
    while host < hosts.len() {
        if hosts[host].credit_state().is_some() {
            return true;
        }
        host += 1;
    }
    false
}

fn switches_have_credit(switches: &[crate::SwitchState]) -> bool {
    let mut switch = 0;
    while switch < switches.len() {
        if queues_have_credit(&switches[switch].queues) {
            return true;
        }
        switch += 1;
    }
    false
}

fn queues_have_credit(queues: &[crate::SwitchQueueState]) -> bool {
    let mut queue = 0;
    while queue < queues.len() {
        if queues[queue].credit_state().is_some() {
            return true;
        }
        queue += 1;
    }
    false
}

fn packets_return_credit(packets: &[crate::PacketDescriptor]) -> bool {
    let mut packet = 0;
    while packet < packets.len() {
        if matches!(packets[packet].kind, crate::PacketKind::CreditReturn(_)) {
            return true;
        }
        packet += 1;
    }
    false
}

/// Whether the image carries any PFC state (switch queues or host egress), which is exactly when
/// the region exists. One pass over the nodes, decided per node.
pub(crate) fn image_has_pfc(image: &SimulationImage) -> bool {
    count_pfc_state_scan();
    pfc_rows(image).next().is_some()
}

/// `(producer, target)` LP pairs of every PFC reverse control lane.
///
/// Control frames travel on these lanes, never on a flow route, so the exchange's inbound-producer
/// sets derived from routes must include them. Empty without PFC state.
pub(crate) fn pfc_control_lane_producers(image: &SimulationImage) -> Vec<(u64, usize)> {
    count_pfc_state_scan();
    image
        .switch_states
        .iter()
        .flat_map(|state| &state.queues)
        .filter_map(|queue| queue.pfc_state())
        .flat_map(|pfc| &pfc.ingresses)
        .filter_map(|ingress| image.channels.get(ingress.control_channel_index as usize))
        .map(|channel| (channel.source.0, channel.target.0 as usize))
        .collect()
}

/// Upper bound on PFC control frames, which are transitions the round bound must cover.
///
/// Every frame is an XOFF emitted by an admission or an XON emitted by a dequeue at an ingress
/// monitor, and every admission or dequeue belongs to one packet at one route hop. So each counted
/// packet contributes at most two frames per hop of its longer route. Zero without PFC state.
pub(crate) fn pfc_frame_transition_bound(image: &SimulationImage, counts: &[usize]) -> usize {
    if !image_has_pfc(image) {
        return 0;
    }
    image
        .flows
        .iter()
        .zip(counts)
        .fold(0_usize, |bound, (flow, count)| {
            bound.saturating_add(
                count
                    .saturating_mul(2)
                    .saturating_mul(flow.route.len().max(flow.reverse_route.len())),
            )
        })
}

/// The PFC class word of a flow: the data class, with the feedback class's difference in bits
/// 8..16 (zero whenever the classes agree).
pub(crate) fn flow_class_word(flow: &crate::FlowDescriptor) -> u64 {
    u64::from(flow.priority) | (u64::from(flow.feedback_priority ^ flow.priority) << 8)
}

/// Words the PFC region occupies: zero exactly when the image carries no PFC state.
pub(crate) fn pfc_region_words(image: &SimulationImage) -> usize {
    if !image_has_pfc(image) {
        return 0;
    }
    let rows = pfc_rows(image)
        .map(|(_, row)| (row, row.controllers(image).len()))
        .collect::<Vec<_>>();
    let bitset_words = rows
        .iter()
        .map(|(_, controllers)| controllers.div_ceil(64))
        .max()
        .unwrap_or(0)
        .max(1);
    rows.iter().fold(
        image.nodes.len().saturating_add(image.flows.len()),
        |total, (row, controllers)| {
            let tail = match row {
                PfcRow::Switch(_) => row.ingress_count().saturating_mul(PFC_INGRESS_WORDS),
                PfcRow::Host(state) => host_row_tail_words(host_queue_pairs(state).count()),
            };
            total
                .saturating_add(PFC_ROW_HEADER_WORDS)
                .saturating_add(*controllers)
                .saturating_add(8 * bitset_words)
                .saturating_add(tail)
        },
    )
}

/// Appends the PFC region to the scheduler plane and returns its start, or `None` (no words
/// appended) when the image carries no PFC state.
pub(crate) fn append_pfc_region(
    image: &SimulationImage,
    words: &mut Vec<u64>,
) -> Result<Option<usize>, String> {
    if !image_has_pfc(image) {
        return Ok(None);
    }
    let node_count = image.nodes.len();
    let flow_count = image.flows.len();
    let rows = pfc_rows(image)
        .map(|(lp, row)| (lp, row, row.controllers(image)))
        .collect::<Vec<_>>();
    let bitset_words = rows
        .iter()
        .map(|(_, _, controllers)| controllers.len().div_ceil(64))
        .max()
        .unwrap_or(0)
        .max(1);

    let region = words.len();
    words.resize(region + node_count + flow_count, 0);
    words[region..region + node_count].fill(NONE);
    for (index, flow) in image.flows.iter().enumerate() {
        words[region + node_count + index] = flow_class_word(flow);
    }
    for (lp, row, controllers) in rows {
        let start = words.len();
        let bitsets = start + PFC_ROW_HEADER_WORDS + controllers.len();
        let tail = bitsets + 8 * bitset_words;
        let tail_words = match row {
            PfcRow::Switch(_) => row
                .ingress_count()
                .checked_mul(PFC_INGRESS_WORDS)
                .ok_or("PFC ingress region overflows usize")?,
            PfcRow::Host(state) => host_row_tail_words(host_queue_pairs(state).count()),
        };
        let end = tail
            .checked_add(tail_words)
            .ok_or("PFC region overflows usize")?;
        words.resize(end, 0);
        words[region + lp] = start as u64;
        words[start] = controllers.len() as u64;
        words[start + 1] = row.ingress_count() as u64;
        words[start + 2] = bitset_words as u64;
        words[start + 3] = bitsets as u64;
        words[start + 4] = tail as u64;
        for (index, controller) in controllers.iter().enumerate() {
            words[start + PFC_ROW_HEADER_WORDS + index] = controller.0;
        }
        for (priority, holders) in row.paused().iter().enumerate() {
            for holder in holders {
                let bit = controllers
                    .binary_search(holder)
                    .expect("the controllers include every pause holder");
                words[bitsets + priority * bitset_words + bit / 64] |= 1_u64 << (bit % 64);
            }
        }
        match row {
            PfcRow::Switch(queue) => {
                let pfc = queue.pfc_state().expect("a PFC row");
                for (index, ingress) in pfc.ingresses.iter().enumerate() {
                    let base = tail + index * PFC_INGRESS_WORDS;
                    let channel = image
                        .channels
                        .get(ingress.control_channel_index as usize)
                        .ok_or("PFC ingress references an unknown control channel")?;
                    words[base + INGRESS_LINK] = ingress.controlled_link.0;
                    words[base + INGRESS_TARGET] = channel.target.0;
                    words[base + INGRESS_DELAY] = channel.min_delay_ns;
                    for priority in 0..8 {
                        words[base + INGRESS_CAPACITY + priority] =
                            ingress.buffer_capacity_bytes[priority];
                        words[base + INGRESS_XOFF + priority] =
                            ingress.xoff_threshold_bytes[priority];
                        words[base + INGRESS_XON + priority] =
                            ingress.xon_threshold_bytes[priority];
                        words[base + INGRESS_OCCUPANCY + priority] =
                            ingress.occupancy_bytes[priority];
                        words[base + INGRESS_ASSERTED + priority] =
                            u64::from(ingress.pause_asserted[priority]);
                    }
                }
            }
            PfcRow::Host(state) => {
                let pfc = state.pfc_state().expect("a PFC row");
                let pairs = host_queue_pairs(state).count();
                let bitsets = tail + 1 + pairs;
                let bitset_words = parked_bitset_words(pairs);
                // Each class's parked positions, ascending, consumed in step with the generators.
                let mut parked = pfc.pause_parked.each_ref().map(|set| set.iter().peekable());
                let mut slot = 0;
                for (position, generator) in state.generators.iter().enumerate() {
                    if !matches!(
                        generator.kind,
                        FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_)
                    ) {
                        continue;
                    }
                    let flow = generator.flow.0;
                    words[tail + 1 + slot] = flow;
                    let class_word = usize::try_from(flow)
                        .ok()
                        .filter(|flow| *flow < flow_count)
                        .map(|flow| region + node_count + flow)
                        .ok_or("PFC queue pair references an unknown flow")?;
                    words[class_word] |= (slot as u64) << 16;
                    for (class, positions) in parked.iter_mut().enumerate() {
                        if positions.next_if_eq(&&position).is_some() {
                            words[bitsets + class * bitset_words + slot / 64] |=
                                1_u64 << (slot % 64);
                        }
                    }
                    slot += 1;
                }
                for generator in &state.generators {
                    let FlowGeneratorKind::Swift(swift) = generator.kind else {
                        continue;
                    };
                    let flow = generator.flow.0;
                    words[tail + 1 + slot] = flow;
                    let flow_idx = usize::try_from(flow)
                        .ok()
                        .filter(|flow| *flow < flow_count)
                        .ok_or("PFC queue pair references an unknown flow")?;
                    let class_word = region + node_count + flow_idx;
                    words[class_word] |= (slot as u64) << 16;
                    if swift.pause_parked {
                        let class = usize::from(image.flows[flow_idx].priority);
                        words[bitsets + class * bitset_words + slot / 64] |= 1_u64 << (slot % 64);
                    }
                    slot += 1;
                }
                words[tail] = pairs as u64;
                if parked
                    .iter_mut()
                    .any(|positions| positions.peek().is_some())
                {
                    return Err(format!(
                        "host LP {lp} parks a generator position that is not a queue pair"
                    ));
                }
            }
        }
    }
    debug_assert_eq!(words.len() - region, pfc_region_words(image));
    Ok(Some(region))
}

/// Restores a host's egress pause sets from its PFC row.
///
/// The device writes the pause bitsets. Readback checks that the host still has no ingress
/// monitors and that the queue-pair list matches the image. The parked bitsets can contain
/// stale entries, so the caller recomputes `pause_parked` from the restored pause sets and
/// queue-pair states after decoding the generators.
pub(crate) fn restore_host_pfc(
    words: &[u64],
    region: usize,
    lp: usize,
    state: &mut HostState,
) -> Result<(), String> {
    let row_word = words[region + lp];
    if state.pfc_state().is_none() {
        return if row_word == NONE {
            Ok(())
        } else {
            Err(format!(
                "PFC row published for host LP {lp} without pause state"
            ))
        };
    }
    let row = usize::try_from(row_word).map_err(|_| "PFC row offset overflows usize")?;
    let controllers = usize::try_from(words[row]).map_err(|_| "PFC controller count")?;
    let bitset_words = usize::try_from(words[row + 2]).map_err(|_| "PFC bitset width")?;
    let bitsets = usize::try_from(words[row + 3]).map_err(|_| "PFC bitset offset")?;
    let list = usize::try_from(words[row + 4]).map_err(|_| "PFC queue-pair list offset")?;
    let pairs: Vec<u64> = host_queue_pairs(state).collect();
    if words[row + 1] != 0
        || words[list] != pairs.len() as u64
        || words[list + 1..list + 1 + pairs.len()] != pairs[..]
    {
        return Err(format!("PFC row for host LP {lp} changed immutable state"));
    }
    let pfc = state.pfc_state_mut().expect("checked host PFC state above");
    pfc.paused_by_controller = std::array::from_fn(|priority| {
        (0..controllers)
            .filter(|bit| {
                words[bitsets + priority * bitset_words + bit / 64] & (1_u64 << (bit % 64)) != 0
            })
            .map(|bit| NodeId(words[row + PFC_ROW_HEADER_WORDS + bit]))
            .collect()
    });
    Ok(())
}

/// Restores one LP queue's PFC state from the region.
///
/// Pause sets and per-priority occupancy/assertion are device-written. Every other word is image
/// data no transition writes, and is checked rather than trusted.
pub(crate) fn restore_pfc_queue(
    words: &[u64],
    region: usize,
    lp: usize,
    queue: &mut SwitchQueueState,
) -> Result<(), String> {
    let row_word = words[region + lp];
    let Some(pfc) = queue.pfc_state_mut() else {
        return if row_word == NONE {
            Ok(())
        } else {
            Err(format!("PFC row published for LP {lp} without PFC state"))
        };
    };
    let row = usize::try_from(row_word).map_err(|_| "PFC row offset overflows usize")?;
    let controllers = usize::try_from(words[row]).map_err(|_| "PFC controller count")?;
    let bitset_words = usize::try_from(words[row + 2]).map_err(|_| "PFC bitset width")?;
    let bitsets = usize::try_from(words[row + 3]).map_err(|_| "PFC bitset offset")?;
    let ingresses = usize::try_from(words[row + 4]).map_err(|_| "PFC ingress offset")?;
    if words[row + 1] != pfc.ingresses.len() as u64 {
        return Err(format!("PFC row for LP {lp} changed its ingress count"));
    }
    let mut restored = PfcQueueState {
        paused_by_controller: std::array::from_fn(|priority| {
            (0..controllers)
                .filter(|bit| {
                    words[bitsets + priority * bitset_words + bit / 64] & (1_u64 << (bit % 64)) != 0
                })
                .map(|bit| NodeId(words[row + PFC_ROW_HEADER_WORDS + bit]))
                .collect()
        }),
        ingresses: pfc.ingresses.clone(),
    };
    for (index, ingress) in restored.ingresses.iter_mut().enumerate() {
        let base = ingresses + index * PFC_INGRESS_WORDS;
        if words[base + INGRESS_LINK] != ingress.controlled_link.0
            || (0..8).any(|priority| {
                words[base + INGRESS_CAPACITY + priority] != ingress.buffer_capacity_bytes[priority]
                    || words[base + INGRESS_XOFF + priority]
                        != ingress.xoff_threshold_bytes[priority]
                    || words[base + INGRESS_XON + priority] != ingress.xon_threshold_bytes[priority]
            })
        {
            return Err(format!(
                "PFC ingress {index} of LP {lp} changed immutable state"
            ));
        }
        for priority in 0..8 {
            ingress.occupancy_bytes[priority] = words[base + INGRESS_OCCUPANCY + priority];
            ingress.pause_asserted[priority] = match words[base + INGRESS_ASSERTED + priority] {
                0 => false,
                1 => true,
                _ => return Err(format!("PFC ingress {index} of LP {lp} has a non-boolean")),
            };
        }
    }
    *pfc = restored;
    Ok(())
}
