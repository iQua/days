//! Shared Metal and CUDA codec for INT-based HPCC (`executor/src/hpcc.rs`).
//!
//! Both GPU backends share:
//! - The 43-word generator row (`GENERATOR_KIND_HPCC = 5`), keeping `GENERATOR_WORDS` unchanged
//!   and sharing pacer, PSN, parked, armed, and RTO word positions with RoCE so host link-control
//!   resume and collective stage logic remain unified.
//! - The per-flow receiver row (reusing `ROCE_RECEIVER_MARKER = 4` and the RoCE receiver region).
//! - The flat `hpcc_region` appended to `tcp_state` only for images containing HPCC state
//!   (zero words and zero parameter slots on non-HPCC plans).
//!
//! All word indices and constants below are mirrored by `metal_kernels.metal` and
//! `cuda_kernels.cu` and pinned by `device_mechanism::tests::plan_check_word_indices_match_both_kernels`.

#![cfg_attr(
    not(any(
        test,
        feature = "cuda",
        all(feature = "metal", target_vendor = "apple")
    )),
    allow(dead_code)
)]

use crate::hpcc::{
    self, HpccDataHeader, HpccGenerator, HpccHistoryEntry, HpccIntHop, HpccPacketInt,
    HpccSenderHistory,
};
use crate::{
    FlowGeneratorKind, FlowGeneratorState, FlowId, HostState, LinkId, NodeKind, PacketKind,
    PayloadId, SimulationImage, SwitchState,
};

const G_ROCE_NEXT_PSN: usize = 16;
const G_ROCE_SND_UNA: usize = 17;
const G_ROCE_WINDOW_PARKED: usize = 38;
const G_ROCE_PACER_ARMED: usize = 40;
const G_ROCE_RTO_DEADLINE: usize = 41;
const G_ROCE_RTO: usize = 42;

pub(crate) const NONE: u64 = u64::MAX;

/// Generator kind tag for an HPCC queue pair in the shared 43-word generator plane.
pub(crate) const GENERATOR_KIND_HPCC: u64 = 5;

/// Device packet kind codes for HPCC (matching `partition/codec.rs`).
pub(crate) const HPCC_DATA_PACKET: u64 = 13;
pub(crate) const HPCC_ACK_PACKET: u64 = 14;
pub(crate) const HPCC_NACK_PACKET: u64 = 15;
pub(crate) const HPCC_PACING_TIMER_PACKET: u64 = 16;

// Common pacer slots shared with Rate / DCQCN / RoCE (`device_mechanism.rs`).
const G_RATE_FIRST: usize = 12;
const G_RATE_INTERVAL: usize = 13;
const G_RATE_PACKET_SIZE: usize = 14;
const G_RATE_TOTAL: usize = 15;
const G_RATE_CREDIT_LOW: usize = 18;
const G_RATE_CREDIT_HIGH: usize = 19;

// HPCC-specific words inside the 43-word generator row.
pub(crate) const G_HPCC_BASE_RTT: usize = 20;
pub(crate) const G_HPCC_AI_BYTES: usize = 21;
pub(crate) const G_HPCC_MIN_RATE: usize = 22;
pub(crate) const G_HPCC_MAX_RATE: usize = 23;
pub(crate) const G_HPCC_INT_PER_HOP: usize = 24;
pub(crate) const G_HPCC_TARGET_MAX_STAGE: usize = 25;
pub(crate) const G_HPCC_INT_WIRE: usize = 26;
pub(crate) const G_HPCC_WINDOW: usize = 27;
pub(crate) const G_HPCC_REF_WINDOW: usize = 28;
pub(crate) const G_HPCC_CURRENT_RATE: usize = 29;
pub(crate) const G_HPCC_LAST_UPDATE_SEQ: usize = 30;
pub(crate) const G_HPCC_SMOOTHED_U: usize = 31;
pub(crate) const G_HPCC_INC_STAGE: usize = 32;
pub(crate) const G_HPCC_WINDOW_MIN: usize = 33;
pub(crate) const G_HPCC_WINDOW_MAX: usize = 34;

const HPCC_ZERO_TAIL: [usize; 4] = [35, 36, 37, 39];

// Flat `hpcc_region` layout in `tcp_state` starting at `params[P_HPCC_OFFSET]`.
pub(crate) const HPCC_HEADER_WORDS: usize = 4;
pub(crate) const HPCC_HDR_MAX_HOPS: usize = 0;
pub(crate) const HPCC_HDR_ENTRY_WORDS: usize = 1;
pub(crate) const HPCC_HDR_OUTBOUND_ENTRY_WORDS: usize = 2;
pub(crate) const HPCC_HDR_HIST_DIR: usize = 3;

pub(crate) const HPCC_LP_WORDS: usize = 8;
pub(crate) const HPCC_LP_FLAGS: usize = 0;
pub(crate) const HPCC_LP_TX_BYTES: usize = 1;
pub(crate) const HPCC_LP_LIVE_OFFSET: usize = 2;
pub(crate) const HPCC_LP_LIVE_CAP: usize = 3;
pub(crate) const HPCC_LP_LIVE_COUNT: usize = 4;
pub(crate) const HPCC_LP_OUT_OFFSET: usize = 5;
pub(crate) const HPCC_LP_OUT_CAP: usize = 6;
pub(crate) const HPCC_LP_OUT_COUNT: usize = 7;

pub(crate) const HPCC_LP_FLAG_HAS_STATE: u64 = 1;
pub(crate) const HPCC_LP_FLAG_STAMPS: u64 = 2;

pub(crate) const HPCC_HIST_HEADER_WORDS: usize = 2;
pub(crate) const HPCC_HIST_CAP: usize = 0;
pub(crate) const HPCC_HIST_LEN: usize = 1;
pub(crate) const HPCC_HIST_ENTRY_WORDS: usize = 4;

/// Golden-ratio mixing multiplier for LP-local open-addressed `live_int` tables.
pub(crate) const HPCC_HASH_MUL: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline(always)]
pub(crate) const fn hpcc_hash(payload: u64) -> u64 {
    let x = payload.wrapping_mul(HPCC_HASH_MUL);
    x ^ (x >> 32)
}

/// Metadata word 2 for `HpccData`: application payload bytes in bits `0..32`, retransmission bit
/// in bit `32`.
#[inline(always)]
pub(crate) const fn hpcc_data_meta2(header: HpccDataHeader) -> u64 {
    (header.payload_bytes as u64) | ((header.retransmission as u64) << 32)
}

/// Decode `HpccDataHeader` from `[PK_META_0, PK_META_1, PK_META_2]`, rejecting unknown high bits.
#[inline(always)]
pub(crate) const fn hpcc_data_header_of_words(metadata: &[u64]) -> Option<HpccDataHeader> {
    if metadata[2] >> 33 != 0 {
        return None;
    }
    Some(HpccDataHeader {
        psn: metadata[0],
        sent_time_ns: metadata[1],
        payload_bytes: metadata[2] as u32,
        retransmission: metadata[2] >> 32 != 0,
    })
}

/// Whether the image carries any HPCC state, generator, switch INT queue, or packet.
pub(crate) fn image_has_hpcc(image: &SimulationImage) -> bool {
    image.host_states.iter().any(|host| {
        host.hpcc_state().is_some()
            || host
                .generators
                .iter()
                .any(|generator| matches!(generator.kind, FlowGeneratorKind::Hpcc(_)))
    }) || image.switch_states.iter().any(|switch| {
        switch
            .queues
            .iter()
            .any(|queue| queue.int_state().is_some())
    }) || image.initial_packets.iter().any(|packet| {
        matches!(
            packet.kind,
            PacketKind::HpccData(_)
                | PacketKind::HpccAck(_)
                | PacketKind::HpccNack(_)
                | PacketKind::HpccPacingTimer
        )
    })
}

/// Encode one `HpccGenerator` into its 43-word device generator row.
pub(crate) fn encode_hpcc_generator(hpcc: &HpccGenerator, row: &mut [u64]) {
    let pacer = hpcc.pacer;
    let config = hpcc.config;
    row[11] = GENERATOR_KIND_HPCC;
    row[G_RATE_FIRST] = pacer.first_pacing_time_ns;
    row[G_RATE_INTERVAL] = pacer.pacing_interval_ns;
    row[G_RATE_PACKET_SIZE] = pacer.mtu_bytes;
    row[G_RATE_TOTAL] = pacer.total_bytes;
    row[G_ROCE_NEXT_PSN] = hpcc.next_psn;
    row[G_ROCE_SND_UNA] = hpcc.snd_una;
    row[G_RATE_CREDIT_LOW] = pacer.credit_quanta as u64;
    row[G_RATE_CREDIT_HIGH] = (pacer.credit_quanta >> 64) as u64;
    row[G_HPCC_BASE_RTT] = config.base_rtt_ns;
    row[G_HPCC_AI_BYTES] = config.ai_bytes;
    row[G_HPCC_MIN_RATE] = config.min_rate_bps;
    row[G_HPCC_MAX_RATE] = config.max_rate_bps;
    row[G_HPCC_INT_PER_HOP] = config.int_bytes_per_hop;
    row[G_HPCC_TARGET_MAX_STAGE] =
        u64::from(config.target_ppm) | (u64::from(config.max_stage) << 32);
    row[G_HPCC_INT_WIRE] = hpcc.int_wire_bytes;
    row[G_HPCC_WINDOW] = hpcc.window_bytes;
    row[G_HPCC_REF_WINDOW] = hpcc.reference_window_bytes;
    row[G_HPCC_CURRENT_RATE] = hpcc.current_rate_bps;
    row[G_HPCC_LAST_UPDATE_SEQ] = hpcc.last_update_seq;
    row[G_HPCC_SMOOTHED_U] = hpcc.smoothed_u_q32;
    row[G_HPCC_INC_STAGE] = u64::from(hpcc.inc_stage);
    row[G_HPCC_WINDOW_MIN] = hpcc::window_min(config);
    row[G_HPCC_WINDOW_MAX] = hpcc::window_max(config);
    for word in HPCC_ZERO_TAIL {
        row[word] = 0;
    }
    row[G_ROCE_WINDOW_PARKED] = u64::from(hpcc.window_parked);
    row[G_ROCE_PACER_ARMED] = u64::from(hpcc.pacer_armed);
    row[G_ROCE_RTO_DEADLINE] = hpcc.rto_deadline_ns;
    row[G_ROCE_RTO] = hpcc.rto_ns;
}

fn flag_word(word: u64) -> Result<bool, &'static str> {
    match word {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err("HPCC generator row carries a non-boolean flag"),
    }
}

/// Restore one `HpccGenerator`'s mutable words from its 43-word device row after verifying all
/// immutable configuration words and reserved zero slots.
pub(crate) fn decode_hpcc_generator(
    row: &[u64],
    hpcc: &mut HpccGenerator,
) -> Result<(), &'static str> {
    let mut expected = [0_u64; 43];
    encode_hpcc_generator(hpcc, &mut expected);
    // An HPCC pair is always windowed (so feedback past the pacing floor or a stage release may
    // move `G_RATE_FIRST`).
    let immutable = [
        G_RATE_INTERVAL,
        G_RATE_PACKET_SIZE,
        G_RATE_TOTAL,
        G_HPCC_BASE_RTT,
        G_HPCC_AI_BYTES,
        G_HPCC_MIN_RATE,
        G_HPCC_MAX_RATE,
        G_HPCC_INT_PER_HOP,
        G_HPCC_TARGET_MAX_STAGE,
        G_HPCC_INT_WIRE,
        G_HPCC_WINDOW_MIN,
        G_HPCC_WINDOW_MAX,
        G_ROCE_RTO,
    ];
    if row[11] != GENERATOR_KIND_HPCC
        || row[6] != hpcc.pacing_timer_payload.0
        || immutable
            .iter()
            .chain(&HPCC_ZERO_TAIL)
            .any(|&word| row[word] != expected[word])
    {
        return Err("HPCC generator row changed immutable configuration");
    }
    let inc_stage = u32::try_from(row[G_HPCC_INC_STAGE])
        .map_err(|_| "HPCC generator row inc_stage exceeds u32")?;
    if inc_stage > hpcc.config.max_stage {
        return Err("HPCC generator row inc_stage exceeds max_stage");
    }
    let w_min = hpcc::window_min(hpcc.config);
    let w_max = hpcc::window_max(hpcc.config);
    let window_bytes = row[G_HPCC_WINDOW];
    let reference_window_bytes = row[G_HPCC_REF_WINDOW];
    let current_rate_bps = row[G_HPCC_CURRENT_RATE];
    if window_bytes < w_min
        || window_bytes > w_max
        || reference_window_bytes < w_min
        || reference_window_bytes > w_max
        || current_rate_bps != hpcc::rate_from_window(hpcc.config, window_bytes)
    {
        return Err("HPCC generator row violated window/rate invariant");
    }
    hpcc.pacer.first_pacing_time_ns = row[G_RATE_FIRST];
    hpcc.next_psn = row[G_ROCE_NEXT_PSN];
    hpcc.snd_una = row[G_ROCE_SND_UNA];
    hpcc.pacer.credit_quanta =
        u128::from(row[G_RATE_CREDIT_LOW]) | (u128::from(row[G_RATE_CREDIT_HIGH]) << 64);
    hpcc.window_bytes = window_bytes;
    hpcc.reference_window_bytes = reference_window_bytes;
    hpcc.current_rate_bps = current_rate_bps;
    hpcc.last_update_seq = row[G_HPCC_LAST_UPDATE_SEQ];
    hpcc.smoothed_u_q32 = row[G_HPCC_SMOOTHED_U];
    hpcc.inc_stage = inc_stage;
    hpcc.window_parked = flag_word(row[G_ROCE_WINDOW_PARKED])?;
    hpcc.pacer_armed = flag_word(row[G_ROCE_PACER_ARMED])?;
    hpcc.rto_deadline_ns = row[G_ROCE_RTO_DEADLINE];
    Ok(())
}

/// Estimate HPCC data packets for event/queue arenas (matching `roce_data_packet_estimate`).
pub(crate) fn hpcc_data_packet_estimate(
    image: &SimulationImage,
    generator: &FlowGeneratorState,
    hpcc: HpccGenerator,
) -> usize {
    let mtu = hpcc.pacer.mtu_bytes.max(1);
    let fresh = (hpcc
        .pacer
        .total_bytes
        .saturating_sub(generator.bytes_emitted))
    .div_ceil(mtu);
    let resend = (generator.bytes_emitted.saturating_sub(hpcc.snd_una)).div_ceil(mtu);
    let ticks = crate::validate::hpcc_grid_ticks(image.stop_time_ns, generator, &hpcc);
    usize::try_from((u128::from(fresh) + u128::from(resend) + 1).min(ticks)).unwrap_or(usize::MAX)
}

/// Outward-safe transition bound for one HPCC queue pair (matching `roce_transition_bound`).
pub(crate) fn hpcc_transition_bound(
    image: &SimulationImage,
    generator: &FlowGeneratorState,
    hpcc: HpccGenerator,
) -> usize {
    let stop = image.stop_time_ns;
    let Ok(pacing) = u64::try_from(crate::validate::hpcc_grid_ticks(
        image.stop_time_ns,
        generator,
        &hpcc,
    )) else {
        return usize::MAX;
    };
    let restarts = pacing;
    let timeouts = crate::validate::ticks_from(0, stop, hpcc.rto_ns);
    let hops = image
        .flows
        .get(generator.flow.0 as usize)
        .map_or(0, |flow| {
            flow.route.len().max(flow.reverse_route.len()) as u64
        });
    let packet_transitions = pacing
        .saturating_mul(2)
        .saturating_mul(1_u64.saturating_add(hops.saturating_mul(3)));
    usize::try_from(
        u128::from(pacing) + u128::from(restarts) + timeouts + u128::from(packet_transitions),
    )
    .unwrap_or(usize::MAX)
}

/// Planned sizes of the flat `hpcc_region` appended to `tcp_state`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct HpccRegionPlan {
    pub(crate) max_hops: usize,
    pub(crate) entry_words: usize,
    pub(crate) outbound_entry_words: usize,
    pub(crate) live_caps: Vec<usize>,
    pub(crate) out_caps: Vec<usize>,
    pub(crate) total_words: usize,
}

fn flow_hpcc_hops(image: &SimulationImage) -> Vec<Option<usize>> {
    let mut hops = vec![None; image.flows.len()];
    for state in &image.host_states {
        for generator in &state.generators {
            if matches!(generator.kind, FlowGeneratorKind::Hpcc(_)) {
                let flow_idx = generator.flow.0 as usize;
                if let Some(flow) = image.flows.get(flow_idx) {
                    hops[flow_idx] = Some(flow.route.len().saturating_sub(1));
                }
            }
        }
    }
    hops
}

/// Compute exact word sizes for the `hpcc_region`, or `None` when the image uses no HPCC.
///
/// Each participating LP's `live_int` table capacity is a power of two strictly exceeding twice
/// the upper bound on simultaneously resident packets at that LP (`queue + in_service + fel +
/// inbound`), guaranteeing load factor `<= 0.5` and zero overflow before an existing arena faults.
/// Each transmitting LP's `outbound_int` buffer covers the maximum remote packets it can emit in
/// one round (`sum(outbound channel caps)` in streams mode, `remote_caps[lp]` in heap mode).
pub(crate) fn plan_hpcc_region(
    image: &SimulationImage,
    queue_caps: &[usize],
    fel_caps: &[usize],
    channel_caps: &[usize],
    remote_caps: &[usize],
    streams_enabled: bool,
) -> Result<Option<HpccRegionPlan>, &'static str> {
    if !image_has_hpcc(image) {
        return Ok(None);
    }
    let node_count = image.nodes.len();
    let flow_count = image.flows.len();
    let hpcc_hops = flow_hpcc_hops(image);

    let mut max_hops: usize = 1;
    for hops in hpcc_hops.iter().flatten() {
        max_hops = max_hops.max(*hops);
    }
    for host in &image.host_states {
        if let Some(hpcc) = host.hpcc_state() {
            for rec in &hpcc.live_int {
                max_hops = max_hops.max(rec.hops.len());
            }
            for hist in &hpcc.histories {
                max_hops = max_hops.max(hist.entries.len());
            }
        }
    }
    for sw in &image.switch_states {
        if let Some(int) = sw.queues.first().and_then(|q| q.int_state()) {
            for rec in &int.live_int {
                max_hops = max_hops.max(rec.hops.len());
            }
        }
    }

    let entry_words = max_hops
        .checked_mul(3)
        .and_then(|w| w.checked_add(2))
        .ok_or("HPCC live_int entry words overflow usize")?;
    let outbound_entry_words = entry_words
        .checked_add(1)
        .ok_or("HPCC outbound_int entry words overflow usize")?;

    let mut inbound_channel_sum = vec![0_usize; node_count];
    let mut outbound_channel_sum = vec![0_usize; node_count];
    if streams_enabled {
        for (ch_idx, channel) in image.channels.iter().enumerate() {
            let cap = channel_caps.get(ch_idx).copied().unwrap_or(0);
            let src = channel.source.0 as usize;
            let dst = channel.target.0 as usize;
            if src < node_count {
                outbound_channel_sum[src] = outbound_channel_sum[src].saturating_add(cap);
            }
            if dst < node_count {
                inbound_channel_sum[dst] = inbound_channel_sum[dst].saturating_add(cap);
            }
        }
    } else {
        // In heap mode, any inbound producer's staging buffer can deliver to `dst` in one round.
        let mut inbound_remote = vec![0_usize; node_count];
        for channel in &image.channels {
            let src = channel.source.0 as usize;
            let dst = channel.target.0 as usize;
            if src < node_count && dst < node_count {
                let cap = remote_caps.get(src).copied().unwrap_or(0);
                inbound_remote[dst] = inbound_remote[dst].saturating_add(cap);
            }
        }
        inbound_channel_sum = inbound_remote;
        for (lp, slot) in outbound_channel_sum.iter_mut().enumerate().take(node_count) {
            *slot = remote_caps.get(lp).copied().unwrap_or(0);
        }
    }

    let mut live_caps = vec![0_usize; node_count];
    let mut out_caps = vec![0_usize; node_count];
    for node in &image.nodes {
        let lp = node.id.0 as usize;
        let (has_state, can_send_int, initial_live) = match node.kind {
            NodeKind::Host => {
                let host = &image.host_states[node.state_slot as usize];
                match host.hpcc_state() {
                    Some(hpcc) => {
                        let sends = host.roce_receivers.is_some() || !hpcc.live_int.is_empty();
                        (true, sends, hpcc.live_int.len())
                    }
                    None => (false, false, 0),
                }
            }
            NodeKind::Switch => {
                let sw = &image.switch_states[node.state_slot as usize];
                match sw.queues.first().and_then(|q| q.int_state()) {
                    Some(int) => (true, true, int.live_int.len()),
                    None => (false, false, 0),
                }
            }
        };
        if !has_state {
            continue;
        }
        let q_cap = queue_caps.get(lp).copied().unwrap_or(0);
        let fel_cap = fel_caps.get(lp).copied().unwrap_or(0);
        let in_cap = inbound_channel_sum[lp];
        let live_bound = q_cap
            .saturating_add(1)
            .saturating_add(fel_cap)
            .saturating_add(in_cap)
            .saturating_add(initial_live);
        let needed = live_bound
            .checked_mul(2)
            .and_then(|n| n.checked_add(4))
            .ok_or("HPCC live_int capacity overflows usize")?;
        live_caps[lp] = needed
            .checked_next_power_of_two()
            .ok_or("HPCC live_int power-of-two capacity overflows usize")?
            .max(8);
        if can_send_int {
            out_caps[lp] = outbound_channel_sum[lp].max(1);
        }
    }

    let mut total_words = HPCC_HEADER_WORDS;
    total_words = total_words
        .checked_add(
            node_count
                .checked_mul(HPCC_LP_WORDS)
                .ok_or("HPCC LP table overflows usize")?,
        )
        .ok_or("HPCC region overflows usize")?;
    total_words = total_words
        .checked_add(flow_count)
        .ok_or("HPCC history directory overflows usize")?;
    for hops in hpcc_hops.iter().flatten() {
        let rec_words = hops
            .checked_mul(HPCC_HIST_ENTRY_WORDS)
            .and_then(|w| w.checked_add(HPCC_HIST_HEADER_WORDS))
            .ok_or("HPCC history record overflows usize")?;
        total_words = total_words
            .checked_add(rec_words)
            .ok_or("HPCC history region overflows usize")?;
    }
    for lp in 0..node_count {
        let live_words = live_caps[lp]
            .checked_mul(entry_words)
            .ok_or("HPCC live_int table overflows usize")?;
        let out_words = out_caps[lp]
            .checked_mul(outbound_entry_words)
            .ok_or("HPCC outbound_int buffer overflows usize")?;
        total_words = total_words
            .checked_add(live_words)
            .and_then(|w| w.checked_add(out_words))
            .ok_or("HPCC region total words overflow usize")?;
    }

    Ok(Some(HpccRegionPlan {
        max_hops,
        entry_words,
        outbound_entry_words,
        live_caps,
        out_caps,
        total_words,
    }))
}

/// Insert one initial `HpccPacketInt` into a host-constructed open-addressed `live_int` table
/// using the exact probing order the GPU kernels use.
fn insert_initial_live_int(
    table: &mut [u64],
    cap: usize,
    entry_words: usize,
    max_hops: usize,
    rec: &HpccPacketInt,
) -> Result<(), &'static str> {
    if rec.payload.0 == NONE {
        return Err("HPCC live_int payload id u64::MAX is reserved");
    }
    if rec.hops.is_empty() || rec.hops.len() > max_hops {
        return Err("HPCC live_int hop length outside 1..=max_hops");
    }
    let mask = cap - 1;
    let mut slot = (hpcc_hash(rec.payload.0) as usize) & mask;
    for _ in 0..cap {
        let base = slot * entry_words;
        if table[base] == NONE {
            table[base] = rec.payload.0;
            table[base + 1] = rec.hops.len() as u64;
            for (h, hop) in rec.hops.iter().enumerate() {
                let w = base + 2 + h * 3;
                table[w] = hop.qlen_bytes;
                table[w + 1] = hop.ts_ns;
                table[w + 2] = hop.tx_bytes;
            }
            return Ok(());
        }
        if table[base] == rec.payload.0 {
            return Err("duplicate PayloadId in initial HPCC live_int");
        }
        slot = (slot + 1) & mask;
    }
    Err("initial HPCC live_int table filled")
}

/// Append the encoded `hpcc_region` to `tcp_state` and return its absolute start offset.
pub(crate) fn append_hpcc_region(
    plan: &HpccRegionPlan,
    image: &SimulationImage,
    tcp_state: &mut Vec<u64>,
) -> Result<usize, &'static str> {
    let start = tcp_state.len();
    let node_count = image.nodes.len();
    let flow_count = image.flows.len();
    let hpcc_hops = flow_hpcc_hops(image);

    tcp_state.resize(start + plan.total_words, 0);
    let lp_table_offset = start + HPCC_HEADER_WORDS;
    let hist_dir_offset = lp_table_offset + node_count * HPCC_LP_WORDS;

    tcp_state[start + HPCC_HDR_MAX_HOPS] = plan.max_hops as u64;
    tcp_state[start + HPCC_HDR_ENTRY_WORDS] = plan.entry_words as u64;
    tcp_state[start + HPCC_HDR_OUTBOUND_ENTRY_WORDS] = plan.outbound_entry_words as u64;
    tcp_state[start + HPCC_HDR_HIST_DIR] = hist_dir_offset as u64;

    let mut cursor = hist_dir_offset + flow_count;
    // Build a quick flow -> initial history slice map from participating hosts.
    let mut flow_histories: Vec<Option<&[HpccHistoryEntry]>> = vec![None; flow_count];
    for host in &image.host_states {
        if let Some(hpcc) = host.hpcc_state() {
            for hist in &hpcc.histories {
                let idx = hist.flow.0 as usize;
                if idx < flow_count {
                    flow_histories[idx] = Some(hist.entries.as_slice());
                }
            }
        }
    }

    for flow_idx in 0..flow_count {
        if let Some(hops) = hpcc_hops[flow_idx] {
            tcp_state[hist_dir_offset + flow_idx] = cursor as u64;
            tcp_state[cursor + HPCC_HIST_CAP] = hops as u64;
            let entries = flow_histories[flow_idx].unwrap_or(&[]);
            if !entries.is_empty() && entries.len() != hops {
                return Err("HPCC initial history length disagrees with forward route hops");
            }
            tcp_state[cursor + HPCC_HIST_LEN] = entries.len() as u64;
            for (h, entry) in entries.iter().enumerate() {
                let w = cursor + HPCC_HIST_HEADER_WORDS + h * HPCC_HIST_ENTRY_WORDS;
                tcp_state[w] = entry.link_id.0;
                tcp_state[w + 1] = entry.hop.qlen_bytes;
                tcp_state[w + 2] = entry.hop.ts_ns;
                tcp_state[w + 3] = entry.hop.tx_bytes;
            }
            cursor += HPCC_HIST_HEADER_WORDS + hops * HPCC_HIST_ENTRY_WORDS;
        } else {
            tcp_state[hist_dir_offset + flow_idx] = NONE;
        }
    }

    // Encode each LP's row, `live_int` hash table, and `outbound_int` staging buffer.
    for node in &image.nodes {
        let lp = node.id.0 as usize;
        let row = lp_table_offset + lp * HPCC_LP_WORDS;
        let (flags, tx_bytes, initial_live): (u64, u64, &[HpccPacketInt]) = match node.kind {
            NodeKind::Host => {
                let host = &image.host_states[node.state_slot as usize];
                match host.hpcc_state() {
                    Some(hpcc) => (HPCC_LP_FLAG_HAS_STATE, 0, hpcc.live_int.as_slice()),
                    None => (0, 0, &[]),
                }
            }
            NodeKind::Switch => {
                let sw = &image.switch_states[node.state_slot as usize];
                match sw.queues.first().and_then(|q| q.int_state()) {
                    Some(int) => {
                        let f = HPCC_LP_FLAG_HAS_STATE
                            | if int.stamps { HPCC_LP_FLAG_STAMPS } else { 0 };
                        (f, int.tx_bytes, int.live_int.as_slice())
                    }
                    None => (0, 0, &[]),
                }
            }
        };
        tcp_state[row + HPCC_LP_FLAGS] = flags;
        tcp_state[row + HPCC_LP_TX_BYTES] = tx_bytes;

        let live_cap = plan.live_caps[lp];
        if live_cap != 0 {
            let live_offset = cursor;
            let live_words = live_cap * plan.entry_words;
            for slot in 0..live_cap {
                tcp_state[live_offset + slot * plan.entry_words] = NONE;
            }
            for rec in initial_live {
                insert_initial_live_int(
                    &mut tcp_state[live_offset..live_offset + live_words],
                    live_cap,
                    plan.entry_words,
                    plan.max_hops,
                    rec,
                )?;
            }
            tcp_state[row + HPCC_LP_LIVE_OFFSET] = live_offset as u64;
            tcp_state[row + HPCC_LP_LIVE_CAP] = live_cap as u64;
            tcp_state[row + HPCC_LP_LIVE_COUNT] = initial_live.len() as u64;
            cursor += live_words;
        }

        let out_cap = plan.out_caps[lp];
        if out_cap != 0 {
            let out_offset = cursor;
            let out_words = out_cap * plan.outbound_entry_words;
            tcp_state[row + HPCC_LP_OUT_OFFSET] = out_offset as u64;
            tcp_state[row + HPCC_LP_OUT_CAP] = out_cap as u64;
            tcp_state[row + HPCC_LP_OUT_COUNT] = 0;
            cursor += out_words;
        }
    }

    debug_assert_eq!(cursor, start + plan.total_words);
    Ok(start)
}

/// Decode the read-back `hpcc_region` (starting at absolute offset `region_start` in `tcp_state`)
/// back into `host_states` and `switch_states`.
pub(crate) fn decode_hpcc_region(
    region: &[u64],
    region_start: usize,
    image: &SimulationImage,
    host_states: &mut [HostState],
    switch_states: &mut [SwitchState],
) -> Result<(), &'static str> {
    if region.len() < HPCC_HEADER_WORDS {
        return Err("HPCC region is shorter than its header");
    }
    let max_hops =
        usize::try_from(region[HPCC_HDR_MAX_HOPS]).map_err(|_| "HPCC max_hops exceeds usize")?;
    let entry_words = usize::try_from(region[HPCC_HDR_ENTRY_WORDS])
        .map_err(|_| "HPCC entry_words exceeds usize")?;
    let hist_dir_abs = usize::try_from(region[HPCC_HDR_HIST_DIR])
        .map_err(|_| "HPCC hist_dir offset exceeds usize")?;
    if max_hops == 0 || entry_words != 2 + max_hops * 3 {
        return Err("HPCC region header is corrupt");
    }

    let node_count = image.nodes.len();
    let flow_count = image.flows.len();
    let lp_table_rel = HPCC_HEADER_WORDS;
    let hist_dir_rel = hist_dir_abs
        .checked_sub(region_start)
        .ok_or("HPCC hist_dir precedes region start")?;
    if hist_dir_rel != lp_table_rel + node_count * HPCC_LP_WORDS
        || hist_dir_rel + flow_count > region.len()
    {
        return Err("HPCC region directory bounds are corrupt");
    }

    let decode_live_table = |live_offset_abs: u64,
                             live_cap: u64,
                             expected_count: u64|
     -> Result<Vec<HpccPacketInt>, &'static str> {
        let cap = usize::try_from(live_cap).map_err(|_| "HPCC live_cap exceeds usize")?;
        if cap == 0 {
            if expected_count != 0 {
                return Err("HPCC non-zero live_count with zero capacity");
            }
            return Ok(Vec::new());
        }
        let rel = usize::try_from(live_offset_abs)
            .ok()
            .and_then(|abs| abs.checked_sub(region_start))
            .ok_or("HPCC live_offset out of region")?;
        let words = cap
            .checked_mul(entry_words)
            .ok_or("HPCC live table words overflow usize")?;
        let slice = region
            .get(rel..rel + words)
            .ok_or("HPCC live table exceeds region")?;
        let mut records = Vec::with_capacity(expected_count as usize);
        for slot in 0..cap {
            let base = slot * entry_words;
            let payload = slice[base];
            if payload == NONE {
                continue;
            }
            let hop_count =
                usize::try_from(slice[base + 1]).map_err(|_| "HPCC hop_count exceeds usize")?;
            if hop_count == 0 || hop_count > max_hops {
                return Err("HPCC live_int record has invalid hop count");
            }
            let mut hops = Vec::with_capacity(hop_count);
            for h in 0..hop_count {
                let w = base + 2 + h * 3;
                hops.push(HpccIntHop {
                    qlen_bytes: slice[w],
                    ts_ns: slice[w + 1],
                    tx_bytes: slice[w + 2],
                });
            }
            records.push(HpccPacketInt {
                payload: PayloadId(payload),
                hops,
            });
        }
        if records.len() as u64 != expected_count {
            return Err("HPCC live_int occupied count disagrees with live_count");
        }
        records.sort_unstable_by_key(|rec| rec.payload.0);
        if records.windows(2).any(|w| w[0].payload == w[1].payload) {
            return Err("HPCC live_int table contains duplicate PayloadId");
        }
        Ok(records)
    };

    for node in &image.nodes {
        let lp = node.id.0 as usize;
        let row = lp_table_rel + lp * HPCC_LP_WORDS;
        let flags = region[row + HPCC_LP_FLAGS];
        let tx_bytes = region[row + HPCC_LP_TX_BYTES];
        let live_offset = region[row + HPCC_LP_LIVE_OFFSET];
        let live_cap = region[row + HPCC_LP_LIVE_CAP];
        let live_count = region[row + HPCC_LP_LIVE_COUNT];

        match node.kind {
            NodeKind::Host => {
                let host = &mut host_states[node.state_slot as usize];
                let Some(hpcc_state) = host.hpcc_state_mut() else {
                    if flags != 0 {
                        return Err("unexpected HPCC state on non-HPCC host");
                    }
                    continue;
                };
                if flags != HPCC_LP_FLAG_HAS_STATE {
                    return Err("HPCC host LP flags were corrupted");
                }
                hpcc_state.live_int = decode_live_table(live_offset, live_cap, live_count)?;

                // Restore every HPCC flow's history owned by this host, sorted by FlowId.
                let mut flow_ids: Vec<FlowId> = host
                    .generators
                    .iter()
                    .filter(|g| matches!(g.kind, FlowGeneratorKind::Hpcc(_)))
                    .map(|g| g.flow)
                    .collect();
                flow_ids.sort_unstable();
                let mut histories = Vec::with_capacity(flow_ids.len());
                for flow in flow_ids {
                    let flow_idx = flow.0 as usize;
                    let rec_abs = region[hist_dir_rel + flow_idx];
                    if rec_abs == NONE {
                        return Err("missing HPCC sender history record");
                    }
                    let rec_rel = usize::try_from(rec_abs)
                        .ok()
                        .and_then(|abs| abs.checked_sub(region_start))
                        .ok_or("HPCC history offset precedes region start")?;
                    if rec_rel + HPCC_HIST_HEADER_WORDS > region.len() {
                        return Err("HPCC history header exceeds region");
                    }
                    let hist_cap = usize::try_from(region[rec_rel + HPCC_HIST_CAP])
                        .map_err(|_| "HPCC hist_cap exceeds usize")?;
                    let hist_len = usize::try_from(region[rec_rel + HPCC_HIST_LEN])
                        .map_err(|_| "HPCC hist_len exceeds usize")?;
                    if hist_len > hist_cap
                        || rec_rel + HPCC_HIST_HEADER_WORDS + hist_cap * HPCC_HIST_ENTRY_WORDS
                            > region.len()
                    {
                        return Err("HPCC history record bounds are corrupt");
                    }
                    let mut entries = Vec::with_capacity(hist_len);
                    for h in 0..hist_len {
                        let w = rec_rel + HPCC_HIST_HEADER_WORDS + h * HPCC_HIST_ENTRY_WORDS;
                        entries.push(HpccHistoryEntry {
                            link_id: LinkId(region[w]),
                            hop: HpccIntHop {
                                qlen_bytes: region[w + 1],
                                ts_ns: region[w + 2],
                                tx_bytes: region[w + 3],
                            },
                        });
                    }
                    histories.push(HpccSenderHistory { flow, entries });
                }
                let hpcc_state = host.hpcc_state_mut().expect("verified HPCC host");
                hpcc_state.histories = histories;
            }
            NodeKind::Switch => {
                let sw = &mut switch_states[node.state_slot as usize];
                let Some(int) = sw.queues.first_mut().and_then(|q| q.int_state_mut()) else {
                    if flags != 0 {
                        return Err("unexpected HPCC INT state on non-INT switch");
                    }
                    continue;
                };
                let expected_flags =
                    HPCC_LP_FLAG_HAS_STATE | if int.stamps { HPCC_LP_FLAG_STAMPS } else { 0 };
                if flags != expected_flags {
                    return Err("HPCC switch LP flags were corrupted");
                }
                int.tx_bytes = tx_bytes;
                int.live_int = decode_live_table(live_offset, live_cap, live_count)?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RocePacer;
    use crate::hpcc::HpccConfig;

    fn sample_hpcc_generator() -> HpccGenerator {
        let config = HpccConfig {
            base_rtt_ns: 10_000,
            ai_bytes: 1_000,
            min_rate_bps: 1_000_000_000,
            max_rate_bps: 100_000_000_000,
            int_bytes_per_hop: 8,
            target_ppm: 950_000,
            max_stage: 5,
        };
        let state = hpcc::initial_control_state(config);
        HpccGenerator {
            pacer: RocePacer {
                first_pacing_time_ns: 100,
                pacing_interval_ns: 84,
                mtu_bytes: 1_000,
                total_bytes: 20_000,
                credit_quanta: (u128::from(0x1234_5678_u64) << 64) | 0x9abc_def0,
            },
            config,
            pacing_timer_payload: PayloadId(42),
            next_psn: 4_000,
            snd_una: 2_000,
            rto_deadline_ns: 50_000,
            rto_ns: 20_000,
            window_bytes: state.window_bytes,
            reference_window_bytes: state.reference_window_bytes,
            current_rate_bps: state.current_rate_bps,
            last_update_seq: 3_000,
            smoothed_u_q32: 0x0000_0000_c000_0000,
            int_wire_bytes: 16,
            inc_stage: 2,
            pacer_armed: false,
            window_parked: true,
        }
    }

    #[test]
    fn hpcc_generator_row_round_trips_and_rejects_corrupt_words() {
        let original = sample_hpcc_generator();
        let mut row = [0_u64; 43];
        row[6] = original.pacing_timer_payload.0;
        encode_hpcc_generator(&original, &mut row);
        assert_eq!(row[11], GENERATOR_KIND_HPCC);

        let mut decoded = original;
        decoded.next_psn = 0;
        decoded.snd_una = 0;
        decoded.pacer.credit_quanta = 0;
        decoded.window_bytes = hpcc::window_min(original.config);
        decoded.reference_window_bytes = hpcc::window_min(original.config);
        decoded.current_rate_bps = original.config.min_rate_bps;
        decoded.last_update_seq = 0;
        decoded.smoothed_u_q32 = 0;
        decoded.inc_stage = 0;
        decoded.pacer_armed = true;
        decoded.window_parked = false;
        decoded.rto_deadline_ns = 0;
        decode_hpcc_generator(&row, &mut decoded).expect("valid HPCC row must decode");
        assert_eq!(decoded, original);

        // Moving `G_RATE_FIRST` is allowed (window park restart / stage release).
        let mut moved_anchor = row;
        moved_anchor[G_RATE_FIRST] = 777;
        decode_hpcc_generator(&moved_anchor, &mut decoded).expect("re-anchored HPCC row decodes");
        assert_eq!(decoded.pacer.first_pacing_time_ns, 777);

        // Mutating any immutable config word or zero-tail word must fail.
        for word in [
            G_RATE_INTERVAL,
            G_RATE_PACKET_SIZE,
            G_RATE_TOTAL,
            G_HPCC_BASE_RTT,
            G_HPCC_AI_BYTES,
            G_HPCC_MIN_RATE,
            G_HPCC_MAX_RATE,
            G_HPCC_INT_PER_HOP,
            G_HPCC_TARGET_MAX_STAGE,
            G_HPCC_INT_WIRE,
            G_HPCC_WINDOW_MIN,
            G_HPCC_WINDOW_MAX,
            G_ROCE_RTO,
            35,
            39,
        ] {
            let mut mutated = row;
            mutated[word] ^= 1;
            assert!(
                decode_hpcc_generator(&mutated, &mut decoded).is_err(),
                "mutated word {word} must fail"
            );
        }

        // Violating rate_from_window invariant or inc_stage > max_stage must fail.
        let mut bad_rate = row;
        bad_rate[G_HPCC_CURRENT_RATE] -= 1;
        assert!(decode_hpcc_generator(&bad_rate, &mut decoded).is_err());
        let mut bad_stage = row;
        bad_stage[G_HPCC_INC_STAGE] = 6;
        assert!(decode_hpcc_generator(&bad_stage, &mut decoded).is_err());
    }

    #[test]
    fn hpcc_data_header_word2_round_trips() {
        for (payload_bytes, retransmission) in [(1, false), (1_000, true), (u32::MAX, true)] {
            let header = HpccDataHeader {
                psn: 123,
                sent_time_ns: 456,
                payload_bytes,
                retransmission,
            };
            let words = [header.psn, header.sent_time_ns, hpcc_data_meta2(header)];
            assert_eq!(hpcc_data_header_of_words(&words), Some(header));
        }
        assert_eq!(hpcc_data_header_of_words(&[0, 0, 1 << 33]), None);
    }
}
