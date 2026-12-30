//! Shared GPU spray region encoder, decoder, and packet-word codec for Metal and CUDA (R26).
//!
//! Layout inside `tcp_state` starting at `params[P_SPRAY_OFFSET]` (absent on static images):
//! - 20-word header (`SP_SEED..=SP_RESERVED_1`)
//! - `host_switch`, `host_uplink`, `host_downlink` (`host_count` words each)
//! - `link_a`, `link_b`, `link_c`, `link_d` (fabric link tables)
//! - per-flow table (`flow_count * 8` words: immutable key/slots/routed/fb_off + source-LP-owned
//!   `send_ordinal` and epoch cache). A labelled row has tag 2 and no feedback FIFO.
//!   Its two epoch words instead hold the PLB block offset and immutable reverse key.
//! - PLB blocks of six words (multipliers, attempts, acked, congested, rounds, moves)
//! - per-flow feedback blocks (only for routed flows in `Feedback` mode: 4-word header + `3 * E`
//!   words for `blocked_until`, `fifo_prev`, `fifo_next`)
//!
//! Live packet spray choices ride in unused bits `15..47` of `record[PK_KIND]` ONLY in
//! `DAYS_SPRAY` builds, preserving `EVENT_WORDS = 14`, `CHANNEL_EVENT_WORDS = 11`,
//! `GENERATOR_EVENT_WORDS = 10`, and `FLOW_WORDS = 6` with zero shared mutable tables.

#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]

use std::collections::BTreeMap;

use crate::spray::{
    SprayFeedbackState, SprayFlowState, SprayMode, SprayPacketChoice, SprayRunState,
};
use crate::validate::spray::lookup_packet_choice;
use crate::{PayloadId, SimulationImage};

pub(crate) const PK_SPRAY_VALID: u64 = 1_u64 << 15;
pub(crate) const PK_SPRAY_SHIFT: u32 = 16;
pub(crate) const PK_SPRAY_MASK: u64 = 0xFFFF_FFFF_u64 << PK_SPRAY_SHIFT;

pub(crate) const SPRAY_HEADER_WORDS: usize = 20;
pub(crate) const SPRAY_FLOW_WORDS: usize = 8;
pub(crate) const SPRAY_FB_HEADER_WORDS: usize = 4;

const NONE: u64 = u64::MAX;
const SF_PLB: u64 = 2;
const PLB_WORDS: usize = 6;

/// Words appended to `tcp_state` for `SimulationImage::spray` (zero on static images).
pub(crate) fn spray_region_words(image: &SimulationImage) -> Option<usize> {
    let Some(spray) = image.spray.as_deref() else {
        return Some(0);
    };
    let f = &spray.fabric;
    let host_words = f.host_switch.len().checked_mul(3)?;
    let link_words = f
        .link_a
        .len()
        .checked_add(f.link_b.len())?
        .checked_add(f.link_c.len())?
        .checked_add(f.link_d.len())?;
    let flow_words = spray.flows.len().checked_mul(SPRAY_FLOW_WORDS)?;
    let e = spray.config.entropy_count as usize;
    let fb_words = SPRAY_FB_HEADER_WORDS.checked_add(e.checked_mul(3)?)?;
    let extra = spray.flows.iter().try_fold(0usize, |size, sf| {
        size.checked_add(if sf.plb.is_some() {
            PLB_WORDS
        } else if sf.feedback.is_some() {
            fb_words
        } else {
            0
        })
    })?;
    SPRAY_HEADER_WORDS
        .checked_add(host_words)?
        .checked_add(link_words)?
        .checked_add(flow_words)?
        .checked_add(extra)
}

/// Appends the spray region to `tcp_state` and returns its base offset (`None` on static images).
pub(crate) fn append_spray_region(image: &SimulationImage, words: &mut Vec<u64>) -> Option<usize> {
    let spray = image.spray.as_deref()?;
    let base = words.len();
    let cfg = spray.config;
    let f = &spray.fabric;
    words.resize(base + SPRAY_HEADER_WORDS, 0);

    let host_switch_off = words.len();
    words.extend(f.host_switch.iter().map(|&v| u64::from(v)));
    let host_uplink_off = words.len();
    words.extend(f.host_uplink.iter().map(|l| l.0));
    let host_downlink_off = words.len();
    words.extend(f.host_downlink.iter().map(|l| l.0));

    let link_a_off = words.len();
    words.extend(f.link_a.iter().map(|l| l.0));
    let link_b_off = words.len();
    words.extend(f.link_b.iter().map(|l| l.0));
    let link_c_off = words.len();
    words.extend(f.link_c.iter().map(|l| l.0));
    let link_d_off = words.len();
    words.extend(f.link_d.iter().map(|l| l.0));

    let flow_table_off = words.len();
    words.resize(flow_table_off + spray.flows.len() * SPRAY_FLOW_WORDS, 0);
    let fb_table_off = if cfg.mode == SprayMode::Feedback {
        words.len() as u64
    } else {
        NONE
    };

    for (idx, sf) in spray.flows.iter().enumerate() {
        let row = flow_table_off + idx * SPRAY_FLOW_WORDS;
        words[row] = sf.flow_key;
        words[row + 1] = sf.send_ordinal;
        words[row + 2] = u64::from(sf.src_slot);
        words[row + 3] = u64::from(sf.dst_slot);
        words[row + 4] = u64::from(sf.routed());
        if let Some(fb) = sf.feedback.as_ref() {
            let fb_off = words.len();
            words[row + 5] = fb_off as u64;
            words.push(fb.cursor);
            words.push(u64::from(fb.fifo_head));
            words.push(u64::from(fb.fifo_tail));
            words.push(u64::from(fb.fifo_count));
            words.extend_from_slice(&fb.blocked_until);
            words.extend(fb.fifo_prev.iter().map(|&v| u64::from(v)));
            words.extend(fb.fifo_next.iter().map(|&v| u64::from(v)));
        } else {
            words[row + 5] = NONE;
        }
        if let Some(plb) = &sf.plb {
            let (cfg, state) = (plb.config, plb.state);
            words[row + 4] = SF_PLB;
            words[row + 6] = words.len() as u64;
            words[row + 7] = plb.feedback_key;
            words.extend([
                u64::from(cfg.target_multiplier_q16)
                    | u64::from(cfg.congestion_threshold_q16) << 32,
                u64::from(cfg.attempt_threshold),
                u64::from(state.acked),
                u64::from(state.congested),
                u64::from(state.congested_rounds),
                state.moves,
            ]);
        }
    }

    words[base] = image.seed;
    words[base + 1] = cfg.mode as u64;
    words[base + 2] = u64::from(cfg.entropy_count);
    words[base + 3] = u64::from(cfg.saturated_pct);
    words[base + 4] = cfg.hold_ns;
    words[base + 5] = f.kind as u64;
    words[base + 6] = u64::from(f.param_a);
    words[base + 7] = u64::from(f.param_b);
    words[base + 8] = f.host_switch.len() as u64;
    words[base + 9] = host_switch_off as u64;
    words[base + 10] = host_uplink_off as u64;
    words[base + 11] = host_downlink_off as u64;
    words[base + 12] = link_a_off as u64;
    words[base + 13] = link_b_off as u64;
    words[base + 14] = link_c_off as u64;
    words[base + 15] = link_d_off as u64;
    words[base + 16] = flow_table_off as u64;
    words[base + 17] = fb_table_off;
    words[base + 18] = 0;
    words[base + 19] = 0;
    Some(base)
}

/// Encodes any pre-committed spray choice for `payload` into bits `15..47` of `record[PK_KIND]`.
#[inline(always)]
pub(crate) fn encode_spray_bits(image: &SimulationImage, payload: PayloadId) -> u64 {
    let Some(spray) = image.spray.as_deref() else {
        return 0;
    };
    match lookup_packet_choice(&spray.packet_choices, payload) {
        Some(val) => PK_SPRAY_VALID | (u64::from(val) << PK_SPRAY_SHIFT),
        None => 0,
    }
}

/// Extracts a committed spray choice from bits `15..47` of a device `PK_KIND` word.
#[inline(always)]
pub(crate) fn decode_spray_bits(kind_word: u64) -> Option<u32> {
    ((kind_word & PK_SPRAY_VALID) != 0)
        .then_some(((kind_word >> PK_SPRAY_SHIFT) & 0xFFFF_FFFF) as u32)
}

/// The choice in a departure or arrival row of a data packet or reply, from its `PK_KIND` word.
pub(crate) fn observed_choice(
    packet: &crate::PacketDescriptor,
    kind_word: u64,
) -> Option<(PayloadId, u32)> {
    let value = decode_spray_bits(kind_word)?;
    Some((packet.id, value))
}

/// Reads back the updated `SprayRunState` from the device spray region slice (starting at
/// `base_offset` inside `tcp_state`) and the live packet choices collected from live queues,
/// in-service slots, and pending `RemoteArrival` records.
pub(crate) fn decode_spray_region(
    image: &SimulationImage,
    base_offset: usize,
    region: &[u64],
    live_choices: BTreeMap<PayloadId, u32>,
    observed_choices: BTreeMap<PayloadId, u32>,
) -> Option<Box<SprayRunState>> {
    let orig = image.spray.as_deref()?;
    let flow_table_off = (region[16] as usize).checked_sub(base_offset)?;
    let e = orig.config.entropy_count as usize;
    let mut flows = Vec::with_capacity(orig.flows.len());
    for (idx, sf_orig) in orig.flows.iter().enumerate() {
        let row = flow_table_off + idx * SPRAY_FLOW_WORDS;
        let send_ordinal = region[row + 1];
        let fb_abs = region[row + 5];
        let feedback = if fb_abs != NONE {
            let off = (fb_abs as usize).checked_sub(base_offset)?;
            let cursor = region[off];
            let fifo_head = region[off + 1] as u32;
            let fifo_tail = region[off + 2] as u32;
            let fifo_count = region[off + 3] as u32;
            let blocked_until = region[off + 4..off + 4 + e].to_vec();
            let fifo_prev = region[off + 4 + e..off + 4 + 2 * e]
                .iter()
                .map(|&v| v as u32)
                .collect();
            let fifo_next = region[off + 4 + 2 * e..off + 4 + 3 * e]
                .iter()
                .map(|&v| v as u32)
                .collect();
            Some(SprayFeedbackState {
                cursor,
                blocked_until,
                fifo_prev,
                fifo_next,
                fifo_head,
                fifo_tail,
                fifo_count,
            })
        } else {
            None
        };
        let mut plb = sf_orig.plb.clone();
        if let Some(flow) = &mut plb {
            let off = (region[row + 6] as usize).checked_sub(base_offset)?;
            let block = region.get(off..off.checked_add(PLB_WORDS)?)?;
            flow.state = crate::plb::PlbState {
                acked: block[2].try_into().ok()?,
                congested: block[3].try_into().ok()?,
                congested_rounds: block[4].try_into().ok()?,
                moves: block[5],
            };
        }
        flows.push(SprayFlowState {
            flow_key: sf_orig.flow_key,
            send_ordinal,
            src_slot: sf_orig.src_slot,
            dst_slot: sf_orig.dst_slot,
            plb,
            feedback,
        });
    }
    let list = |choices: BTreeMap<PayloadId, u32>| {
        choices
            .into_iter()
            .map(|(payload, value)| SprayPacketChoice { payload, value })
            .collect()
    };
    Some(Box::new(SprayRunState {
        flows,
        packet_choices: list(live_choices),
        observed_choices: list(observed_choices),
    }))
}
