//! Protective Load Balancing, PLB (R29).
//!
//! Follows the Falcon Networking Transport Protocol Specification 1.2.0 (8 November 2026), §10.4,
//! as specified in `proofs/Proof/Plb/Spec.lean`. A sender counts, round by round, how many of its
//! acknowledged packets saw a long delay. After enough congested rounds in a row it draws a new
//! flow label. The switches hash the label, so from then on its packets take another path.
//!
//! No type of a transport appears here. After its own controller has handled an acknowledgment, a
//! transport fills an [`AckEvent`] and calls [`compute_plb`].

// Aeneas has no model of `?` on an `Option`, of ranges, or of `ok_or`.
#![allow(clippy::question_mark)]

use crate::spray::{DecodedPath, SprayFabric, decode_path_links, ecmp_rank, flow_key, hash2};

/// One in Q16.16.
const Q16: u128 = 65_536;

/// An IPv6 flow label has 20 bits.
pub const LABEL_COUNT: u32 = 1 << 20;

/// Tag of the hash that draws a label (`"PLB_LABL"`), distinct from the tags of `spray`.
pub const TAG_LABEL: u64 = 0x504c_425f_4c41_424c;

/// Direction word of feedback in [`flow_key`]. That of data is `spray::DIR_FORWARD`.
pub const DIR_FEEDBACK: u64 = 1;

/// The three parameters of PLB (Falcon Table 19).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct PlbConfig {
    /// An acknowledgment is congested if the delay is above this multiple of its target, Q16.16.
    pub target_multiplier_q16: u32,
    /// A round is congested if at least this share of its packets is, Q16.16, at most one.
    pub congestion_threshold_q16: u32,
    /// Congested rounds in a row that move the flow.
    pub attempt_threshold: u32,
}

impl PlbConfig {
    /// 1.01 (the nearest value), 0.5 and 5 rounds, as in the simulator of the authors of Falcon.
    pub const DEFAULT: Self = Self {
        target_multiplier_q16: 66_191,
        congestion_threshold_q16: 32_768,
        attempt_threshold: 5,
    };
}

/// What a sender keeps for PLB (Falcon Table 22).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PlbState {
    /// Acknowledged packets of this round.
    pub acked: u32,
    /// Those of them that saw congestion.
    pub congested: u32,
    /// Congested rounds in a row.
    pub congested_rounds: u32,
    /// How often the flow has moved. It gives the present label ([`label_of`]).
    pub moves: u64,
}

/// Source-owned state for one labelled flow. Topology identifiers can differ from host slots.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlbFlow {
    pub config: PlbConfig,
    pub src_host: u64,
    pub dst_host: u64,
    pub feedback_key: u64,
    pub state: PlbState,
}

/// What PLB reads at one acknowledgment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AckEvent {
    /// Packets that this feedback acknowledges for the first time.
    pub packets_acked: u64,
    /// The smoothed delay, with the sample of this acknowledgment.
    pub smoothed_delay_ns: u64,
    /// The delay target for the window before this acknowledgment.
    pub delay_target_ns: u64,
    /// The window before this acknowledgment in packets, Q16.16: the lesser one if there are two.
    pub old_window_q16: u64,
}

/// What fixes the paths of a flow, apart from its label.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlbPair {
    pub seed: u64,
    /// Key of the data packets, for the label and for the switches ([`SprayFlowState::flow_key`]).
    ///
    /// [`SprayFlowState::flow_key`]: crate::SprayFlowState::flow_key
    pub data_key: u64,
    /// Key of the feedback for the switches ([`feedback_key`]).
    pub feedback_key: u64,
    /// Host slots of the sender and the receiver.
    pub src_slot: u32,
    pub dst_slot: u32,
}

/// Why a flow cannot have PLB.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlbRefusal {
    InvalidConfig,
    /// The transport of the flow has no delay target.
    Transport,
    /// The switches are no fabric of `spray`, or a host is not attached to a leaf.
    Fabric,
}

/// Zero is refused for each parameter, and a threshold above one: with zero every round would be
/// congested or move the flow, above one none would.
pub const fn config_valid(config: PlbConfig) -> bool {
    config.target_multiplier_q16 >= 1
        && config.congestion_threshold_q16 >= 1
        && config.congestion_threshold_q16 as u128 <= Q16
        && config.attempt_threshold >= 1
}

/// Whether a run can be in this state.
pub const fn state_valid(config: PlbConfig, state: PlbState) -> bool {
    state.congested <= state.acked && state.congested_rounds < config.attempt_threshold
}

/// Admission of one flow. `delay_target` says whether its transport compares delays with a target.
pub fn accept(
    config: PlbConfig,
    delay_target: bool,
    fabric: Option<&SprayFabric>,
    src_slot: usize,
    dst_slot: usize,
) -> Result<(), PlbRefusal> {
    if !config_valid(config) {
        return Err(PlbRefusal::InvalidConfig);
    }
    if !delay_target {
        return Err(PlbRefusal::Transport);
    }
    let Some(fabric) = fabric else {
        return Err(PlbRefusal::Fabric);
    };
    if src_slot >= fabric.host_switch.len() || dst_slot >= fabric.host_switch.len() {
        return Err(PlbRefusal::Fabric);
    }
    if fabric.host_switch[src_slot] < fabric.param_a
        && fabric.host_switch[dst_slot] < fabric.param_a
    {
        Ok(())
    } else {
        Err(PlbRefusal::Fabric)
    }
}

/// `ComputePlb` (Falcon §10.4): the state after one acknowledgment, and whether the flow moves.
///
/// The comparisons are multiplied out, so nothing is rounded. The counts of a round that goes on
/// are below the window, so they fit in 32 bits for each window below 2^32 packets.
pub const fn compute_plb(config: PlbConfig, state: PlbState, event: AckEvent) -> (PlbState, bool) {
    let new = event.packets_acked as u128;
    let acked = state.acked as u128 + new;
    // Equality is no congestion.
    let congested = if event.smoothed_delay_ns as u128 * Q16
        > event.delay_target_ns as u128 * config.target_multiplier_q16 as u128
    {
        state.congested as u128 + new
    } else {
        state.congested as u128
    };
    // A window of packets stands for one round trip.
    if acked * Q16 < event.old_window_q16 as u128 {
        let state = PlbState {
            acked: acked as u32,
            congested: congested as u32,
            congested_rounds: state.congested_rounds,
            moves: state.moves,
        };
        return (state, false);
    }
    // At equality the round is congested.
    if congested * Q16 < acked * config.congestion_threshold_q16 as u128 {
        return (next_round(0, state.moves), false);
    }
    // One more round reaches the threshold.
    if state.congested_rounds as u64 + 1 >= config.attempt_threshold as u64 {
        // A move needs a new packet, so there are fewer moves than packets.
        (next_round(0, state.moves.wrapping_add(1)), true)
    } else {
        (next_round(state.congested_rounds + 1, state.moves), false)
    }
}

/// The state at the start of a round.
const fn next_round(congested_rounds: u32, moves: u64) -> PlbState {
    PlbState {
        acked: 0,
        congested: 0,
        congested_rounds,
        moves,
    }
}

/// The label of a flow after `moves` moves: a hash of the seed, the key of its data packets and
/// `moves`. A new label can equal the old one or lead to the same path.
pub const fn label_of(seed: u64, data_key: u64, moves: u64) -> u32 {
    (hash2(seed, TAG_LABEL, data_key, moves) % LABEL_COUNT as u64) as u32
}

/// The key of the feedback of a flow. Source and destination are exchanged in its header.
pub const fn feedback_key(seed: u64, semantic_seed: u64, src_host: u64, dst_host: u64) -> u64 {
    flow_key(seed, semantic_seed, DIR_FEEDBACK, dst_host, src_host)
}

/// The links of a packet with this label. Feedback goes from the receiver to the sender, with the
/// label of the data packet that it answers, and each switch hashes it with the key of feedback.
pub fn path_of_label(
    fabric: &SprayFabric,
    pair: PlbPair,
    feedback: bool,
    label: u32,
) -> Option<DecodedPath> {
    let (key, from, to) = if feedback {
        (pair.feedback_key, pair.dst_slot, pair.src_slot)
    } else {
        (pair.data_key, pair.src_slot, pair.dst_slot)
    };
    let from = from as usize;
    let to = to as usize;
    if from >= fabric.host_switch.len() || to >= fabric.host_switch.len() {
        return None;
    }
    let Some(rank) = ecmp_rank(
        fabric.kind,
        fabric.param_a,
        fabric.param_b,
        pair.seed,
        key,
        fabric.host_switch[from],
        fabric.host_switch[to],
        label,
    ) else {
        return None;
    };
    decode_path_links(fabric, from, to, rank)
}

/// Set in the kind word of a device record that has a label or a path choice.
pub const KIND_HAS_LABEL: u64 = 1 << 15;
/// First of the 32 bits of the label in the kind word.
pub const KIND_LABEL_SHIFT: u32 = 16;
const KIND_LABEL_MASK: u64 = 0xffff_ffff << KIND_LABEL_SHIFT;

/// The kind word with this label. The other bits stay.
pub const fn with_label(kind_word: u64, label: u32) -> u64 {
    (kind_word & !(KIND_HAS_LABEL | KIND_LABEL_MASK))
        | KIND_HAS_LABEL
        | ((label as u64) << KIND_LABEL_SHIFT)
}

/// The label in a kind word.
pub const fn label_in(kind_word: u64) -> Option<u32> {
    if kind_word & KIND_HAS_LABEL == 0 {
        None
    } else {
        Some((kind_word >> KIND_LABEL_SHIFT) as u32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::device_spray::{PK_SPRAY_MASK, PK_SPRAY_VALID, decode_spray_bits};

    /// The kernels find a label where they find the path choice of a sprayed packet.
    #[test]
    fn a_label_is_where_the_kernels_look_for_a_choice() {
        assert_eq!(KIND_HAS_LABEL, PK_SPRAY_VALID);
        assert_eq!(KIND_LABEL_MASK, PK_SPRAY_MASK);
        for label in [0, 1, LABEL_COUNT - 1, u32::MAX] {
            assert_eq!(decode_spray_bits(with_label(16, label)), Some(label));
        }
        assert_eq!(decode_spray_bits(16), None);
    }

    /// Windows come from Swift in the same format.
    #[test]
    fn windows_have_the_format_of_swift() {
        assert_eq!(Q16, u128::from(crate::swift::SWIFT_Q16));
    }
}
