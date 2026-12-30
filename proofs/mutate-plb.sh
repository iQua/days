#!/usr/bin/env bash
# Plant errors in Protective Load Balancing. Each must change the extracted program and fail at
# the named theorem.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Plb
plb=executor/src/plb.rs

# Each comparison at equality.
mutate congestion_tie "$plb" Step.compute_plb_refines \
  $'if event.smoothed_delay_ns as u128 * Q16\n        > event.delay_target_ns' \
  $'if event.smoothed_delay_ns as u128 * Q16\n        >= event.delay_target_ns' \
  'Tactic `rewrite` failed'
mutate round_tie "$plb" Step.compute_plb_refines \
  'if acked * Q16 < event.old_window_q16 as u128 {' \
  'if acked * Q16 <= event.old_window_q16 as u128 {' \
  'Tactic `rewrite` failed'
mutate threshold_tie "$plb" Step.compute_plb_refines \
  'if congested * Q16 < acked * config.congestion_threshold_q16 as u128 {' \
  'if congested * Q16 <= acked * config.congestion_threshold_q16 as u128 {' \
  'Tactic `rewrite` failed'
mutate attempt_tie "$plb" Step.compute_plb_refines \
  'if state.congested_rounds as u64 + 1 >= config.attempt_threshold as u64 {' \
  'if state.congested_rounds as u64 + 1 > config.attempt_threshold as u64 {' \
  'Tactic `rewrite` failed'
# A round without congestion ends the row of congested rounds.
mutate row_kept "$plb" Step.compute_plb_refines \
  'return (next_round(0, state.moves), false);' \
  'return (next_round(state.congested_rounds, state.moves), false);' \
  'unsolved goals'
# A second label in the same word replaces the first.
mutate old_label "$plb" Pack.with_label_bits \
  '(kind_word & !(KIND_HAS_LABEL | KIND_LABEL_MASK))' \
  '(kind_word & !(KIND_HAS_LABEL & KIND_LABEL_MASK))' \
  'unsolved goals'
mutate label_bits "$plb" Label.label_count_ok \
  'pub const LABEL_COUNT: u32 = 1 << 20;' \
  'pub const LABEL_COUNT: u32 = 1 << 16;' \
  'Tactic `rewrite` failed'
# Exchange the host addresses when deriving the feedback key.
mutate feedback_addresses "$plb" Label.feedback_key_refines \
  'flow_key(seed, semantic_seed, DIR_FEEDBACK, dst_host, src_host)' \
  'flow_key(seed, semantic_seed, DIR_FEEDBACK, src_host, dst_host)' \
  'Application type mismatch'
# A source records a move after an acknowledgment.
mutate plb_forget_move executor/src/scalar.rs Source.plb_ack_writes \
  'labelled.state = crate::plb::compute_plb(labelled.config, labelled.state, event).0;' \
  'labelled.state = crate::plb::compute_plb(labelled.config, labelled.state, event).0; labelled.state.moves = 0;' ''
mutate plb_first_label executor/src/scalar.rs Source.injection_label \
  'crate::plb::label_of(self.image.seed, sf.flow_key, labelled.state.moves)' \
  'crate::plb::label_of(self.image.seed, sf.flow_key, 0)' ''
# Store the live label with the newly injected packet.
# Source.injection_label message: to be recorded
mutate plb-undrawn executor/src/scalar.rs Source.injection_label \
  '            runtime.packets.insert(SprayPacketEntry { payload, value });
            return Ok(());' \
  '            let _ = value;
            return Ok(());' ''
# A reply uses its own key at the switches.
mutate feedback_path "$plb" Path.path_of_label_eq \
  '(pair.feedback_key, pair.dst_slot, pair.src_slot)' \
  '(pair.data_key, pair.dst_slot, pair.src_slot)' \
  'Tactic `rfl` failed'
mutate plb_forward_key executor/src/spray.rs Path.labelled_path \
  'feedback_key: labelled.feedback_key,' \
  'feedback_key: self.flow_key,' ''
# A reply needs the reverse endpoints as well as its own key.
# Path.labelled_path message: to be recorded
mutate plb-direction executor/src/spray.rs Path.labelled_path \
  'return crate::plb::path_of_label(fabric, pair, reply, value);' \
  'return crate::plb::path_of_label(fabric, pair, !reply, value);' ''
mutate leaf "$plb" Admit.accept_refines \
  '&& fabric.host_switch[dst_slot] < fabric.param_a' \
  '&& fabric.host_switch[src_slot] < fabric.param_a' \
  'unsolved goals'
