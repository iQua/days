#!/usr/bin/env bash
# Plant twenty-two errors in NSCC and in the host code that calls it. Each must change the extracted program and fail at the named theorem.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Nscc
nscc=executor/src/nscc.rs
pair=executor/src/scalar/selective.rs
stage=executor/src/scalar/stage.rs

# The comparisons at equality.
mutate target_tie "$nscc" Steps.react_refines \
  'if delay_ns >= config.target_ns {' \
  'if delay_ns > config.target_ns {' \
  'Tactic `rewrite` failed'
mutate near_zero_tie "$nscc" Steps.fast_increase_refines \
  'if delay_ns >= NEAR_ZERO_NS {' \
  'if delay_ns > NEAR_ZERO_NS {' \
  'Tactic `rewrite` failed'
mutate decrease_tie "$nscc" Steps.multiplicative_decrease_refines \
  'now_ns.saturating_sub(state.last_dec_ns) > state.base_rtt_ns' \
  'now_ns.saturating_sub(state.last_dec_ns) >= state.base_rtt_ns' \
  'Tactic `rewrite` failed'
mutate adjust_tie "$nscc" Steps.fulfill_due_refines \
  'state.received_bytes > 8 * config.mtu_bytes' \
  'state.received_bytes >= 8 * config.mtu_bytes' \
  'unsolved goals'
# The branch for a high average gives a half.
mutate half "$nscc" Steps.decreased_refines \
  'if 3 * average_ns >= 8 * target_ns {' \
  'if 3 * average_ns >= 7 * target_ns {' \
  'Tactic `rewrite` failed'
# The window has room for a packet at least.
mutate floor "$nscc" Steps.less_refines \
  'cwnd.saturating_sub(bytes).max(config.mtu_bytes)' \
  'cwnd.saturating_sub(bytes)' \
  '`simp` made no progress'
# Quick adapt reads the bytes on their way without the trimmed packet.
mutate nack_order "$nscc" Steps.on_nack_refines \
  $'    // First of all: quick adapt reads it.\n    state.inflight -= bytes as i64;\n    if let Some(rtt_ns) = round_trip_ns {\n        update_base_rtt(config, state, rtt_ns);\n    }\n    update_delay(state, config.base_rtt_ns);\n    state.bytes_ignored += bytes;\n    state.trigger_qa = true;\n    if !quick_adapt(config, state, now_ns, true, true, 0) {\n        state.cwnd = less(config, state.cwnd, bytes);\n    }\n' \
  $'    // First of all: quick adapt reads it.\n    if let Some(rtt_ns) = round_trip_ns {\n        update_base_rtt(config, state, rtt_ns);\n    }\n    update_delay(state, config.base_rtt_ns);\n    state.bytes_ignored += bytes;\n    state.trigger_qa = true;\n    if !quick_adapt(config, state, now_ns, true, true, 0) {\n        state.cwnd = less(config, state.cwnd, bytes);\n    }\n    state.inflight -= bytes as i64;\n' \
  'unsolved goals'
# A retransmission has a round trip only if it is the first one.
mutate which_copy "$nscc" Config.round_trip_refines \
  'Some(count) if count == retransmission as u8' \
  'Some(count) if count <= retransmission as u8' \
  'Tactic `rewrite` failed'
mutate second_copy "$nscc" Config.count_received_refines \
  $'        RoceSelectiveReceiverAction::DuplicateAck\n        | RoceSelectiveReceiverAction::OutOfWindowDrop' \
  $'        RoceSelectiveReceiverAction::DuplicateAck => rcvd_bytes + bytes,\n        RoceSelectiveReceiverAction::OutOfWindowDrop' \
  'Application type mismatch'
# The admission of the largest amount per round trip.
mutate admission "$nscc" Config.admits_refines \
  $'        || config.bdp_bytes as u128 * bytes > most\n' \
  '' \
  '`simp` made no progress'
# The ACK leaves once.
mutate departed "$nscc" Pack.depart_refines \
  '+ (now_ns - on_way_ns) + STAMP_DEPARTED,' \
  '+ (now_ns - on_way_ns),' \
  'unsolved goals'
# Packets that were taken for lost and arrive after all.
mutate add_back "$nscc" Sender.ack_refines \
  'on_unmark(&mut self.state, before.waiting_bytes - waiting);' \
  'on_unmark(&mut self.state, before.waiting_bytes);' \
  'unsolved goals'
# Recount the whole receiver report on every ACK.
mutate ack_total "$nscc" Steps.on_ack_refines \
  'let newly = newly_received(rcvd_units, state.prev_rcvd_units);' \
  'let newly = newly_received(rcvd_units, 0);' \
  'Application type mismatch'
# Count the first packet's size even when the NACK names a short last packet.
mutate nack_full "$nscc" Sender.nack_refines \
  'let bytes = size_of_ord(self.config.mtu_bytes, total_bytes, ord);' \
  'let bytes = self.config.mtu_bytes.min(total_bytes);' \
  'unsolved goals'
# A timeout with new losses also charges the packets that were already waiting.
mutate timeout_all "$nscc" Sender.timeout_refines \
  'waiting.saturating_sub(waiting_before),' \
  'if waiting > waiting_before { waiting } else { 0 },' \
  'unsolved goals'
# The place in the ring has the bits of an older packet.
mutate old_bits "$nscc" Sender.frame_refines \
  $'            let _ = ring_clear(&mut self.resent, ord);\n' \
  '' \
  'unsolved goals'
# Retransmissions wait for the window too.
mutate repairs_wait "$nscc" Sender.need_refines \
  '|| !can_send(&controller.config, &controller.state)' \
  '|| (selective.pending_repair_count == 0 && !can_send(&controller.config, &controller.state))' \
  'unsolved goals'

# The host calls the controller with what the packet says.
mutate host_frame "$pair" Turn.frame_spec \
  'c.frame(ord, emission.bytes, emission.retransmission);' \
  'c.frame(ord, emission.bytes, false);' \
  'Tactic `rewrite` failed'
# The time of an ACK is its arrival.
mutate host_ack "$pair" Reply.ack_spec \
  'c.ack(total, selective, prior, h, now);' \
  'c.ack(total, selective, prior, h, sender.pacer.first_pacing_time_ns);' \
  'Application type mismatch'
# A NACK for a packet that already waits is no second loss.
mutate host_nack "$pair" Reply.nack_spec \
  'if update.scheduled_repair {' \
  'if update.scheduled_repair || header.retransmission {' \
  'Application type mismatch'
# A timeout does not charge the packets that already waited.
mutate host_timeout "$pair" Expiry.timeout_spec \
  'c.timeout(total_bytes, selective, waiting_before);' \
  'c.timeout(total_bytes, selective, 0);' \
  'Application type mismatch'
# The clock of the controller starts with the stage.
mutate host_start "$stage" Release.release_refines \
  'crate::nscc::NsccState::new(&c.config, now);' \
  'crate::nscc::NsccState::new(&c.config, 0);' \
  'Application type mismatch'
