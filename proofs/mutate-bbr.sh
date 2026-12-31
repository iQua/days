#!/usr/bin/env bash
# Plant forty-five errors in BBR. Each must change the extracted program and fail at the named theorem.
# The expected messages are empty until the first run has shown them.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Bbr
bbr=executor/src/bbr.rs
packets=executor/src/bbr/packets.rs
join=executor/src/sack/bbr.rs
host=executor/src/scalar/host/bbr.rs
check=executor/src/validate/bbr.rs

mutate drain_gain "$bbr" Volumes.pacing_gain_spec 'Self::Drain => 50,' 'Self::Drain => 35,' ''
# Exactly 2% is not too much.
mutate loss_tie "$bbr" Volumes.is_inflight_too_high_eq \
  'lost > tx_in_flight / 50' 'lost >= tx_in_flight / 50' ''
mutate loss_share "$bbr" Volumes.inflight_at_loss_spec \
  'mul_div(before.saturating_sub(lost_before), 100, 98)' \
  'mul_div(before.saturating_sub(lost_before), 100, 99)' ''
mutate wait_tag "$bbr" Transitions.pick_probe_wait_spec \
  'hash2(flow.seed, TAG_WAIT, flow.key, self.picks)' \
  'hash2(flow.seed, TAG_ROUNDS, flow.key, self.picks)' ''
mutate beta "$bbr" Loss.handle_inflight_too_high_spec \
  'mul_div(self.target_inflight(flow), 7, 10)' 'mul_div(self.target_inflight(flow), 8, 10)' ''
mutate min_rtt_tie "$bbr" ProbeRtt.update_min_rtt_spec \
  'now > self.min_rtt_stamp + MIN_RTT_FILTER_LEN' \
  'now >= self.min_rtt_stamp + MIN_RTT_FILTER_LEN' ''
# Of two packets of the same instant, the later one gives the sample.
mutate newest "$bbr" Deliver.update_rate_sample_spec \
  'stop > sample.last_acked_id' 'stop < sample.last_acked_id' ''
# The scoreboard says nothing about a packet that was sent again.
mutate lost_twice "$bbr" LossEvents.lose_below_spec \
  'packet.in_flight() && !packet.again()' 'packet.in_flight()' ''
mutate timeout_window "$bbr" LossEvents.on_timeout_spec \
  'flow.cwnd = self.inflight + flow.smss;' 'flow.cwnd = flow.smss;' ''
mutate full_window "$bbr" Calls.note_full_window_whole \
  'self.cwnd_limited = self.delivered + self.inflight;' 'self.cwnd_limited = self.delivered;' ''
# A departure waits for the whole nanosecond.
mutate departure "$bbr" Calls.departure_eq 'self.next_send.div_ceil(TICK)' 'self.next_send / TICK' ''
# A packet that is still in flight is not counted twice.
mutate counted_twice "$bbr" Send.send_spec \
  'if !again || !packet.in_flight() {' 'if !again || !packet.is_delivered() {' ''
mutate late_departure "$bbr" Send.next_send_after_spec \
  'let from = if self.departure() < now {' 'let from = if self.departure() <= now {' ''
mutate first_rate "$bbr" Start.new_spec 'None => (INFINITE, MILLI),' 'None => (INFINITE, SECOND),' ''
# Slots that do not double lose the packets of the window.
mutate slots "$packets" Ring.grow_loop0_spec \
  'const FEWEST_SLOTS: usize = 8;' 'const FEWEST_SLOTS: usize = 6;' ''
mutate copied "$packets" Ring.double_eq 'let mut index = 0;' 'let mut index = 1;' ''
# The sender on the scoreboard of SACK.
mutate rescue_again "$join" Begin.has_next_spec \
  '(board.rescue < una && board' \
  '(board.rescue <= una && board' ''
mutate departure_without_data "$join" Begin.depart_spec \
  'row.state.has_room(&flow_of(sender, row)) && has_next(sender, board)' \
  'row.state.has_room(&flow_of(sender, row))' ''
# The next event would be set again after each step.
mutate same_event_twice "$join" Begin.arm_spec \
  $'            row.armed_ns = due;\n' \
  '' ''
mutate retransmission_keeps_timer "$join" Begin.timer_after_spec \
  'restart || sends(out, 0, sender.highest_ack)' \
  'restart' ''
# An event at another time sends nothing.
mutate early_tick "$join" Begin.on_tick_spec \
  'if departure(sender, board, row) != Some(now_ns) {' \
  'if departure(sender, board, row).is_none() {' ''
mutate due_now "$join" Sent.act_spec \
  'row.state.departure() <= now_ns' \
  'row.state.departure() < now_ns' ''
mutate end_moves_back "$join" Sent.sent_spec \
  'row.end = row.end.max(index + 1);' \
  'row.end = index + 1;' ''
mutate forget_full_window "$join" Act.leave_spec \
  $'    row.state.note_full_window(&flow);\n' \
  '' ''
mutate first_packet_again "$join" Open.begin_spec \
  'note_sent(row, &mut flow, 0, false, now_ns);' \
  'note_sent(row, &mut flow, 0, true, now_ns);' ''
mutate block_below_una "$join" Blocks.ascending_loop_spec \
  'blocks.ranges[index].start.max(una)' \
  'blocks.ranges[index].start' ''
mutate descending "$join" Blocks.insert_loop_spec \
  'range.start < sorted.ranges[place - 1].start' \
  'range.start > sorted.ranges[place - 1].start' ''
mutate last_packet_missing "$join" Reported.deliver_range \
  'stop.div_ceil(flow.smss)' \
  'stop / flow.smss' ''
mutate overlap_twice "$join" Reported.blocks_spec \
  'from = from.max(block.start);' \
  'from = block.start;' ''
mutate lost_by_first_octet "$join" Judge.lost_end_loop_spec \
  'board.is_lost(end * mss, mss)' \
  'board.is_lost(end * mss, 1)' ''
mutate recovery_starts_late "$join" Judge.enter_recovery \
  'board.high_rxt = una;' \
  'board.high_rxt = nxt;' ''
mutate recovery_ends_late "$join" Ack.on_ack_joined \
  'recover <= una {' \
  'recover < una {' ''
mutate window_not_saved "$join" Ack.on_ack_joined \
  $'        row.state.save_cwnd(&flow);\n' \
  '' ''
mutate ack_keeps_timer "$join" Ack.on_ack_joined \
  'timer_after(sender, advanced, out)' \
  'timer_after(sender, false, out)' ''
mutate timeout_sends_new "$join" Expire.on_timeout_joined \
  'board.high_rxt = sender.highest_ack;' \
  'board.high_rxt = sender.next_sequence;' ''
# The step of the host.
mutate expired_timer_stays "$host" Host.expiry_eq \
  $'        Input::Expiry => {\n            sender.active_timer = None;\n' \
  $'        Input::Expiry => {\n' ''
mutate departure_kind "$host" Host.start_eq \
  'kind: EventKind::PacingTimer,' \
  'kind: EventKind::RetransmissionTimeout,' ''
mutate complete_twice "$host" Host.feedback_eq \
  'before < sender.total_bytes && sender.highest_ack' \
  'sender.highest_ack' ''
mutate timer_taken_twice "$host" HostParts.release_spec \
  $'    sender.active_timer = None;\n    match timer {' \
  '    match timer {' ''
mutate count_of_ack "$host" HostParts.read_ack_spec \
  'acknowledged_bytes: row.acknowledged_bytes,' \
  'acknowledged_bytes: header.acknowledgment,' ''
# The first state.
mutate slow_start "$join" First.initial_control_spec \
  'set_phase(&mut control, TcpPhase::CongestionAvoidance);' \
  'set_phase(&mut control, TcpPhase::SlowStart);' ''
mutate first_event "$check" First.fresh_opens \
  $'row.armed_ns == 0\n        && row.first == 0' \
  'row.first == 0' ''
mutate first_records "$check" First.fresh_opens \
  $'        && row.end == 0\n' \
  '' ''
mutate first_rescue "$check" First.fresh_opens \
  $'        && board.rescue == 0\n' \
  '' ''
# An empty scoreboard goes with an empty store of records.
mutate first_slots "$check" First.fresh_opens \
  $'        && row.packets.capacity() == 0\n' \
  '' ''
