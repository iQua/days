#!/usr/bin/env bash
# Plant fifty-one errors in Falcon. Each must change the extracted program and fail at the named
# theorem.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Falcon
window=executor/src/falcon_window.rs
cc=executor/src/falcon_cc.rs
falcon=executor/src/falcon.rs
host=executor/src/scalar/host/falcon.rs
check=executor/src/validate/falcon.rs

# An empty reason: not run in batch 41, because two other errors at the same theorem ran. Any error
# of Lean at the named theorem counts.

# The window.
mutate first_leaf_tie "$window" Tree.first_loop_spec \
  'while tree[node] > bound {' 'while tree[node] >= bound {' \
  'scalar_tac failed to prove the goal below.'
mutate second_loss "$window" Window.lose_packet_spec \
  'if count > 1 {' 'if count > 2 {' \
  'scalar_tac failed to prove the goal below.'
# The congestion control.
mutate each_loss_cuts "$cc" Cc.on_repeat_spec \
  'if count == 1 && has_rtt_elapsed' 'if count >= 1 && has_rtt_elapsed' \
  'Application type mismatch'
mutate least_fcwnd "$cc" Cc.on_reply_event_spec \
  'control.min_cwnd_q16 = least_q16;' 'control.min_cwnd_q16 = SWIFT_Q16;' \
  'Type mismatch'
mutate pace_smoothed "$cc" Cc.on_reply_event_spec \
  'pace_ns(fabric.fcwnd_q16, event.rtt_ns)' 'pace_ns(fabric.fcwnd_q16, smoothed_rtt_ns)' \
  'Tactic `rfl` failed'
# What leaves.
mutate repeated_tie "$falcon" Sender.choice_spec \
  'psn < window.base + fcwnd && window.repeated < ncwnd' \
  'psn < window.base + fcwnd && window.repeated <= ncwnd' \
  'Type mismatch'
mutate ack_rate "$falcon" Sender.ack_request_spec \
  '|| (sender.departures + 1) & (' '|| sender.departures & (' \
  'Tactic `rewrite` failed'
mutate repeated_frame "$falcon" Sender.on_frame_spec \
  '        repeated,' '        repeated: !repeated,' \
  'unsolved goals'
# What is found lost.
mutate attempts_tie "$falcon" Lose.used_up_loop_spec \
  'if most <= count {' 'if most < count {' \
  "'change' tactic failed"
mutate overdue_tie "$falcon" Timers.lose_overdue_spec \
  'if wait_ns <= now_ns {' 'if wait_ns < now_ns {' \
  'Type mismatch'
mutate second_probe "$falcon" Timers.probe_due_ns_spec \
  $'        && !sender.probed\n' '' \
  'Tactic `rewrite` failed'
mutate rack_tie "$falcon" Timers.due_ns_spec \
  'if covered <= sender.rack_sent_ns {' 'if covered < sender.rack_sent_ns {' \
  'Type mismatch'
# Replies.
mutate second_word "$falcon" Reply.distance_limit_spec \
  'base + 64 + highest_bit(bitmap[1])' 'base + 63 + highest_bit(bitmap[1])' \
  'omega could not prove the goal'
mutate equal_base "$falcon" Reply.on_reply_spec \
  'if base < sender.window.base {' 'if base <= sender.window.base {' \
  'Type mismatch'
mutate time_at_receiver "$falcon" Reply.on_reply_spec \
  'delay_ns: rtt_ns - ack_meta_time(header.meta),' 'delay_ns: rtt_ns,' \
  'Tactic `rewrite` failed'
mutate count_ignored_reply "$falcon" Reply.on_reply_spec \
  'packets_acked: 0,' 'packets_acked: 1,' \
  ''
mutate lose_completion "$falcon" Reply.on_reply_spec \
  'outcome.completed = true;' 'outcome.completed = false;' \
  'unsolved goals'
mutate plb_on_nack "$falcon" Reply.on_reply_spec \
  'if with_plb && !event.nack {' 'if with_plb && event.nack {' \
  ''
# The receiver.
mutate sender_token "$falcon" Start.new_receiver_spec \
  '        ack_timer_payload,' '        ack_timer_payload: control.pacing_timer_payload,' \
  'Application type mismatch'
mutate start_armed "$falcon" Start.new_receiver_spec \
  'ack_timer_armed: false,' 'ack_timer_armed: true,' \
  'Application type mismatch'
mutate forget_posted_event "$falcon" Arrive.receiver_ack_spec \
  'receiver.ack_due_ns = None;' 'receiver.ack_due_ns = None; receiver.ack_timer_armed = false;' \
  'Application type mismatch'
mutate keep_fired_event "$falcon" Arrive.on_ack_timer_spec \
  'receiver.ack_timer_armed = false;' 'receiver.ack_timer_armed = true;' \
  'unsolved goals'
mutate dirty_drained_slot "$falcon" Pool.drain_one_spec \
  $'pool.ring[head] = SwiftRxReservation {\n        finish_ns: 0,' \
  $'pool.ring[head] = SwiftRxReservation {\n        finish_ns: 1,' \
  'unsolved goals'
mutate drain_tie "$falcon" Pool.drain_before_loop_spec \
  'pool.ring[pool.head as usize].finish_ns < now_ns' \
  'pool.ring[pool.head as usize].finish_ns <= now_ns' \
  'Type mismatch'
mutate one_step "$falcon" Receiver.mark_arrived_spec \
  'if psn == base && !ring_test(&receiver.arrived, base + 1) {' 'if psn == base {' \
  'Tactic `rewrite` failed'
# The word is always 0. With the literal `0`, Lean stops at its step limit instead of giving a message.
mutate own_lost "$falcon" Arrive.receiver_ack_spec \
  'receiver.own as u64,' 'receiver.own as u64 / 2,' \
  'don'\''t know how to synthesize placeholder'
mutate window_tie "$falcon" Arrive.verdict_of_spec \
  'psn >= receiver.base + receiver.config.rx_window as u64' \
  'psn > receiver.base + receiver.config.rx_window as u64' \
  'Type mismatch'
mutate buffer_tie "$falcon" Pool.has_room_spec \
  'if pool.held as u64 >= receiver.config.rx_packets {' \
  'if pool.held as u64 > receiver.config.rx_packets {' \
  'Type mismatch'
# The parameters.
mutate threshold_tie "$falcon" Start.check_config_spec \
  'config.ooo_threshold as u64 >= FALCON_BITMAP_PACKETS' \
  'config.ooo_threshold as u64 > FALCON_BITMAP_PACKETS' \
  'Type mismatch'
# What the host does around a step.
mutate due_in_the_past "$host" Holds.settle_spec \
  'if due_ns < now_ns => Some(now_ns),' 'if due_ns < now_ns => Some(due_ns),' \
  'unsolved goals'
mutate due_at_the_stop "$host" Holds.settle_spec \
  'if due_ns <= stop_ns => Some(due_ns),' 'if due_ns < stop_ns => Some(due_ns),' \
  ''
mutate keep_old_timeout "$host" Holds.settle_spec \
  $'        timers.superseded_ns = handle.timer_ns;\n' '' \
  ''
mutate forget_new_timeout "$host" Holds.settle_spec \
  $'        handle.timer_ns = due_ns;\n' '' \
  'unsolved goals'
mutate unacknowledged_bytes "$host" Holds.settle_spec \
  'generator.feedback.unacknowledged_bytes = outstanding;' 'generator.feedback.unacknowledged_bytes = 0;' \
  ''
mutate tick_keeps_turn "$host" Tick.tick_spec \
  $'    card::release(&mut generator.next_emission, &mut handle.pacer_armed);\n    Some(settle(' '    Some(settle(' \
  'Application type mismatch'
mutate count_repeated_frame "$host" Tick.frame_spec \
  'if !sent.repeated {' 'if sent.repeated {' \
  'Application type mismatch'
mutate turn_from_start "$host" Tick.frame_spec \
  'settle(generator, handle, sender, now_ns, end_ns, stop_ns)' \
  'settle(generator, handle, sender, now_ns, now_ns, stop_ns)' \
  'Tactic `rewrite` failed'
mutate marked_frame "$host" Tick.frame_spec \
  $'ecn_marked: false,\n        kind: PacketKind::FalconData' $'ecn_marked: true,\n        kind: PacketKind::FalconData' \
  ''
mutate stale_timeout "$host" Host.expired_ran \
  'if handle.timer_ns != Some(now_ns) || ' 'if ' \
  'Application type mismatch'
mutate timeout_still_pending "$host" Host.expired_ran \
  $'        handle.timer_ns = None;\n' '' \
  'Application type mismatch'
mutate answer_kind "$host" Answer.packet_spec \
  '(PacketKind::FalconNack(reply.header), None)' '(PacketKind::FalconAck(reply.header), None)' \
  'unsolved goals'
# The call stays, so that `bitmap_back` still finds the function it is about.
mutate answer_without_bitmap "$host" Answer.packet_spec \
  'Some(SackReply::of_bitmap(reply.bitmap)),' '{ let _row = SackReply::of_bitmap(reply.bitmap); None },' \
  'No goals to be solved'
mutate wake_twice "$host" Receive.woken \
  'let ready = idle && !*pending;' 'let ready = idle;' \
  'unsolved goals'
mutate progress_by_size "$host" Receive.receive_ran \
  'advance: after - before,' 'advance: packet.size_bytes,' \
  'Application type mismatch'
mutate ack_timer_not_marked "$host" Receive.ack_timer_ran \
  'receiver.ack_timer_armed = true;' 'receiver.ack_timer_armed = false;' \
  ''
mutate second_ack_timer "$host" Receive.ack_timer_ran \
  'if receiver.ack_timer_armed || due_ns > stop_ns {' 'if due_ns > stop_ns {' \
  'unsolved goals'
mutate ack_timer_at_stop "$host" Receive.ack_timer_ran \
  'time_ns: due_ns,' 'time_ns: stop_ns,' \
  'Application type mismatch'
mutate foreign_ack_timer "$host" Receive.held_ack_ran \
  'if !receiver.ack_timer_armed || receiver.ack_timer_payload != parent.payload {' \
  'if !receiver.ack_timer_armed {' \
  'Type mismatch'
# The last packet can be shorter than the first.
mutate falcon_last_bytes "$host" Host.replied_ran \
  'last_bytes: crate::swift::packet_size(mtu, total, (sender.packets - 1) * mtu),' \
  'last_bytes: crate::swift::packet_size(mtu, total, 0),' 'Application type mismatch'
# What the validator asks of a pair that has sent nothing.
mutate first_walk "$check" First.same_loop \
  'left.len() == right.len()' 'true' \
  'Application type mismatch'
mutate first_departures "$check" First.sender_is_new_ran \
  ' | control.snd_una | sender.departures | ' ' | control.snd_una | ' \
  'Application type mismatch'
mutate first_own "$check" First.receiver_is_new_ran \
  '!(receiver.own || receiver.ack_timer_armed' '!(receiver.ack_timer_armed' \
  'Tactic `cases` failed'
# A stage still waiting for release must have a blocked sender.
mutate falcon_waiting_status "$check" First.waiting_blocked \
  '            || handle.pacer_armed
            || !matches!(generator.next_emission.status, GeneratorStatus::Blocked))' \
  '            || handle.pacer_armed)' 'unsolved goals'
