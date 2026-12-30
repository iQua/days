#!/usr/bin/env bash
# Change one shipped TCP expression at a time. Only the named TCP proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:|1:reno|1:cubic|1:control|1:timeout|1:receive|1:ledger|1:admit|1:host) ;;
  *) echo "usage: $0 [reno|cubic|control|timeout|receive|ledger|admit|host]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Tcp
tcp=executor/src/tcp.rs
scalar=executor/src/scalar.rs
ledger=executor/src/tcp_ledger.rs
admit=executor/src/validate/tcp.rs
host=executor/src/scalar/tcp.rs

if [[ $selected == all || $selected == receive ]]; then
  mutate adjacent-before "$scalar" Receive.loop0_spec \
    'ranges[index].end < start' 'ranges[index].end <= start' 'Type mismatch'
  mutate touching-join "$scalar" Receive.loop1_spec \
    'ranges[index].start <= high' 'ranges[index].start < high' 'Type mismatch'
  mutate frontier-advance "$scalar" Receive.receive_split \
    'let next = if low <= frontier {' 'let next = if low < frontier {' 'unsolved goals'
fi

if [[ $selected == all || $selected == ledger ]]; then
  mutate trim-inside "$ledger" Ledger.acknowledge_refines \
    'if acknowledged_bytes < packet.size_bytes {' 'if acknowledged_bytes <= packet.size_bytes {' \
    "Tactic \`rewrite\` failed"
  mutate trim-sequence "$ledger" Ledger.acknowledge_refines \
    'header.sequence = acknowledgment;' 'header.sequence = sequence;' 'Application type mismatch'
  mutate record-unmarked "$ledger" Ledger.record_refines \
    'packet.ecn_marked = false;' 'packet.ecn_marked = true;' '`simp` made no progress'
fi

if [[ $selected == all || $selected == reno ]]; then
  mutate reno-credit "$tcp" Reno.count_loop \
    'while self.ca_credit >= self.cwnd_bytes.max(1) {' \
    'while self.ca_credit > self.cwnd_bytes.max(1) {' 'unsolved goals'
  mutate partial-ack "$tcp" Reno.deflate_eq \
    'let debit = if acked >= segment {' 'let debit = if acked > segment {' "Tactic \`rfl\` failed"
fi

if [[ $selected == all || $selected == cubic ]]; then
  mutate cubic-root "$tcp" Root.k_loop \
    'if middle_wide * middle_wide * middle_wide <= radicand {' \
    'if middle_wide * middle_wide * middle_wide < radicand {' '`simp` made no progress'
  mutate rto-variation "$tcp" Rto.rto_core \
    '(u128::from(*rtt_var_ns) * 3 + u128::from(deviation)) / 4' \
    '(u128::from(*rtt_var_ns) * 3 + u128::from(deviation)) / 8' "Tactic \`rfl\` failed"
fi

if [[ $selected == all || $selected == timeout ]]; then
  mutate timeout-no-cut "$tcp" Reno.timeout_loss_eq \
    'if (phase == TcpPhase::SlowStart) & (cut.1 == one) {' \
    'if (phase == TcpPhase::FastRecovery) | ((phase == TcpPhase::SlowStart) & (cut.1 == one)) {' \
    'Tactic `split_ifs` failed'
  mutate timeout-rise "$tcp" Reno.timeout_loss_eq \
    '(old.0.min(cut.0), cut.1)' '(cut.0, cut.1)' 'Tactic `split_ifs` failed'
  mutate timeout-equality "$tcp" Reno.reno_timeout \
    'let window = loss_window(self.phase, self.cwnd_bytes, old);
        let below = una < self.recovery_high_sequence;' \
    'let window = loss_window(self.phase, self.cwnd_bytes, old);
        let below = una <= self.recovery_high_sequence;' "Tactic \`rfl\` failed"
  mutate timeout-held "$tcp" Reno.timeout_loss_eq \
    '(cut.1 == one) {
            old' '(cut.1 == one) {
            (cut.0, old.1)' 'unsolved goals'
  mutate timeout-prior-held "$tcp" Reno.timeout_loss_eq \
    '(cut.1 == one) {
            old' '(cut.1 == one) {
            (old.0, cut.1)' 'unsolved goals'
  mutate reno-flight "$tcp" Reno.reno_threshold \
    'flight.min(window) / 2' 'flight / 2' "Tactic \`rfl\` failed"
fi

if [[ $selected == all || $selected == admit ]]; then
  mutate range-gap "$admit" Admit.receive_ranges_loop_spec \
    'if range.start <= previous_end || range.start >= range.end' \
    'if range.start < previous_end || range.start >= range.end' 'Type mismatch'
  mutate cover-end "$admit" Admit.tile_loop_spec \
    'if expected > next_sequence {' 'if expected >= next_sequence {' "Tactic \`rewrite\` failed"
  mutate trigger-instant "$admit" Admit.trigger_bound_spec \
    '.checked_add(1)' '.checked_add(2)' 'Application type mismatch'
fi

if [[ $selected == all || $selected == cubic ]]; then
  mutate cubic-alpha "$tcp" Cubic.grow_eq \
    '(9, 17)' '(9, 16)' '`simp` made no progress'
  mutate cubic-beta "$tcp" Loss.reduce_eq \
    'mul_ratio(flight, 7, 10).max(2 * CUBIC_WINDOW_SCALE)' \
    'mul_ratio(flight, 8, 10).max(2 * CUBIC_WINDOW_SCALE)' "Tactic \`rfl\` failed"
fi

if [[ $selected == all || $selected == timeout ]]; then
  mutate timeout-prior "$tcp" Loss.timeout_eq \
    'let cut = (self.ssthresh_scaled, window);' \
    'let cut = (self.ssthresh_scaled, self.cwnd_scaled);' "Tactic \`rfl\` failed"
  mutate cubic-flight "$tcp" Loss.reduce_eq \
    'flight.min(scaled_to_bytes_const(window, self.mss_bytes))' 'flight' "Tactic \`rfl\` failed"
fi

if [[ $selected == all || $selected == ledger ]]; then
  # Only data segments belong in the retransmission ledger.
  # Image.seed_segment message: to be recorded
  mutate ledger-ack "$ledger" Image.seed_segment \
    '    let PacketKind::TcpData(header) = packet.kind else {
        return Ok(());
    };' \
    '    if let PacketKind::TcpAck(ack) = packet.kind {
        return record(segments.queue_or_default(packet.flow), packet, ack.acknowledgment);
    }
    let PacketKind::TcpData(header) = packet.kind else {
        return Ok(());
    };' ''
fi

if [[ $selected == all || $selected == control ]]; then
  mutate dup-threshold "$tcp" Control.dup_ack_refines \
    '} else if (duplicate_acks == 3) & (self.recovery_high_sequence() == 0) {' \
    '} else if (duplicate_acks == 2) & (self.recovery_high_sequence() == 0) {' "Tactic \`rfl\` failed"
  mutate recovery-clear "$tcp" Control.new_ack_mode_refines \
    'if high != 0 && acknowledgment > high {' 'if high != 0 && acknowledgment >= high {' \
    'Type mismatch'
fi

if [[ $selected == all || $selected == host ]]; then
  mutate pending-ack "$admit" Admission.unreleased \
    'if acks.total != 0 {' 'if acks.total != 1 {' 'unsolved goals'
  mutate cubic-domain "$admit" ControllerCheck.controller_valid \
    '|| c.w_est_scaled > MAX' '|| c.w_est_scaled < SCALE' ''
  mutate echo-size "$host" Arrival.data_arrival \
    'acknowledged_bytes: packet.size_bytes,' 'acknowledged_bytes: receiver.ack_size_bytes,' 'unsolved goals'
  mutate hole-after-timeout "$host" Action.progress \
    'let partial = ack < sender.recovery_high_sequence;' \
    'let partial = sender.control.phase() == TcpPhase::FastRecovery && ack < sender.recovery_high_sequence;' 'Application type mismatch: The argument'
  mutate timeout-base "$host" Timeout.timeout \
    '.saturating_add(timer.rto_ns)' '.saturating_add(sender.rto_ns)' 'unsolved goals'
  # Publish every attempt of a batch, including each later retransmission.
  # Publish.publish_loop message: to be recorded
  mutate sack-batch-gap "$host" Publish.publish_loop \
    '        sink.send::<SPRAY>(node, now_ns, packets[i])?;
        i += 1;' \
    '        sink.send::<SPRAY>(node, now_ns, packets[i])?;
        i += 2;' ''
  # Return the wake token after marking the idle transmitter pending.
  # Publish.wake message: to be recorded
  mutate tcp-wake-lost "$host" Publish.wake \
    '    if head.is_some() {
        *pending = true;
    }
    head' \
    '    if head.is_some() {
        *pending = true;
    }
    None' ''
fi
