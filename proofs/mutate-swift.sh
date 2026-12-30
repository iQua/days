#!/usr/bin/env bash
# Run one edit or the entire Swift mutation suite. Each snapshot must fail at the named proof.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  for case_name in unstamped_data target_tie fabric_guard loss_cut nic_guard sub_unity_ipg timer_test plb_stale plb_delay; do
    "$0" "$case_name" || failed=1
  done
  exit $failed
fi

case "$#:$1" in
  1:unstamped_data|1:target_tie|1:fabric_guard|1:loss_cut|1:nic_guard|1:sub_unity_ipg) group=Swift ;;
  1:timer_test|1:plb_stale|1:plb_delay) group=Time ;;
  *) echo "usage: $0 [unstamped_data|target_tie|fabric_guard|loss_cut|nic_guard|sub_unity_ipg|timer_test|plb_stale|plb_delay]" >&2; exit 2 ;;
esac

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" "$group" Swift
swift=executor/src/swift.rs

case "$1" in
  unstamped_data)
    # The packet sent to the switch must carry the departure bit as well as T1.
    mutate unstamped_data "$swift" Timestamp.stamp_data_departure_refines \
      '        departed: true,' '        departed: false,' 'unsolved goals' ;;
  plb_stale)
    mutate plb_stale "$swift" Plb.plb_event_refines \
      '|| header.acknowledgment < before.snd_una' '|| false' 'omega could not prove the goal' ;;
  plb_delay)
    mutate plb_delay "$swift" Plb.plb_event_refines \
      'smoothed_delay_ns: after.smoothed_delay_ns,' 'smoothed_delay_ns: before.smoothed_delay_ns,' 'omega could not prove the goal' ;;
  target_tie)
    mutate target_tie "$swift" Sender.compute_fabric_window_refines \
      'let raw: u128 = if smoothed_delay_ns <= target {' \
      'let raw: u128 = if smoothed_delay_ns < target {' \
      'Tactic `rewrite` failed' ;;
  fabric_guard)
    mutate fabric_guard "$swift" Sender.compute_fabric_window_refines \
      'else if has_rtt_elapsed(sender.fabric_marker_ns, now_ns, rtt_ns) {' \
      'else if true {' \
      'Tactic `rewrite` failed' ;;
  loss_cut)
    mutate loss_cut "$swift" Sender.on_feedback_refines \
      'if matches!(kind, SwiftFeedbackKind::Nack) {' \
      'if matches!(kind, SwiftFeedbackKind::ResourceNack) {' \
      'Type mismatch' ;;
  nic_guard)
    mutate nic_guard "$swift" Sender.compute_nic_resource_nack_refines \
      $'if sender.ncwnd_direction == SWIFT_NIC_INCREASE\n        || has_rtt_elapsed(sender.nic_marker_ns, now_ns, rtt_ns)' \
      $'if sender.ncwnd_direction == SWIFT_NIC_INCREASE\n        || true' \
      '`simp` made no progress' ;;
  sub_unity_ipg)
    mutate sub_unity_ipg "$swift" Sender.compute_ipg_refines \
      'if cwnd_q16 >= SWIFT_Q16 || rtt_ns == 0 {' \
      'if cwnd_q16 > SWIFT_Q16 || rtt_ns == 0 {' \
      'unsolved goals' ;;
  # After a timeout nothing is on its way, but bytes sent before are not acknowledged. The packet
  # that is sent again must start the timer.
  timer_test)
    mutate timer_test "$swift" Send.emit_spec \
      'let on_its_way_before = on_its_way(sender);
    let next_psn' \
      'let on_its_way_before = sender.snd_una < *bytes_emitted;
    let next_psn' \
      'Application type mismatch' ;;
esac
