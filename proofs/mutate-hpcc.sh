#!/usr/bin/env bash
# Run one edit or the entire suite. Each snapshot must fail at the named proof.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  for case_name in qmin full_update look early closed; do
    "$0" "$case_name" || failed=1
  done
  exit $failed
fi

case "$#:$1" in
  1:qmin|1:full_update|1:look|1:early|1:closed) ;;
  *) echo "usage: $0 [qmin|full_update|look|early|closed]" >&2; exit 2 ;;
esac

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Hpcc

case "$1" in
  qmin)
    mutate qmin executor/src/hpcc.rs Arith.link_util_q32_refines \
      'let q_min = if curr.qlen_bytes < prev.qlen_bytes {' \
      'let q_min = if curr.qlen_bytes > prev.qlen_bytes {' \
      'Application type mismatch' ;;
  full_update)
    mutate full_update executor/src/hpcc.rs Control.on_ack_loop2_spec \
      'let full_update = ack_seq > state.last_update_seq;' \
      'let full_update = ack_seq >= state.last_update_seq;' \
      'unsolved goals' ;;
  # A tick can lie more than one base RTT ahead.
  look)
    mutate look executor/src/scalar/hpcc.rs Sender.next_tick_ns_refines \
      'Some(turn.min(look))' \
      'Some(turn)' \
      'Type mismatch' ;;
  # A tick sends before the turn of the packet.
  early)
    mutate early executor/src/scalar/hpcc.rs Sender.ready_refines \
      '        && turn_has_come(generator, sender, now_ns)' \
      '' \
      'Tactic `rewrite` failed' ;;
  # A sender with a closed window is not marked, so no reply restarts it.
  closed)
    mutate closed executor/src/scalar/hpcc.rs Sender.restarted \
      '        sender.window_parked = true;' \
      '        sender.window_parked = false;' \
      'unsolved goals' ;;
esac
