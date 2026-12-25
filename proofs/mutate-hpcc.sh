#!/usr/bin/env bash
# Run one edit or the entire suite. Each snapshot must fail at the named proof.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  for case_name in qmin full_update look closed frame_end; do
    "$0" "$case_name" || failed=1
  done
  exit $failed
fi

case "$#:$1" in
  1:qmin|1:full_update|1:look|1:closed|1:frame_end) ;;
  *) echo "usage: $0 [qmin|full_update|look|closed|frame_end]" >&2; exit 2 ;;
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
  # The latest tick is one base RTT after the end of the frame, not after the present.
  look)
    mutate look executor/src/scalar/hpcc.rs Settle.settle_spec \
      'let latest_ns = now_ns.saturating_add(look_ns(sender));' \
      'let latest_ns = by_ns.saturating_add(look_ns(sender));' \
      'Application type mismatch' ;;
  # A sender with a closed window waits at the card.
  closed)
    mutate closed executor/src/scalar/hpcc.rs Settle.need_refines \
      '        || hpcc::window_bound(sender.next_psn, sender.snd_una, sender.window_bytes)
' '' 'Application type mismatch' ;;
  # The next turn is judged at the start of the frame, not at its end.
  frame_end)
    mutate frame_end executor/src/scalar/host/pair.rs Frame.frame_spec \
      'hpcc::settle(generator, &mut sender, now, end, stop)' \
      'hpcc::settle(generator, &mut sender, now, now, stop)' \
      'unsolved goals' ;;
esac
