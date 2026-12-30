#!/usr/bin/env bash
# Each planted error must fail in the theorem about its function.
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Sack
sack=executor/src/sack.rs
ring=executor/src/sack/ring.rs

mutate ring-start "$ring" Ring.remove_spec \
  'self.head = self.cell(count);' 'self.head = self.cell(0);' \
  'Tactic `rewrite` failed'
# The block of the last segment is the first one of the option.
mutate block-order "$sack" Receive.join_spec \
  'self.recent.insert(0, touched.joined);' 'self.recent.insert(self.recent.len(), touched.joined);' \
  'unsolved goals'
# Octets that were sent again and are SACKed leave pipe.
mutate again-forgotten "$sack" Score.mark_spec \
  'self.again.saturating_sub(touched.fresh)' 'self.again.saturating_sub(0)' \
  'unsolved goals'
# Exactly two segments above an octet do not make it lost.
mutate lost-exact "$sack" Look.enough_spec \
  'octets - mss > mss' 'octets - mss >= mss' \
  'Type mismatch'
mutate rescue-twice "$sack" Send.rescue_tail_spec \
  'if una <= self.rescue {' 'if una < self.rescue {' \
  'unsolved goals'
mutate room-exact "$sack" Loop.transmit_loop_eq \
  'pipe <= window - mss' 'pipe < window - mss' \
  'Tactic `rfl` failed'
mutate cubic-waits "$sack" Fill.fill_loop_spec \
  'if cubic && room < whole {' 'if room < whole {' \
  'Application type mismatch'
# The initial send must count the new segments in FlightSize.
mutate fill-flight "$sack" Fill.fill_eq \
  $'sender.bytes_in_flight = sender.next_sequence - sender.highest_ack;\n}' \
  $'sender.bytes_in_flight = flight;\n}' \
  'Tactic `rfl` failed'
# More than a window can be outstanding when a recovery starts.
mutate cut-from-flight "$sack" Fill.enter_run \
  'let flight = flight.min(sender.control.cwnd_bytes(sender.mss_bytes));' \
  'let flight = flight.max(sender.control.cwnd_bytes(sender.mss_bytes));' \
  'unsolved goals'
mutate full-ack "$sack" Steps.on_ack_refines \
  'if una < recover {' 'if una <= recover {' \
  'Type mismatch'
# The threshold is held only if the timer sent this very segment before.
mutate threshold-held "$sack" Steps.on_timeout_refines \
  'let threshold = if una < board.by_timer {' 'let threshold = if una <= board.by_timer {' \
  'Type mismatch'
