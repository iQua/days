#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Rail Nvlink
rail=src/topos/rail.rs
notify=src/scenario/compile/notify.rs
mutate locality "$rail" Delay.same_server_refines \
  '(Some(left), Some(right)) => left == right,' '(Some(left), Some(right)) => left <= right,' \
  'unsolved goals'
mutate port-work "$rail" Delay.message_delay_refines \
  'self.port_and_switch_delay_ns(u128::from(bytes) * u128::from(concurrency), bytes.min(mtu))' \
  'self.port_and_switch_delay_ns(u128::from(bytes), bytes.min(mtu))' 'unsolved goals'
mutate load-work "$rail" Delay.load_delay_refines \
  'row_bytes.max(col_bytes)' 'row_bytes.min(col_bytes)' 'unsolved goals'
mutate rank-count "$notify" Aggregate.aggregate_loop_refines \
  'peers.put(key, sends + 1);' 'peers.put(key, sends);' 'unsolved goals'
mutate incoming-key "$notify" Aggregate.add_load_refines \
  'let target = (message.collective, message.target);' \
  'let target = (message.collective, message.source);' "\`simp\` made no progress"
mutate lane-min "$notify" Lower.lower_loop_refines \
  'Some(lane) => lane.min(delay - 1),' 'Some(lane) => lane.max(delay - 1),' 'unsolved goals'
mutate stop-bound "$notify" Fold.timer_refines \
  'Some(due) if due > stop_ns =>' 'Some(due) if due >= stop_ns =>' 'unsolved goals'
mutate ring-steps "$notify" Fold.fold_one_refines \
  '2 * (ranks - 1)' '2 * ranks - 1' 'unsolved goals'
mutate gated-offset "$notify" Fold.fold_one_refines \
  'if ring.gated {' 'if !ring.gated {' 'unsolved goals'
