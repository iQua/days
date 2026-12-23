#!/usr/bin/env bash
# Each edit must survive re-extraction and fail the indicated theorem.
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Horizon

cpu=executor/src/cpu.rs
# The index.
mutate empty-index "$cpu" Index.new_refines \
  'active: vec![false; lp_count],' 'active: vec![true; lp_count],' '`simp` made no progress'
mutate stale-position "$cpu" Index.update_refines \
  'self.index_slot[owner_slot] = index;' 'self.index_slot[owner_slot] = 0;' 'Tactic `rewrite` failed'
mutate wrong-slot "$cpu" Index.peek \
  $'        Some(entry)\n' $'        Some(FrontierEntry { owner_slot: 0, ..entry })\n' 'Application type mismatch'
mutate horizon-included "$cpu" Index.pop_before_refines \
  'if u128::from(entry.time_ns) >= exclusive_horizon_ns {' 'if u128::from(entry.time_ns) > exclusive_horizon_ns {' \
  'Tactic `rewrite` failed'
mutate moved-position "$cpu" Index.remove_at_refines \
  'self.index_slot[last.owner_slot] = index;' 'self.index_slot[last.owner_slot] = 0;' 'Tactic `rewrite` failed'
mutate early-rest "$cpu" Heap.sift_up_refines \
  'if self.heap[index] >= self.heap[parent] {' 'if self.heap[parent] >= self.heap[index] {' 'Application type mismatch'
mutate greater-child "$cpu" Heap.sift_down_refines \
  'self.heap[right] < self.heap[left] {' 'self.heap[left] < self.heap[right] {' 'Tactic `rewrite` failed'

# The rule. Rounds.lean and Accepted.lean use it only through `next_horizon_refines`.
mutate greatest-reply "$cpu" Rule.minimum_loop \
  'Some(u64::min(left, right))' 'Some(u64::max(left, right))' 'Type mismatch'
mutate no-end "$cpu" Rule.next_horizon_refines \
  'Some((frontier_ns, run_end.min(lookahead_end)))' 'Some((frontier_ns, run_end.max(lookahead_end)))' \
  'Tactic `rewrite` failed'
