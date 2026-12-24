#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:) failed=0; "$0" matrix || failed=1; "$0" walker || failed=1; exit $failed ;;
  1:matrix|1:walker) ;;
  *) echo "usage: $0 [matrix|walker]" >&2; exit 2 ;;
esac

if [[ $1 == matrix ]]; then
  # shellcheck source=compiler-mutation.sh
  source "$(dirname "$0")/compiler-mutation.sh" Seeded
  matrix=executor/src/seeded_matrix.rs
  mutate restore-skip "$matrix" Select.restore_from \
    'if point < start {' 'if point <= start {' "\`show\` tactic failed"
  mutate search-quarter "$matrix" Search.quarters_loop \
    'cumulative[base + 3 * quarter] <= point' 'cumulative[base + 3 * quarter] < point' 'unsolved goals'
  mutate search-bound "$matrix" Search.scan_loop \
    'cumulative[index] <= point' 'cumulative[index] < point' 'unsolved goals'
  mutate zipf-weight "$matrix" Weigh.weigh_loop_refines \
    'ZIPF_SCALE / (order[index] + 1)' 'ZIPF_SCALE / (order[index] + 2)' "Tactic \`rewrite\` failed"
  mutate shuffle-range "$matrix" Shuffle.shuffle_loop_refines \
    'stream.below(index as u64 + 1)' 'stream.below(index as u64)' 'unsolved goals'
  mutate source-stream "$matrix" Rows.sources_loop \
    'mix(key ^ (source as u64 + 1))' 'mix(key ^ (source as u64 + 2))' 'Type mismatch'
  mutate local-copies "$matrix" Project.scale_row_spec \
    'bytes[source * n + source] = 0;' 'bytes[source * n + source] = 1;' 'unsolved goals'
  mutate admission-order "$matrix" Admit.admission_refines \
    'if self.topk > self.experts {' 'if self.topk >= self.experts {' 'unsolved goals'
else
  # shellcheck source=compiler-mutation.sh
  source "$(dirname "$0")/compiler-mutation.sh" Endpoints AllToAll
  walker=src/scenario/compile/all_to_all.rs
  mutate sends-flag "$walker" Walk.sends_loop_refines 'any = true;' 'any = false;' 'Application type mismatch'
  mutate receipt-source "$walker" Walk.receipts_loop_refines \
    'let source = (rank + n - step) % n;' 'let source = (rank + step) % n;' 'unsolved goals'
fi
