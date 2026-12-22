#!/usr/bin/env bash
# Each mutation must reach Lean and break the indicated refinement.
set -euo pipefail
case "$#:${1-}" in
  0:|1:heap|1:timer|1:bucket|1:scatter|1:pull|1:export|1:loader) ;;
  *) echo "usage: $0 [heap|timer|bucket|scatter|pull|export|loader]" >&2; exit 2 ;;
esac
selected=${1-all}
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Fel

if [[ $selected == all || $selected == heap ]]; then
  mutate reverse-heap executor/src/fel.rs Primitives.pending_order \
    'other.0.key.cmp(&self.0.key)' 'self.0.key.cmp(&other.0.key)' ''
fi
if [[ $selected == all || $selected == timer ]]; then
  mutate pacing-instead-of-timeout executor/src/scalar.rs Primitives.timer_match \
    'candidate.kind == EventKind::RetransmissionTimeout' \
    'candidate.kind == EventKind::PacingTimer' ''
fi
if [[ $selected == all || $selected == bucket ]]; then
  mutate wrong-bit executor/src/fel.rs Primitives.bucket_index \
    '(63 - (time_ns ^ last_time_ns).leading_zeros()) as usize' \
    '(62 - (time_ns ^ last_time_ns).leading_zeros()) as usize' ''
fi

if [[ $selected == all || $selected == scatter ]]; then
  mutate wrong-destination executor/src/fel.rs Scatter.scatter_item \
    'if dst == keep_dst {' 'if dst != keep_dst {' ''
fi
if [[ $selected == all || $selected == pull ]]; then
  mutate dropped-prefix executor/src/fel.rs Pull.pull_next_bucket \
    'Self::truncate(&mut drained, write);' 'Self::truncate(&mut drained, 0);' ''
fi
if [[ $selected == all || $selected == export ]]; then
  mutate wrong-sum executor/src/fel.rs Collect.count_buckets \
    'total += len;' 'total = len;' ''
fi
if [[ $selected == all || $selected == loader ]]; then
  mutate refuses-new-keys executor/src/fel.rs Loader.load_loop \
    'if !keys.insert(item.key) {' 'if keys.insert(item.key) {' ''
fi
