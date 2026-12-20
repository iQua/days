#!/usr/bin/env bash
# Regenerate the shipped changes in an isolated tree. Require the named proof to fail.
set -euo pipefail
case "$#:${1-}" in
  0:|1:clock|1:queue|1:records) ;;
  *) echo "usage: $0 [clock|queue|records]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Wfq
wfq=executor/src/scalar/wfq.rs

if [[ $selected == all || $selected == clock ]]; then
  mutate wfq-elapsed "$wfq" Advance.advance_refines \
    'A::fraction(elapsed, rate, 1_000_000_000)' 'A::fraction(elapsed, rate, 1_000_000)' \
    "Tactic \`rewrite\` failed"
  mutate wfq-tag "$wfq" Classes.stamp_refines \
    'A::fraction(bytes, 8, weight)' 'A::fraction(bytes, 1, weight)' \
    "Tactic \`rewrite\` failed"
fi

if [[ $selected == all || $selected == queue ]]; then
  mutate wfq-tie "$wfq" Rank.from_position \
    'if A::less(finish, tag) {' 'if !A::less(tag, finish) {' \
    "Tactic \`rewrite\` failed"
  mutate wfq-retire "$wfq" Complete.complete_refines \
    'state.active_packets[class] -= 1;' 'state.active_packets[class] -= 2;' \
    "Tactic \`rewrite\` failed"
fi

if [[ $selected == all || $selected == records ]]; then
  mutate wfq-start "$wfq" Observation.record_enqueue_refines \
    'A::sub(&finish, &service)' 'A::sub(&service, &finish)' \
    "Tactic \`rewrite\` failed"
  mutate wfq-bypass executor/src/validate/wfq.rs Mask.allowed_loop \
    'if mask & (1 << priority) != 0' 'if mask & (2 << priority) != 0' \
    "Tactic \`rewrite\` failed"
fi
