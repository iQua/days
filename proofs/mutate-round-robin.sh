#!/usr/bin/env bash
# Each edit must reach the kernel-checked live code and fail in its own theorem.
set -euo pipefail
case "$#:${1-}" in
  0:|1:drr|1:wrr|1:drain) ;;
  *) echo "usage: $0 [drr|wrr|drain]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time RoundRobin
rr=executor/src/scalar/round_robin.rs

if [[ $selected == all || $selected == drr ]]; then
  mutate drr-overfund "$rr" Refill.refill_refines \
    'if deficit < packets[position].size_bytes {' 'if deficit <= packets[position].size_bytes {' \
    "'change' tactic failed, pattern"
fi
if [[ $selected == all || $selected == wrr ]]; then
  mutate wrr-double-charge "$rr" WrrRun.wrr_refines \
    'state.packets_sent_in_round[current] += 1;' 'state.packets_sent_in_round[current] += 2;' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == drain ]]; then
  mutate drain-wrong-class "$rr" Drain.scan \
    '                if found == class {' '                if found != class {' 'unsolved goals'
fi
