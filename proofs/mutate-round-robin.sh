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
  guard='if steps != 0 && deficit < size {'
  mutate drr-grant-at-wrap "$rr" Refill.refill_refines \
    "$guard" 'if steps != 0 && current == 0 && deficit < size {' 'unsolved goals'
  mutate drr-grant-all "$rr" Refill.refill_refines \
    'state.deficits_bytes[current] = deficit
                    .checked_add(state.quanta_bytes[current])
                    .ok_or(ExecutionError::InvalidSchedulerState(node))?;' \
    'fn grant_all(q: &[u64], d: &mut [u64], node: NodeId) -> Result<(), ExecutionError> {
                    let mut i = 0;
                    while i < q.len() {
                        d[i] = d[i].checked_add(q[i])
                            .ok_or(ExecutionError::InvalidSchedulerState(node))?;
                        i += 1;
                    }
                    Ok(())
                }
                grant_all(&state.quanta_bytes, &mut state.deficits_bytes, node)?;' \
    'unsolved goals'
  mutate drr-never-continues "$rr" Refill.refill_refines \
    'if size <= state.deficits_bytes[current] {' \
    'if steps != 0 && size <= state.deficits_bytes[current] {' 'unsolved goals'
  mutate drr-start-zero executor/src/model.rs State.drr_fresh \
    'current_class: (quanta_bytes.len() as u64).saturating_sub(1),' 'current_class: 0,' \
    'unsolved goals'
  mutate drr-overfund "$rr" Refill.refill_refines \
    "$guard" 'if steps != 0 && deficit <= size {' 'unsolved goals'
fi
if [[ $selected == all || $selected == wrr ]]; then
  mutate wrr-double-charge "$rr" WrrRun.wrr_refines \
    'state.packets_sent_in_round[current] += 1;' 'state.packets_sent_in_round[current] += 2;' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == drain ]]; then
  mutate drr-keep-on-drain "$rr" Drain.scan \
    'state.deficits_bytes[class] = 0;' \
    'state.deficits_bytes[class] = state.deficits_bytes[class].saturating_sub(0);' 'unsolved goals'
  mutate drain-wrong-class "$rr" Drain.scan \
    '                if found == class {' '                if found != class {' 'unsolved goals'
fi
