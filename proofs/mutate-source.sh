#!/usr/bin/env bash
# Each case edits the shipped Rust. A changed extraction and the named proof failure are required.
set -euo pipefail
case "$#:${1-}" in
  0:|1:end|1:stop|1:credit|1:wait|1:order|1:admit) ;;
  *) echo "usage: $0 [end|stop|credit|wait|order|admit]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Source
step=executor/src/scalar/source.rs
admission=executor/src/validate/source.rs

if [[ $selected == all || $selected == end ]]; then
  mutate source-inclusive-end "$step" Constant.constant_refines \
    'if constant.interval_ns < end_time_ns.saturating_sub(now) {' \
    'if constant.interval_ns <= end_time_ns.saturating_sub(now) {' '`simp` made no progress'
fi
if [[ $selected == all || $selected == stop ]]; then
  mutate source-exclusive-stop "$step" Constant.constant_refines \
    'Some(next) if next <= stop_time_ns => {' 'Some(next) if next < stop_time_ns => {' \
    '`simp` made no progress'
fi
if [[ $selected == all || $selected == credit ]]; then
  mutate source-strict-credit "$step" Rate.spend_spec \
    'if *credit_quanta >= packet_cost {' 'if *credit_quanta > packet_cost {' \
    'Application type mismatch'
fi
# A source that waits for credit keeps its packet and sets a timer for it.
if [[ $selected == all || $selected == wait ]]; then
  mutate source-wait-forgets "$step" Rate.successor_spec \
    'next: Some((payload, next_time)),' \
    'next: if emitted { Some((payload, next_time)) } else { None },' ''
fi
if [[ $selected == all || $selected == order ]]; then
  mutate source-data-behind-control "$step" Inject.data_before_eq \
    'resident.descriptor.kind.is_roce_control() || not_after(resident, time_ns, flow, id)' \
    'resident.descriptor.kind.is_roce_control() && not_after(resident, time_ns, flow, id)' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == admit ]]; then
  mutate source-stopped-at-stop "$admission" Admit.emission_ok \
    'if expected <= stop_time_ns {' 'if expected < stop_time_ns {' 'unsolved goals'
fi
