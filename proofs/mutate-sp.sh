#!/usr/bin/env bash
# Each case edits the shipped Rust. A changed extraction and the named proof failure are required.
set -euo pipefail
case "$#:${1-}" in
  0:|1:tie|1:import|1:suffix|1:reverse|1:packet|1:head|1:edge) ;;
  *) echo "usage: $0 [tie|import|suffix|reverse|packet|head|edge]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Sp
scalar=executor/src/scalar.rs
admission=executor/src/validate/sp.rs
trace=executor/src/mechanism_trace.rs

if [[ $selected == all || $selected == tie ]]; then
  mutate sp-jump-tie executor/src/scalar/sp.rs Rank.scan_from \
    'if priorities[class] < incoming {' 'if priorities[class] <= incoming {' \
    "Tactic \`rewrite\` failed"
fi
if [[ $selected == all || $selected == import ]]; then
  mutate sp-reject-tie "$admission" Startup.ordered_from \
    'if previous < priority {' 'if previous <= priority {' 'Application type mismatch'
fi
if [[ $selected == all || $selected == suffix ]]; then
  mutate sp-skip-first "$admission" Admission.reverse_from \
    'hop >= generic_from' 'hop > generic_from' 'unsolved goals'
fi
if [[ $selected == all || $selected == reverse ]]; then
  mutate sp-wrong-link "$trace" Physical.physical_from \
    'if flow.reverse_route[i].0 == link.0 {' 'if flow.reverse_route[i].0 != link.0 {' 'unsolved goals'
fi
if [[ $selected == all || $selected == packet ]]; then
  mutate sp-zero-priority "$scalar" Record.packet_refines \
    'Ok((scheduler_packet(packet), class as u64, priorities[class]))' \
    'Ok((scheduler_packet(packet), class as u64, 0))' 'unsolved goals'
fi
if [[ $selected == all || $selected == head ]]; then
  mutate sp-ignore-head "$scalar" Select.scheduler_state \
    '| SchedulerKind::WeightedFairQueue(_) => true,' \
    '| SchedulerKind::WeightedFairQueue(_) => false,' 'Application type mismatch'
fi
if [[ $selected == all || $selected == edge ]]; then
  mutate sp-ignore-edge "$trace" Projection.edge_refines \
    'control.before_controllers.is_empty() != control.after_controllers.is_empty()' \
    'control.before_controllers.is_empty() == control.after_controllers.is_empty()' 'Tactic `rfl` failed'
fi
