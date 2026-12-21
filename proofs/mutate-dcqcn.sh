#!/usr/bin/env bash
# Each case edits the shipped Rust. A changed extraction and the named proof failure are required.
set -euo pipefail
case "$#:${1-}" in
  0:|1:bound|1:frozen|1:feedback|1:interval|1:room|1:cursor|1:rounding) ;;
  *) echo "usage: $0 [bound|frozen|feedback|interval|room|cursor|rounding]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Dcqcn
step=executor/src/scalar/dcqcn.rs
point=executor/src/roce.rs

if [[ $selected == all || $selected == bound ]]; then
  mutate dcqcn-tick-at-now "$step" Tick.tick_composes \
    'let bound = parent.key.time_ns.saturating_add(1);' \
    'let bound = parent.key.time_ns.saturating_add(0);' '`simp` made no progress'
fi
if [[ $selected == all || $selected == frozen ]]; then
  mutate dcqcn-freeze-on-successor "$step" Tick.tick_composes \
    'let frozen = next.is_none();' 'let frozen = next.is_some();' \
    'Application type mismatch'
fi
if [[ $selected == all || $selected == feedback ]]; then
  mutate dcqcn-feedback-after-now "$step" Feedback.feedback_scheduled \
    'let advance = sender.controller.on_feedback(now);' \
    'let advance = sender.controller.on_feedback(now.saturating_add(1));' 'unsolved goals'
fi
if [[ $selected == all || $selected == interval ]]; then
  mutate dcqcn-cnp-interval-exclusive "$point" Np.opened \
    'last.checked_add(np.cnp_interval_ns)
            .is_some_and(|earliest| now_ns >= earliest)' 'last.checked_add(np.cnp_interval_ns)
            .is_some_and(|earliest| now_ns > earliest)' 'unsolved goals'
fi
if [[ $selected == all || $selected == room ]]; then
  mutate dcqcn-invert-room executor/src/validate/dcqcn.rs AdmissionChecks.credit_room_eq \
    'future.checked_add(credit).is_some()' 'future.checked_add(credit).is_none()' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == cursor ]]; then
  mutate dcqcn-skip-first-egress executor/src/validate/inventory.rs Marking.route_scan \
    'view.first_selection(packet.id) <= i' 'view.first_selection(packet.id) < i' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == rounding ]]; then
  mutate dcqcn-extra-deposit executor/src/validate/pacing.rs RateBounds.wait_eq \
    'price.minus(credit).plus(tick).minus(&N::word(1)).over(tick)' \
    'price.minus(credit).plus(tick).minus(&N::word(0)).over(tick)' 'unsolved goals'
fi
