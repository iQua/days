#!/usr/bin/env bash
# One semantic failure for each of admission, the batch loop and RoCE start.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  "$0" short-join || failed=1
  "$0" ordinal || failed=1
  "$0" disarm || failed=1
  exit $failed
fi
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Stage
case "$#:$1" in
  1:short-join)
    mutate short-join executor/src/validate/stages.rs Admission.stage_join \
      'count >= 2 && length == count as usize && ascending' \
      'count >= 1 && length == count as usize && ascending' 'Tactic `assumption` failed' ;;
  1:ordinal)
    mutate ordinal executor/src/scalar/stage.rs Loop.activation_loop \
      'let mut ordinal = 0_u64;' 'let mut ordinal = 1_u64;' 'Application type mismatch' ;;
  # The Go-back-N sender. The one of HPCC has the same line.
  1:disarm)
    mutate disarm executor/src/scalar/stage.rs Pacing.start_roce \
      'FlowGeneratorKind::Roce(mut sender) => {
            sender.pacer.first_pacing_time_ns = now;
            sender.pacer_armed = true;' \
      'FlowGeneratorKind::Roce(mut sender) => {
            sender.pacer.first_pacing_time_ns = now;
            sender.pacer_armed = false;' 'Tactic `rfl` failed' ;;
  *) echo "usage: $0 [short-join|ordinal|disarm]" >&2; exit 2 ;;
esac
