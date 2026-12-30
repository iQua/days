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
folder=Stage
[[ ${1:-} != disarm ]] || folder=Roce
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time "$folder"
case "$#:$1" in
  1:short-join)
    mutate short-join executor/src/validate/stages.rs Admission.stage_join \
      'count >= 2 && length == count as usize && ascending' \
      'count >= 1 && length == count as usize && ascending' 'Tactic `assumption` failed' ;;
  1:ordinal)
    mutate ordinal executor/src/scalar/stage.rs Loop.activation_loop \
      'let mut ordinal = 0_u64;' 'let mut ordinal = 1_u64;' 'Application type mismatch' ;;
  # Match the full emission assignment to distinguish RoCE from HPCC.
  1:disarm)
    mutate disarm executor/src/scalar/stage.rs Release.release_refines \
      'sender.pacer_armed = true;
            generator.next_emission = ScheduledEmission {' \
      'sender.pacer_armed = false;
            generator.next_emission = ScheduledEmission {' 'Application type mismatch' ;;
  *) echo "usage: $0 [short-join|ordinal|disarm]" >&2; exit 2 ;;
esac
