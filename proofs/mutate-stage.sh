#!/usr/bin/env bash
# Every edit must survive extraction and fail at its own semantic theorem.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  "$0" inclusive-stop || failed=1
  "$0" arrival || failed=1
  "$0" slot-reuse || failed=1
  exit $failed
fi
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Stage
case "$#:$1" in
  1:inclusive-stop)
    mutate inclusive-stop executor/src/scalar/stage.rs Start.start_refines \
      'if deadline > stop {' 'if deadline >= stop {' 'Tactic `rewrite` failed' ;;
  1:arrival)
    mutate arrival executor/src/scalar/stage.rs Expiry.arrival_refines \
      'advance: chunk,' 'advance: 0,' 'Tactic `rfl` failed' ;;
  1:slot-reuse)
    mutate slot-reuse executor/src/validate/rendezvous.rs Slots.window_spec \
      '    if grants.len() <= slots {' '    if grants.len() < slots {' 'Tactic `rewrite` failed' ;;
  *) echo "usage: $0 [inclusive-stop|arrival|slot-reuse]" >&2; exit 2 ;;
esac
