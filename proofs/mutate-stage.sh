#!/usr/bin/env bash
# Every edit must survive extraction and fail at its own semantic theorem.
set -euo pipefail
if [[ $# == 0 ]]; then
  "$0" inclusive-stop
  "$0" arrival
  exit 0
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
  *) echo "usage: $0 [inclusive-stop|arrival]" >&2; exit 2 ;;
esac
