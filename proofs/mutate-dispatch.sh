#!/usr/bin/env bash
# The production loop must include events exactly at the configured stop.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Dispatch
mutate exclude-stop executor/src/scalar.rs Drive.drive_guard \
  '        time_ns <= stop_time_ns' '        time_ns < stop_time_ns' ''
# The header scan must reject a key that does not exceed its predecessor.
mutate header-order executor/src/validate/structure.rs Admitted.header_facts \
  '    if index > 0 && current.key <= events[index - 1].key {' \
  '    if index > 0 && current.key < events[index - 1].key {' ''
