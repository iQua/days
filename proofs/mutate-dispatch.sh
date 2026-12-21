#!/usr/bin/env bash
# The production loop must include events exactly at the configured stop.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Dispatch
mutate exclude-stop executor/src/scalar.rs Drive.drive_guard \
  '        time_ns <= stop_time_ns' '        time_ns < stop_time_ns' ''
