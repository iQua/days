#!/usr/bin/env bash
# The production loop must include events exactly at the configured stop.
# The partitioned slot selector must map the local node to slot zero.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Dispatch
mutate exclude-stop executor/src/scalar.rs Drive.drive_guard \
  '        time_ns <= stop_time_ns' '        time_ns < stop_time_ns' ''
mutate local-slot executor/src/scalar.rs Local.local_slot_self \
  '        Some(local) if local == node => Ok(0),' '        Some(local) if local == node => Ok(1),' ''
