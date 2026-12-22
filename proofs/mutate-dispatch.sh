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
# The header scan must reject a key that does not exceed its predecessor.
mutate header-order executor/src/validate/structure.rs Admitted.header_facts \
  '    if index > 0 && current.key <= events[index - 1].key {' \
  '    if index > 0 && current.key < events[index - 1].key {' ''
# A run must start with the TCP segments that are on a wire.
mutate wire-segments executor/src/scalar.rs Started.import_loop \
  '        if !matches!(packet.kind, PacketKind::TcpData(_)) || live.contains_key(&packet.id) {' \
  '        if !matches!(packet.kind, PacketKind::TcpData(_)) || !live.contains_key(&packet.id) {' ''
# A CPU LP must hold the switch state its own descriptor names.
mutate local-switch executor/src/scalar.rs Started.new_local_starts \
  '                state.switch_states = vec![network.switch_states[slot].clone()];' \
  '                state.switch_states = vec![network.switch_states[0].clone()];' ''
# A packet in flight must not wait anywhere.
mutate waiting-owner executor/src/validate/ownership.rs Owners.check_events_loop \
  '                    if owner.waiting {' \
  '                    if !owner.waiting {' ''
