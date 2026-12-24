#!/usr/bin/env bash
# The worker of an LP must start with the part of the serial state that belongs to its LP.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Round
# A worker needs the path choices of the packets that it has, not of the others.
mutate local-choices executor/src/scalar.rs Sprayers.choices_local \
  '            if resident.contains_key(&choice.payload) {' \
  '            if !resident.contains_key(&choice.payload) {' ''
# The worker of a host has the sprayed flows that start at the host, not those that end there.
mutate local-flows executor/src/scalar.rs Sprayers.sourced_loop \
  '            if network.flows[i].source == source {' \
  '            if network.flows[i].target == source {' ''
# The worker of a host counts the TCP segments of its own senders only.
mutate local-segments executor/src/scalar.rs Loaded.new_local_loads \
  '                    seeded(crate::tcp_ledger::seed_packets(host, tcp_segments))?;' \
  '                    seeded(crate::tcp_ledger::seed_packets(&network.host_states, tcp_segments))?;' ''
# The table of the placement names the place of a process in the list of its worker, not its slot.
mutate placement-slots executor/src/cpu/start.rs Setup.Dealing.locate_worker_run \
  '        table.owner_slots[slot] = i;' \
  '        table.owner_slots[slot] = slot;' ''
# The loader pins a packet that nothing brings, so the worker keeps it.
mutate loader-pins executor/src/cpu/start.rs Setup.Pin.keep_run \
  '    share.pinned.insert(packet.id);' \
  '    share.pinned.remove(&packet.id);' ''
# A packet that waits is not one in transmission: it needs no process that keeps it.
mutate loader-waits executor/src/cpu/start.rs Setup.Hold.hold_run \
  'Use::Waits => found.waits = true,' \
  'Use::Waits => found.in_service = true,' ''
# Only a retransmission timeout names no packet.
mutate loader-timeouts executor/src/cpu/start.rs Setup.Events.share_events_loop \
  'if pending.kind != EventKind::RetransmissionTimeout {' \
  'if pending.kind != EventKind::PacingTimer {' ''
# The result of the run counts the packets of each switch port, not only those of the hosts.
mutate end-summary executor/src/cpu/end.rs End.Code.gather_lp_adds \
  '    add_summary_checked(&mut all.summary, local.summary, local.node.id)?;' \
  '    if local.node.kind == crate::NodeKind::Host { add_summary_checked(&mut all.summary, local.summary, local.node.id)?; }' ''
