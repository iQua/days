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
