#!/usr/bin/env bash
# The worker of an LP must start with the part of the serial state that belongs to its LP.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Round
# A packet that waits is not one in transmission: it needs no process that keeps it.
mutate loader-waits executor/src/cpu/start.rs Setup.Hold.hold_run \
  'Use::Waits => found.waits = true,' \
  'Use::Waits => found.in_service = true,' ''
# The worker needs the headers waiting in the high FIFO as well as the ordinary queue.
mutate loader-high executor/src/cpu/start.rs Setup.Hold.hold_ports_loop \
  '        if let Some(trim) = ports[port].trim_state() {
            hold_port(packets, listed, share, slot, trim.high.as_slices(), None)?;
        }' '' 'Application type mismatch'
# Only a retransmission timeout names no packet.
mutate loader-timeouts executor/src/cpu/start.rs Setup.Events.share_events_loop \
  'if pending.kind != EventKind::RetransmissionTimeout {' \
  'if pending.kind != EventKind::PacingTimer {' ''
# The loader pins a packet that nothing brings, so the worker keeps it.
mutate loader-pins executor/src/cpu/start.rs Setup.Pin.keep_run \
  '    share.pinned.insert(packet.id);' \
  '    share.pinned.remove(&packet.id);' ''
# Keep the segments of a SACK flow out of the worker's TCP ledger.
mutate loader-sack executor/src/cpu/start.rs Setup.Pin.share_packet_eq \
  'if input.sack_sender(packet.flow).is_none() {' \
  'if input.sack_sender(packet.flow).is_some() {' 'Tactic `rfl` failed'
# The serial ledger excludes the same segments (segments_agree).
mutate ledger-sack executor/src/tcp_ledger.rs Ledgers.image_put \
  'if matches!(p.kind, PacketKind::TcpData(_)) && network.sack_sender(p.flow).is_none() {' \
  'if matches!(p.kind, PacketKind::TcpData(_)) {' 'Tactic `split` failed'
# The result of the run counts the packets of each switch port, not only those of the hosts.
mutate end-summary executor/src/cpu/end.rs End.Code.gather_lp_adds \
  '    add_summary_checked(&mut all.summary, local.summary, local.node.id)?;' \
  '    if local.node.kind == crate::NodeKind::Host { add_summary_checked(&mut all.summary, local.summary, local.node.id)?; }' 'overloaded, errors'
# Append one row to a batch that already has options.
mutate sack-twice executor/src/cpu/rounds.rs Code.Records.pushed_sack \
  'Self::WithSack(pair) => pair.1.push(reply),' \
  'Self::WithSack(pair) => { pair.1.push(reply); pair.1.push(reply); },' 'Application type mismatch'
# The table of the placement names the place of a process in the list of its worker, not its slot.
mutate placement-slots executor/src/cpu/start.rs Setup.Dealing.locate_worker_run \
  '        table.owner_slots[slot] = i;' \
  '        table.owner_slots[slot] = slot;' ''
# The worker of a host counts the TCP segments of its own senders only.
mutate local-segments executor/src/scalar.rs Loaded.new_local_loads \
  '                    seeded(crate::tcp_ledger::seed_packets(host, tcp_segments))?;' \
  '                    seeded(crate::tcp_ledger::seed_packets(&network.host_states, tcp_segments))?;' ''
# A worker needs the path choices of the packets that it has, not of the others.
mutate local-choices executor/src/scalar.rs Sprayers.choices_local \
  '            if resident.contains_key(&choice.payload) {' \
  '            if !resident.contains_key(&choice.payload) {' 'Application type mismatch'
# The worker of a host has the sprayed flows that start at the host, not those that end there.
mutate local-flows executor/src/scalar.rs Sprayers.sourced_loop \
  '            if network.flows[i].source == source {' \
  '            if network.flows[i].target == source {' ''
# The outgoing option belongs to the target of the child.
mutate sack-target executor/src/cpu/rounds.rs Code.Process.sent \
  '.push_sack((child.target, child.payload, row))' \
  '.push_sack((lp.node.id, child.payload, row))' 'Application type mismatch'
# Sending a remote SACK option removes it from the sender.
mutate sack-retained executor/src/cpu/rounds.rs Code.Process.sent \
  'let row = lp.transitions.take_sack(lp.node, child.payload, bitmap)?;' \
  'let row = lp.transitions.take_sack(lp.node, child.payload, bitmap)?;
        lp.transitions.put_sack(lp.node, child.payload, row)?;' 'Application type mismatch'
# Install a reply under the payload id carried by its message.
mutate sack-wrong-id executor/src/cpu/rounds.rs Code.Merges.merged_sack_reply \
  'Ok(lp) => lp.transitions.put_sack(lp.node, id, row),' \
  'Ok(lp) => lp.transitions.put_sack(lp.node, PayloadId(id.0.wrapping_add(1)), row),' 'Application type mismatch'
# Install even the last row popped from the inbound batch.
mutate sack-lost executor/src/cpu/rounds.rs Code.Merges.merged_sack \
  'merge_sack_reply(state, reply, placement)?;' \
  'if !items.is_empty() { merge_sack_reply(state, reply, placement)?; }' 'Unknown identifier `r`'
# Merge the received options even if spraying is off.
mutate sack-guard executor/src/cpu/rounds.rs Code.Merges.merge_batch \
  'merge_sack(state, &mut pair.1, placement)?;' \
  'if SPRAY { merge_sack(state, &mut pair.1, placement)?; }' 'Application type mismatch'
# The Swift driver still handles an LP with path choices.
mutate swift-plb executor/src/cpu/rounds.rs Code.Rounds.ran_first \
  'if !HPCC && lp.transitions.has_swift() {' \
  'if !HPCC && !SPRAY && lp.transitions.has_swift() {' 'Application type mismatch'
# Pass the path flag into the Swift worker.
mutate swift-drops-paths executor/src/cpu/rounds.rs Code.Rounds.ran_first \
  '        run_process::<false, SPRAY, true, PORTS, _>(' \
  '        run_process::<false, false, true, PORTS, _>(' 'Application type mismatch'
# The ordinary worker must keep the image's port flag, including for a SACK flow.
# Spell out the enabled case so comparing the two worker loops stays within Lean's step limit.
mutate worker-ports-off executor/src/cpu/rounds.rs Code.Rounds.ran_first \
  '    } else {
        run_process::<HPCC, SPRAY, false, PORTS, _>(' \
  '    } else if PORTS {
        run_process::<HPCC, SPRAY, false, false, _>(
            lp, horizon_ns, &mut state.buffers, placement, &mut state.outgoing,
        )?
    } else {
        run_process::<HPCC, SPRAY, false, PORTS, _>(' 'Application type mismatch'
# A non-spraying worker still sends a reply row with port options on.
mutate reply-needs-spray executor/src/cpu/rounds.rs Code.Process.sent \
  'if PORTS && crate::scalar::sack::carries_option(packet.kind) {' \
  'if SPRAY && crate::scalar::sack::carries_option(packet.kind) {' 'Tactic `rewrite` failed'
# The worker must take the bitmap of the outgoing extended ACK.
mutate falcon-bitmap-mail executor/src/cpu/rounds.rs Code.Process.sent \
  'let bitmap = matches!(packet.kind, crate::PacketKind::FalconExtendedAck(_));' \
  'let bitmap = matches!(packet.kind, crate::PacketKind::TcpSackAck(_));' 'Application type mismatch'
# The ACK timer belongs to the target of the flow.
mutate falcon-ack-owner executor/src/cpu/start.rs Setup.Lists.tokens_run \
  'let slot = input.flows[i].target.0 as usize;' \
  'let slot = input.flows[i].source.0 as usize;' 'Tactic `rfl` failed'
