#!/usr/bin/env bash
# Check the conditions that the validator supplies to the run proofs.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Accept
# An unfinished PLB round must fit below the maximum window.
# PlbRows.labelled message: to be recorded
mutate plb-window executor/src/validate/spray.rs PlbRows.labelled \
  '        && (row.state.acked as u64) < sender.max_cwnd_packets
        && row.state.moves as u128' \
  '        && row.state.moves as u128' ''
# Check the scheduler of each queue (admitted).
# TrimRows.queues_run message: to be recorded
mutate later-wfq executor/src/validate/trim.rs TrimRows.queues_run \
  'facts.weighted_fair || weighted_fair(&queue.scheduler)' \
  'facts.weighted_fair || (index == 0 && weighted_fair(&queue.scheduler))' ''
# HPCC senders cannot use a trimmed packet (admitted).
# TrimRows.untrimmable_run message: to be recorded
mutate trim-with-hpcc executor/src/validate/trim.rs TrimRows.untrimmable_run \
  'FlowGeneratorKind::Swift(_) | FlowGeneratorKind::Hpcc(_)' \
  'FlowGeneratorKind::Swift(_)' ''
# The port must also match the image's two capacity limits.
# TrimRows.alike message: to be recorded
mutate trim-limits executor/src/validate/trim.rs TrimRows.alike \
  '(Some(port), Some(config)) => port.config == config,' \
  '(Some(port), Some(config)) => port.config.size_bytes == config.size_bytes,' ''
# Only a switch can send a cut header.
# TrimRows.arrives message: to be recorded
mutate header-from-host executor/src/validate/trim.rs TrimRows.arrives \
  'matches!(origin, NodeKind::Switch) && (!header.last_hop || node == target)' \
  'matches!(origin, NodeKind::Switch | NodeKind::Host) && (!header.last_hop || node == target)' ''
# The source cannot hold its own cut header.
# TrimRows.held message: to be recorded
mutate header-at-source executor/src/validate/trim.rs TrimRows.held \
  '!is_trimmed(packet.kind) || owner != source' \
  'let _ = (packet, owner, source);
    true' ''
# A scheduled sender has sent no bytes.
# SackRows.scoreboard message: to be recorded
mutate scheduled-sequence executor/src/validate/sack.rs SackRows.scoreboard \
  '(scheduled(status) && nxt != 0)' \
  '(scheduled(status) && nxt > state.total_bytes)' ''
# The sorted copy of recent ranges agrees at both ends (holds).
# SackReceivers.equal_run message: to be recorded
mutate recent-ends executor/src/validate/sack.rs SackReceivers.equal_run \
  'if reported[i] != row.sorted.get(i) {' \
  'if reported[i].start != row.sorted.get(i).start {' ''
# Count both slices of a wrapped high queue (raised).
# PortRows.high_run message: to be recorded
mutate wrapped-high executor/src/validate/trim.rs PortRows.high_run \
  'let bytes = count(second, bytes, size, packet)?;' \
  'let _ = second;' ''
# A port with credits cannot mark packets at departure.
# PortRows.departure message: to be recorded
mutate departure-credit executor/src/validate.rs PortRows.departure \
  'if crate::device_pfc::switches_have_credit(&network.switch_states)
        || crate::device_pfc::hosts_have_credit(&network.host_states)' \
  'if crate::device_pfc::hosts_have_credit(&network.host_states)' ''
# Marking at departure alone must enable the port handler.
# PortRows.flag message: to be recorded
mutate departure-flag executor/src/scalar.rs PortRows.flag \
  'network.trim_config().is_some() || network.marks_at_departure() || network.has_sack()' \
  'network.trim_config().is_some() || network.has_sack()' ''
# Only the first queue can own the switch's options (known).
# SackOptions.seated_run message: to be recorded
mutate second-table executor/src/validate/sack.rs SackOptions.seated_run \
  'if i != 0
                || !ports.remove(&node)' \
  'if i > 1
                || !ports.remove(&node)' ''
# A trimming port cannot also use PFC (compatible).
# SackOptions.seated_run message: to be recorded
mutate trim-with-pfc executor/src/validate/sack.rs SackOptions.seated_run \
  '(port.trim.is_some() && (port.int.is_some() || port.pfc.is_some()))' \
  '(port.trim.is_some() && port.int.is_some())' ''
# Every option has a live acknowledgment (known).
# SackOptions.settle_run message: to be recorded
mutate orphan-option executor/src/validate/sack.rs SackOptions.settle_run \
  'Err("SACK option without a live ACK")' \
  'Ok(())' ''
# Visit the first link before deciding whether to report it (cut_delays).
# CutDelays.senders_noted message: to be recorded
mutate cut-path-start executor/src/validate/packets.rs CutDelays.senders_noted \
  'let mut step = 0;
    while step < path.len() {' \
  'let mut step = 1;
    while step < path.len() {' ''
