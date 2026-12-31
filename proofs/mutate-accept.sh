#!/usr/bin/env bash
# Check the conditions that the validator supplies to the run proofs.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Accept
# The sender's history must fit the arithmetic budget.
mutate nscc-unbounded-budget executor/src/validate/selective.rs NsccInitial.controlled \
  'if budget >= 1 << 62
        || ' \
  'if ' 'Application type mismatch'
# A sender with no emitted packet starts at its configured state.
# Self-comparison keeps the derived equality used by state_same in the extraction.
mutate nscc-wrong-start executor/src/validate/selective.rs NsccInitial.controlled \
  '*s != NsccState::new(c, p.first_pacing_time_ns)' '*s != *s' 'Application type mismatch'
# An unfinished PLB round must fit below the maximum window.
mutate plb-window executor/src/validate/spray.rs PlbRows.labelled \
  '        && (row.state.acked as u64) < max_cwnd_packets
        && row.state.moves as u128' \
  '        && row.state.moves as u128' 'Tactic `split` failed'
# Check the scheduler of each queue (admitted).
mutate later-wfq executor/src/validate/trim.rs TrimRows.queues_run \
  'facts.weighted_fair || weighted_fair(&queue.scheduler)' \
  'facts.weighted_fair || (index == 0 && weighted_fair(&queue.scheduler))' 'Application type mismatch'
# HPCC senders cannot use a trimmed packet (admitted).
mutate trim-with-hpcc executor/src/validate/trim.rs TrimRows.untrimmable_run \
  'FlowGeneratorKind::Swift(_) | FlowGeneratorKind::Hpcc(_)' \
  'FlowGeneratorKind::Swift(_)' 'unsolved goals'
# The port must also match the image's two capacity limits.
mutate trim-limits executor/src/validate/trim.rs TrimRows.alike \
  '(Some(port), Some(config)) => port.config == config,' \
  '(Some(port), Some(config)) => port.config.size_bytes == config.size_bytes,' 'Unknown constant `RustTime.trim.TrimConfig.Insts.CoreCmpPartialEqTrimConfig.eq`'
# Only a switch can send a cut header.
mutate header-from-host executor/src/validate/trim.rs TrimRows.arrives \
  'matches!(origin, NodeKind::Switch) && (!header.last_hop || node == target)' \
  'matches!(origin, NodeKind::Switch | NodeKind::Host) && (!header.last_hop || node == target)' 'unsolved goals'
# The source cannot hold its own cut header.
mutate header-at-source executor/src/validate/trim.rs TrimRows.held \
  '!is_trimmed(packet.kind) || owner != source' \
  'let _ = (packet, owner, source);
    true' 'Tactic `unfold` failed'
# A scheduled sender has sent no bytes.
mutate scheduled-sequence executor/src/validate/sack.rs SackRows.scoreboard \
  '(scheduled(status) && nxt != 0)' \
  '(scheduled(status) && nxt > state.total_bytes)' 'Type mismatch'
# The sorted copy of recent ranges agrees at both ends (holds).
mutate recent-ends executor/src/validate/sack.rs SackReceivers.equal_run \
  'if reported[i] != row.sorted.get(i) {' \
  'if reported[i].start != row.sorted.get(i).start {' 'Application type mismatch'
# Count both slices of a wrapped high queue (raised).
mutate wrapped-high executor/src/validate/trim.rs PortRows.high_run \
  'let bytes = count(second, bytes, size, packet)?;' \
  'let _ = second;' 'Application type mismatch'
# A port with credits cannot mark packets at departure.
mutate departure-credit executor/src/validate.rs PortRows.departure \
  'if crate::device_pfc::switches_have_credit(&network.switch_states)
        || crate::device_pfc::hosts_have_credit(&network.host_states)' \
  'if crate::device_pfc::hosts_have_credit(&network.host_states)' 'Application type mismatch'
# Marking at departure alone must enable the port handler.
mutate departure-flag executor/src/scalar.rs PortRows.flag \
  'network.trim_config().is_some() || network.marks_at_departure() || network.has_reply_rows()' \
  'network.trim_config().is_some() || network.has_reply_rows()' ''
# Only the first queue can own the switch's options (known).
# SackGather.seated_run message: to be recorded
mutate second-table executor/src/validate/sack.rs SackGather.seated_run \
  'if i != 0
                || !ports.remove(&node)' \
  'if i > 1
                || !ports.remove(&node)' 'Invalid rewrite argument: Expected an equality or iff proof or definition name, but `e` is a value of type'
# A trimming port cannot also use PFC (compatible).
# SackGather.seated_run message: to be recorded
mutate trim-with-pfc executor/src/validate/sack.rs SackGather.seated_run \
  '(port.trim.is_some() && (port.int.is_some() || port.pfc.is_some()))' \
  '(port.trim.is_some() && port.int.is_some())' 'Tactic `split` failed'
# Every option has a live acknowledgment (known).
mutate orphan-option executor/src/validate/sack.rs SackOptions.settle_run \
  'Err("SACK option without a live ACK")' \
  'Ok(())' 'unsolved goals'
# Visit the first link before deciding whether to report it (cut_delays).
mutate cut-path-start executor/src/validate/packets.rs CutDelays.senders_noted \
  'let mut step = 0;
    while step < path.len() {' \
  'let mut step = 1;
    while step < path.len() {' 'Application type mismatch'
# Generic feedback may not name a Falcon sender.
# FalconPackets.separate_packets message: to be recorded
mutate falcon-generic-feedback executor/src/validate/senders.rs FalconPackets.separate_packets \
  '!matches!(kind, FlowGeneratorKind::Falcon(_))' \
  'true' ''
# A reply requires at least one send by this pair.
# FalconFresh.quiet message: to be recorded
mutate falcon-early-reply executor/src/validate/falcon.rs FalconFresh.quiet \
  '            sender.window.next > 0
        }' \
  '            true
        }' ''
# The fabric window must fit the ring allocated from the configured maximum.
# WindowBound.stream message: to be recorded
mutate falcon-window executor/src/validate/falcon.rs WindowBound.stream \
  'sender.control.fcwnd_q16 <= sender.control.max_cwnd_packets * crate::swift::SWIFT_Q16' \
  'sender.control.fcwnd_q16 <= u64::MAX' ''
# A list with distinct keys can still be out of order.
# SackLive.take_run message: to be recorded
mutate falcon-bitmap-order executor/src/validate/sack.rs SackLive.take_run \
  'matches!(previous, Some(last) if last >= id.0)' \
  'matches!(previous, Some(last) if last == id.0)' ''
