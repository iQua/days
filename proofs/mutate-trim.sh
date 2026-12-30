#!/usr/bin/env bash
# Each error in packet trimming must change the extracted program and fail at the named theorem.
# The separate Proof/Trim/local-notices.patch is for the Rust test
# local_notices_do_not_set_the_switch_capacity. The extraction omits facts.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Trim
trim=executor/src/trim.rs
queue=executor/src/scalar/queue.rs
switch=executor/src/scalar/switch.rs

mutate same_size "$trim" Admit.refusal_refines \
  'if smallest <= config.size_bytes {' \
  'if smallest < config.size_bytes {' \
  'unsolved goals'
mutate limit_tie "$trim" Switch.join_spec \
  'port.high_bytes > limit - size_bytes {' \
  'port.high_bytes >= limit - size_bytes {' \
  'omega could not prove the goal'
# Packets without data have a limit of their own.
mutate control_limit "$trim" Switch.arrive_refines \
  'let limit = port.config.control_capacity_bytes;' \
  'let limit = port.config.trimmed_capacity_bytes;' \
  'Tactic `rewrite` failed'
# A packet that is already smaller keeps its length.
mutate longer "$trim" Switch.arrive_refines \
  'let size_bytes = if size_bytes < port.config.size_bytes {' \
  'let size_bytes = if size_bytes > port.config.size_bytes {' \
  'Tactic `rewrite` failed'
mutate bytes_kept "$trim" Switch.serve_high \
  'port.high_bytes -= size_bytes;' \
  'port.high_bytes -= 0;' \
  'unsolved goals'
# The high FIFO never spends the current data class's quantum.
mutate high_debit "$switch" Service.high_service \
  'queue.in_service = Some(head);' \
  'queue.in_service = Some(head);
        if let SchedulerKind::DeficitRoundRobin(drr) = &mut queue.scheduler {
            drr.deficits_bytes[drr.current_class as usize] -= packet.size_bytes;
        }' 'unsolved goals'
# Serving a header spends no bytes from the waiting data.
mutate high-data-charge executor/src/scalar/switch.rs Service.high_service \
  '        queue.in_service = Some(head);
        let step = self.packet_step::<SPRAY>(packet, port.egress_link)?;' \
  '        queue.in_service = Some(head);
        self.switch_queue_bytes[port.state_slot][port.queue_slot] -= packet.size_bytes;
        let step = self.packet_step::<SPRAY>(packet, port.egress_link)?;' 'unsolved goals'
mutate window_tie "$trim" Reply.outside_refines \
  'ord - expected_ord >= window' \
  'ord - expected_ord > window' \
  'omega could not prove the goal'
# A trim at the last hop says nothing about the path.
mutate last_hop "$trim" Reply.answer_refines \
  'reason: if packet.last_hop {' \
  'reason: if !packet.last_hop {' \
  'unsolved goals'
mutate mark_only "$trim" Reply.blames_refines \
  'RoceNackReason::Trimmed => true,' \
  'RoceNackReason::Trimmed => nack.ce_echo,' \
  'Application type mismatch'
# A last-hop NACK also echoes congestion on the cut packet.
mutate header-echo executor/src/trim.rs Reply.answer_refines \
  '        ce_echo: ce,
        reason: if packet.last_hop {' \
  '        ce_echo: ce && !packet.last_hop,
        reason: if packet.last_hop {' 'unsolved goals'
# A header at the next hop still uses the header limit.
mutate header_as_control "$queue" Ingress.header_arrival \
  'TrimArrival::Trimmed' 'TrimArrival::Control' 'Type mismatch'
mutate receiver_eligibility "$queue" Adapter.roce_arrival \
  '&img.host_states[img.nodes[flow.source.0 as usize].state_slot as usize]' \
  '&img.host_states[img.nodes[flow.target.0 as usize].state_slot as usize]' 'unsolved goals'
mutate cut_clears_ce "$queue" Adapter.roce_arrival \
  'resident.descriptor.size_bytes = size_bytes;' \
  'resident.descriptor.size_bytes = size_bytes;
            resident.descriptor.ecn_marked = false;' ''
# Upstream transmission can finish after the cut.
mutate save_short_size "$queue" Adapter.roce_arrival \
  'resident.before_trim = packet.size_bytes as u32;' \
  'resident.before_trim = size_bytes as u32;' 'unsolved goals'
