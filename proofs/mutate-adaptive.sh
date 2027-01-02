#!/usr/bin/env bash
# Each change must reach the extraction and break the specified theorem.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Adaptive
rule=executor/src/adaptive.rs
cut=executor/src/validate/adaptive.rs

# Losing a domain separator or sampling the first port twice.
mutate adaptive_tag "$rule" Decision.tag_second_val \
  '0x4452_494c_4c5f_5332' '0x4452_494c_4c5f_5331' 'unsolved goals'
mutate adaptive_repeat "$rule" Decision.samples_refines \
  'if j < i { j as u32 }' 'if j < i { i as u32 }' 'unsolved goals'

# Both comparisons are strict. Memory is the winner, even on a later drop.
mutate adaptive_sample_tie "$rule" Decision.choose_refines \
  'if second_bytes < first_bytes' 'if second_bytes <= first_bytes' 'unsolved goals'
mutate adaptive_memory_tie "$rule" Decision.choose_refines \
  'if memory_bytes < bytes' 'if memory_bytes <= bytes' 'unsolved goals'
mutate adaptive_wrong_memory "$rule" Decision.choose_refines \
  'memory: Some(out),' 'memory: Some(first),' 'unsolved goals'
mutate adaptive_count "$rule" Decision.choose_refines \
  'decisions: state.decisions + 1,' 'decisions: state.decisions + 2,' 'unsolved goals'

# Last legal switch, leaf pod, core row and the downward port.
mutate adaptive_last_switch "$rule" Candidates.switch_valid_refines \
  'nodes <= 0x1_0000_0000' 'nodes < 0x1_0000_0000' 'unsolved goals'
mutate adaptive_leaf_pod "$rule" Candidates.next_hops_refines \
  'first: leaves + switch / width * width,' 'first: leaves + switch % width * width,' 'unsolved goals'
mutate adaptive_core_row "$rule" Candidates.next_hops_refines \
  '2 * leaves + row % width * width' '2 * leaves + row / width * width' 'unsolved goals'
mutate adaptive_down "$rule" Candidates.next_hops_refines \
  '(switch - 2 * leaves) / width' '(switch - 2 * leaves) % width' 'unsolved goals'

# A direct hop and the order of the two probes.
mutate adaptive_host "$rule" Route.route_refines \
  'Some(Route::Host(host))' 'Some(Route::Host(host ^ seed))' 'unsolved goals'
mutate adaptive_probe_order "$rule" Route.route_refines \
  'Route::Compare(hops.first + i, hops.first + j)' \
  'Route::Compare(hops.first + j, hops.first + i)' 'unsolved goals'

# A cut cannot remember the port just past the end of the row.
mutate adaptive_past_end "$cut" Cut.state_valid_refines \
  'memory - hops.first < hops.count' 'memory - hops.first <= hops.count' 'unsolved goals'

# The directed cable, its column, and each digit of the decoded path.
mutate adaptive_column "$rule" Uplink.position \
  '(port - fabric.param_a) % fabric.param_b' '(port - fabric.param_a) / fabric.param_b' 'unsolved goals'
mutate adaptive_cable "$rule" Uplink.uplink_refines \
  '(&fabric.link_c, (switch - fabric.param_a) as u64)' \
  '(&fabric.link_d, (switch - fabric.param_a) as u64)' 'Tactic `apply` failed'
mutate adaptive_leaf_digit "$rule" Refine.at_leaf \
  'position * width' 'position' 'unsolved goals'
mutate adaptive_lost_prefix "$rule" Refine.at_aggregation \
  'rank / width * width + position' 'rank % width * width + position' 'unsolved goals'

scalar=executor/src/scalar.rs
join=executor/src/scalar/adaptive.rs
switch=executor/src/scalar/switch.rs

# Look up the port and distinguish the two senders of a shortened packet.
mutate adaptive_egress "$scalar" Search.find_link \
  'queues[slot].egress_link != Some(link)' 'queues[slot].egress_link == Some(link)' 'Tactic `split` failed'
mutate adaptive_serving "$switch" Search.find_sender \
  'queues[slot].in_service != Some(payload)' 'queues[slot].in_service == Some(payload)' 'Tactic `split` failed'
mutate adaptive_overlap "$join" Service.sent_bytes_refines \
  'packet.transmitters == 1 || serving_queue' 'packet.transmitters == 1 && serving_queue' 'unsolved goals'

# Each term of the load must come from this queue, at its entire size.
mutate adaptive_main "$join" Load.uplink_load_refines \
  'self.switch_queue_bytes[at.slot][queue_slot]' 'self.switch_queue_bytes[at.slot][0]' '`simp` made no progress'
mutate adaptive_high "$join" Load.uplink_load_refines \
  'Some(trim) => trim.high_bytes,' 'Some(_) => 0u64,' '`simp` made no progress'
mutate adaptive_busy "$join" Load.uplink_load_refines \
  'waiting + high + on_the_wire' 'waiting + high + on_the_wire / 2' 'unsolved goals'

# Direction, both bypasses, probe loads and the two writes.
mutate adaptive_trim_direction executor/src/image.rs Locate.travels_forward \
  'self.is_data() || matches!(self, Self::RoceTrimmed(_))' 'self.is_data()' 'unsolved goals'
mutate adaptive_off "$join" Locate.without_policy \
  '_ => Ok(()),' '_ => Err(ExecutionError::UnknownPacket(payload)),' 'Tactic `rfl` failed'
mutate adaptive_frame_rank "$join" Locate.control_unchanged \
  'if packet.kind.is_control_frame() {' 'if !packet.kind.is_control_frame() {' 'unsolved goals'
mutate adaptive_direct "$join" Locate.direct_unchanged \
  'Some(_) => return Ok(()),' 'Some(_) => return Err(ExecutionError::CounterOverflow(node.id)),' 'Tactic `rfl` failed'
mutate adaptive_read_row "$join" Locate.direct_unchanged \
  'self.adaptive_state(slot, node.id)?' 'self.adaptive_state(0, node.id)?' 'Tactic `rfl` failed'
mutate adaptive_second_load "$join" Choice.adaptive_choice_refines \
  'self.uplink_load(&plan.fabric, at, second, node.id)?' \
  'self.uplink_load(&plan.fabric, at, first, node.id)?' 'unsolved goals'
mutate adaptive_memory_load "$join" Choice.adaptive_choice_refines \
  'Some(port) => self.uplink_load(&plan.fabric, at, port, node.id)?,' 'Some(_) => self.uplink_load(&plan.fabric, at, first, node.id)?,' 'unsolved goals'
mutate adaptive_write_row "$join" Choice.adaptive_choice_refines \
  'runtime.switches[slot] = next;' 'runtime.switches[0] = next;' 'unsolved goals'
mutate adaptive_write_rank "$join" Choice.adaptive_choice_refines \
  'refine(&plan.fabric, at.switch, leaf, rank, port)' \
  'refine(&plan.fabric, at.switch, leaf, rank, port) ^ 1' 'unsolved goals'

# Check the calling handlers as well as the rule.
proof_dir=Dispatch
mutate adaptive_skip_choice "$scalar" OnSpec.AdaptiveSteps.before_admission \
  $'if SPRAY {\n                    self.adaptive_choice(node, parent.payload)?;' \
  $'if !SPRAY {\n                    self.adaptive_choice(node, parent.payload)?;' 'unsolved goals'
mutate adaptive_reply_rank executor/src/scalar/host.rs OnSpec.AdaptiveSteps.reply_zero \
  'Some(plan) if plan.adaptive() => Some(0),' 'Some(plan) if plan.adaptive() => Some(1),' 'unsolved goals'
mutate adaptive_initial_rank "$scalar" OnSpec.AdaptiveSteps.injection_zero \
  'crate::SprayMode::Adaptive => Some((0, sf.send_ordinal)),' \
  'crate::SprayMode::Adaptive => Some((1, sf.send_ordinal)),' 'unsolved goals'
mutate adaptive_forget_on_drop "$scalar" OnSpec.AdaptiveDrop.retire \
  'if let Some(SprayPacketEntry { value, .. }) = runtime.packets.remove(&payload) {' \
  $'if let Some(SprayPacketEntry { value, .. }) = runtime.packets.remove(&payload) {\n                runtime.switches = Vec::new();' 'Tactic `rfl` failed'

# Check each row, then keep it at its physical slot or in the worker's singleton.
proof_dir=Accept
mutate adaptive_other_mode "$cut" AdaptiveChecks.other_empty \
  'if plan.switches.is_empty() {' 'if !plan.switches.is_empty() {' 'Type mismatch'
mutate adaptive_physical "$cut" AdaptiveInitial.checked_row \
  'switches[i].physical_switch != i as u64' 'switches[i].physical_switch != 0' 'Tactic `rewrite` failed'
mutate adaptive_scalar_table "$scalar" AdaptiveRuntime.load_rows \
  'switches: plan.switches.clone(),' 'switches: vec![plan.switches[0]],' 'Application type mismatch'
mutate adaptive_worker_row "$scalar" AdaptiveRuntime.own \
  'vec![plan.switches[slot]]' 'vec![plan.switches[0]]' 'Application type mismatch'

# A saved switch has one mark timing and a completion per busy port.
proof_dir=Adaptive
ports=executor/src/validate/ports.rs
placement=executor/src/validate/placement.rs
mutate adaptive_arrival_ramp "$ports" Ports.oneMark \
  'if matches!(queues[i].drop_mark, crate::DropMarkPolicy::EcnRamp(_)) {' \
  'if matches!(queues[i].drop_mark, crate::DropMarkPolicy::EcnRampAtDeparture(_)) {' 'Tactic `rfl` failed'
mutate adaptive_mixed_ramps "$ports" Ports.counted \
  'crate::image::marks_at_departure(queues) && marks_on_arrival(queues)' \
  'crate::image::marks_at_departure(queues) && !marks_on_arrival(queues)' 'unsolved goals'
mutate adaptive_extra_completion "$placement" Completions.every_port_loop \
  'if service.completions == count {' 'if service.completions >= count {' 'unsolved goals'
mutate adaptive_other_sender "$placement" Completions.every_port_loop \
  'Some(node) if *node == owner => Ok(1),' 'Some(node) if *node != owner => Ok(1),' 'Type mismatch'

# A reply starts at rank zero in its own direction. Check every link.
proof_dir=Accept
spray=executor/src/validate/spray.rs
mutate adaptive_return_direction "$spray" SprayRows.seated_links \
  'rank_zero(fabric, target, source, reverse)' 'rank_zero(fabric, source, target, reverse)' 'Type mismatch'
mutate adaptive_return_rank "$spray" SprayRows.rank_zero_links \
  'decode_path_links(fabric, src as usize, dst as usize, 0)' \
  'decode_path_links(fabric, src as usize, dst as usize, 1)' 'Application type mismatch'
mutate adaptive_return_link "$spray" SprayRows.seated_loop_links \
  'path[i].0 != first.links[i].0' 'path[i].0 != first.links[0].0' 'Tactic `rewrite` failed'
mutate adaptive_with_credit "$cut" AdaptiveChecks.checked_switches \
  'if crate::device_pfc::image_has_credit(im) {' 'if !crate::device_pfc::image_has_credit(im) {' 'Application type mismatch'

# Use the selected queue for admission, its draw and service, and the
# transmitting queue for completion even after another arrival.
proof_dir=Dispatch
mutate adaptive_suppress_first "$switch" SwitchReady.published_selected \
  ') > usize::from(header.pause)' ') >= usize::from(header.pause)' '`simp` made no progress'
mutate adaptive_two_queues "$switch" SwitchReady.published_selected \
  'if queues.len() > 1' 'if queues.len() > 2' 'unsolved goals'
mutate adaptive_routed_port "$scalar" AdaptiveEgress.egress \
  'Ok((state_slot, queue_slot))' 'Ok((state_slot, 0))' 'Application type mismatch'
mutate adaptive_port_owner "$scalar" PortAddress.port_address \
  'self.routed_port(node, state_slot, payload)' 'self.routed_port(node, 0, payload)' 'unsolved goals'
mutate adaptive_decide_port "$switch" SwitchSteps.arrival_steps_at \
  $'node, parent, packet, state_slot, queue_slot,\n        )?;' \
  $'node, parent, packet, state_slot, 0,\n        )?;' 'Application type mismatch'
mutate adaptive_draw_port "$switch" SwitchAdmit.taken_at \
  'let queue_id = queue_slot as u64;' 'let queue_id = 0u64;' 'Type mismatch'
mutate adaptive_serve_port "$switch" SwitchLeave.arm_served_at \
  $'let port = SwitchPort {\n            state_slot,\n            queue_slot,' \
  $'let port = SwitchPort {\n            state_slot,\n            queue_slot: 0,' 'Application type mismatch'
mutate adaptive_completion_lookup "$switch" Completion.decided \
  'let queue_slot = serving_queue(&state.queues, payload);' \
  'let queue_slot = serving_queue(&state.queues, payload) ^ 1;' 'Tactic `split` failed'
mutate adaptive_complete_port "$switch" Completion.arm_split \
  $'let next = {\n            let state = &mut self.switch_states[state_slot];\n            let queue = &mut state.queues[queue_slot];' \
  $'let next = {\n            let state = &mut self.switch_states[state_slot];\n            let queue = &mut state.queues[state_slot];' 'Application type mismatch'

# The batch carries the current rank. The final result keeps one memory
# per physical switch, whether finished serially or gathered from workers.
proof_dir=Round
end=executor/src/cpu/end.rs
mutate adaptive_merge_rank executor/src/cpu/rounds.rs Code.Merges.merged_choice \
  '.install_spray_choice(choice.payload, choice.value);' \
  '.install_spray_choice(choice.payload, choice.value ^ 1);' 'Application type mismatch'
mutate adaptive_worker_memory "$scalar" End.Code.runtime_memory \
  'self.switches.first().copied()' 'None' 'Tactic `rfl` failed'
mutate adaptive_own_slot "$end" End.Code.gather_lp_adds \
  'all.switches[local.node.state_slot as usize] = memory;' 'all.switches[0] = memory;' 'Type mismatch'
mutate adaptive_initial_rows "$end" End.Result.gather_lps_is \
  'Some(plan) => plan.switches.clone(),' 'Some(_) => Vec::new(),' 'Tactic `rewrite` failed'
mutate adaptive_return_rows "$end" End.Result.gather_lps_is \
  'parts.switches = std::mem::take(&mut all.switches);' 'parts.switches = Vec::new();' 'Application type mismatch'
mutate adaptive_serial_finish "$scalar" End.Same.finish_memory \
  'switches: self.switches,' 'switches: Vec::new(),' 'Tactic `rfl` failed'
