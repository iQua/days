#!/usr/bin/env bash
# Each error in the ECN mark at departure must change the extracted program and fail at the named theorem.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Departure
mark=executor/src/mark_point.rs
switch=executor/src/scalar/switch.rs

mutate mark_at_arrival "$mark" Step.arriving_decision \
  'ecn_ramp_decision(policy, queued_bytes, size_bytes, false, || 0)' \
  'ecn_ramp_decision(policy, queued_bytes, size_bytes, true, || 0)' \
  'unsolved goals'
# The packet that leaves does not count.
mutate leaving_counts "$mark" Step.leaving_refines \
  'ecn_ramp_decision(policy, behind_bytes, 0, ecn_capable, draw)' \
  'ecn_ramp_decision(policy, behind_bytes, 1, ecn_capable, draw)' \
  'Tactic `rewrite` failed'

# The ready event may name a different packet from the one selected.
mutate wake_draw "$switch" Service.service_refines \
  'let action = crate::mark_point::leaving(&policy, behind, packet.kind.is_data(), || {
            ecn_draw(
                ecn_queue_key(self.image.seed, parent.target.0, queue_id),
                packet.id.0,' \
  'let token = parent.payload;
        let action = crate::mark_point::leaving(&policy, behind, packet.kind.is_data(), || {
            ecn_draw(
                ecn_queue_key(self.image.seed, parent.target.0, queue_id),
                token.0,' 'Tactic `rewrite` failed'
mutate pre_debit_depth "$switch" Service.service_refines \
  'let behind = self.switch_queue_bytes[port.state_slot][port.queue_slot];' \
  'let behind = self.switch_queue_bytes[port.state_slot][port.queue_slot] + packet.size_bytes;' ''
mutate early_row "$switch" Rows.observe_ramp \
  'QueueAdmissionAction::Drop | QueueAdmissionAction::Trim' \
  'QueueAdmissionAction::Drop | QueueAdmissionAction::Trim | QueueAdmissionAction::Enqueue' 'Tactic `rfl` failed'
mutate wire_only "$switch" Service.service_refines \
  '*packet = record::marked(self, packet.id, *packet)?;' \
  'packet.ecn_marked = true;' 'Unknown identifier `status`'
