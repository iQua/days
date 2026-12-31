#!/usr/bin/env bash
# The worker of an LP must do on its part of the state what the serial engine does on the whole state.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Local
# The blocks of a reply go to the process that gets the packet, not to its sender.
# HostReady.took finds the error first. In Local the theorem about the shipped function is HostReady.starts_as.
# HostReady.took message: to be recorded
proof_dir=Dispatch mutate sack-stays-host executor/src/scalar/host.rs HostReady.took \
  'self.forward_sack(node, &target, &packet)?;' \
  'self.forward_sack(node, &Ok(node.id), &packet)?;' ''
# The same at a switch.
# SwitchLeave checks the same SACK destination first. SwitchHandover.switches_as fails too (checked by hand on Dec 30).
# SwitchLeave.arm_served message: to be recorded
proof_dir=Dispatch mutate sack-stays-switch executor/src/scalar/switch.rs SwitchLeave.arm_served \
  'self.forward_sack(node, &target, &packet)?;' \
  'self.forward_sack(node, &Ok(node.id), &packet)?;' ''
# A length is saved only for a packet that is still in transmission. A worker never has one.
# Adapter unfolds the same save rule first. SwitchTrim.trim_agree fails too (checked by hand on Dec 30).
proof_dir=Trim mutate trim-saves-always executor/src/scalar/queue.rs Adapter.roce_arrival \
  'if resident.transmitters != 0 {' \
  'if resident.transmitters == 0 {' 'unsolved goals'
# The draw for a mark at departure uses the id of the switch, which both engines have, and not its slot.
# Service checks the draw argument first. SwitchReady.mark_leaving_agree fails too (checked by hand on Dec 30).
proof_dir=Departure mutate depart-slot executor/src/scalar/switch.rs Service.service_decision \
  'ecn_queue_key(self.image.seed, parent.target.0, queue_id),' \
  'ecn_queue_key(self.image.seed, port.state_slot as u64, queue_id),' 'Application type mismatch'
# A Falcon sender reads from the bitmap table of its own host.
# FalconReply.falcon_reply_agree message: to be recorded
mutate falcon-host-bitmap executor/src/scalar/host/falcon.rs FalconReply.falcon_reply_agree \
  'self.take_sack(node, packet.id, true)?.bitmap()' \
  'self.take_sack(node, packet.id, false)?.bitmap()' ''
