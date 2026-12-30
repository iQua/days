#!/usr/bin/env bash
# The worker of an LP must do on its part of the state what the serial engine does on the whole state.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Local
# The blocks of a reply go to the process that gets the packet, not to its sender.
# HostReady.served_over message: to be recorded
mutate sack-stays-host executor/src/scalar/host.rs HostReady.served_over \
  'self.forward_sack(node, &target, packet.id)?;' \
  'self.forward_sack(node, &Ok(node.id), packet.id)?;' ''
# The same at a switch.
# SwitchHandover.switches_as message: to be recorded
mutate sack-stays-switch executor/src/scalar/switch.rs SwitchHandover.switches_as \
  'self.forward_sack(node, &target, packet.id)?;' \
  'self.forward_sack(node, &Ok(node.id), packet.id)?;' ''
# A length is saved only for a packet that is still in transmission. A worker never has one.
# SwitchTrim.trim_agree message: to be recorded
mutate trim-saves-always executor/src/scalar/queue.rs SwitchTrim.trim_agree \
  'if resident.transmitters != 0 {' \
  'if resident.transmitters == 0 {' ''
# The draw for a mark at departure uses the id of the switch, which both engines have, and not its slot.
# SwitchReady.mark_leaving_agree message: to be recorded
mutate depart-slot executor/src/scalar/switch.rs SwitchReady.mark_leaving_agree \
  'ecn_queue_key(self.image.seed, parent.target.0, queue_id),' \
  'ecn_queue_key(self.image.seed, port.state_slot as u64, queue_id),' ''
