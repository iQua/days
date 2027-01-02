#!/usr/bin/env bash
# PFC uses the same extracted event and time definitions as the executor.
set -euo pipefail
case "$#:${1-}" in
  0:|1:core|1:port|1:switch|1:checkpoint) ;;
  *) echo "usage: $0 [core|port|switch|checkpoint]" >&2; exit 2 ;;
esac
group_to_test=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Pfc

if [[ $group_to_test == all || $group_to_test == core ]]; then
  switch=executor/src/scalar/pfc/threshold.rs
  mutate capacity "$switch" ThresholdMonitor.arrive_refines \
    'if depth > ingress.buffer_capacity_bytes[p]' 'if depth >= ingress.buffer_capacity_bytes[p]' \
    "Tactic \`rewrite\` failed"
  mutate frame-size "$switch" ThresholdDelivery.deliver_refines \
    'size_bytes: 64,' 'size_bytes: 65,' 'Application type mismatch'
  mutate release-tie executor/src/validate/control.rs InFlightRefinement.checked_refines \
    'self.before_ns <= controller_free' 'self.before_ns < controller_free' \
    'omega could not prove the goal'
fi

if [[ $group_to_test == all || $group_to_test == port ]]; then
  mutate origin-reserve executor/src/validate/pfc/reserve.rs ValidatedPayload.payload_valid \
    'if next < consumed {' 'if next <= consumed {' 'omega could not prove the goal'
  mutate receiver-link executor/src/scalar/pfc/reception.rs ReceptionSwitchRead.locate_refines \
    'if id.0 == link.0 {' 'if id.0 != link.0 {' "Tactic \`rfl\` failed"
  # A frame at a host changes the controllers of its own class, and it reports the end of the last pause.
  mutate host-class executor/src/scalar/pfc/reception.rs ReceptionHost.host_refines \
    '    commit(&mut sets[class], &change.record);
    (change.record, change.released)' \
    '    commit(&mut sets[0], &change.record);
    (change.record, change.released)' ''
  mutate host-release executor/src/scalar/pfc/reception.rs ReceptionHost.host_refines \
    '    (change.record, change.released)' '    (change.record, true)' ''
fi

if [[ $group_to_test == all || $group_to_test == switch ]]; then
  # Count each port which asks on this link and priority.
  mutate request-priority executor/src/adaptive.rs Requests.port_asks_refines \
    'state.ingresses[j].pause_asserted[priority]' 'state.ingresses[j].pause_asserted[0]' 'unsolved goals'
  mutate request-extra executor/src/adaptive.rs Requests.pause_requests_refines \
    'let mut requests = 0;' 'let mut requests = 1;' 'Type mismatch'
  mutate open-class executor/src/scalar/pfc/order.rs SwitchGate.open_refines \
    'Some(sets) => sets[p].len() == 0,' 'Some(sets) => sets[p].len() != 0,' 'unsolved goals'
  egress=executor/src/scalar/pfc/egress.rs
  mutate byte-charge "$egress" SwitchCharge.charge_refines \
    '.checked_add(packet.size_bytes)' '.checked_add(1)' 'Application type mismatch'
  mutate byte-drain "$egress" SwitchStart.start_refines \
    '.checked_sub(selected.packet.size_bytes)' '.checked_sub(1)' 'Application type mismatch'
  mutate child-clock "$egress" SwitchSuffix.pair \
    'time_ns: departure,' 'time_ns: delivery,' 'Application type mismatch'
fi

if [[ $group_to_test == all || $group_to_test == checkpoint ]]; then
  # A held pause must have at least one requester on this switch.
  mutate held-without-request executor/src/validate/control.rs ValidatedReconcile.consistent \
    'crate::adaptive::pause_requests(queues, ingress.controlled_link, priority)
                        == 0)' \
    'crate::adaptive::pause_requests(queues, ingress.controlled_link, priority)
                        == 1)' 'Application type mismatch'
  mutate idle-port executor/src/validate/pfc/ready.rs ReadyRefinement.missing_refines \
    'eligible && in_service.is_none() && !pending' 'eligible && in_service.is_none() && pending' \
    "Tactic \`rfl\` failed"
  scope=executor/src/validate/pfc/scope.rs
  mutate feedback-suffix "$scope" ScopeFirst.minimum_from \
    'if hop < first {' 'if hop > first {' 'omega could not prove the goal'
  mutate free-frontier "$scope" ScopeDrain.drain_refines \
    'if *degree == 0 {' 'if *degree != 0 {' 'unsolved goals'
fi
