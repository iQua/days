#!/usr/bin/env bash
# PFC uses the same extracted event and time definitions as the executor.
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Pfc

switch=executor/src/scalar/pfc/threshold.rs
mutate capacity "$switch" ThresholdMonitor.arrive_refines \
  'if depth > ingress.buffer_capacity_bytes[p]' 'if depth >= ingress.buffer_capacity_bytes[p]' \
  "Tactic \`rewrite\` failed"
mutate frame-size "$switch" ThresholdDelivery.deliver_refines \
  'size_bytes: 64,' 'size_bytes: 65,' 'Application type mismatch'
mutate pause-gate executor/src/scalar/pfc/park.rs Park.tick_refines \
  'Gate::Controllers(0) => return None,' 'Gate::Controllers(1) => return None,' 'unsolved goals'
mutate release-tie executor/src/validate/control.rs InFlightRefinement.checked_refines \
  'self.before_ns <= controller_free' 'self.before_ns < controller_free' \
  'omega could not prove the goal'
