#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time

mutate bits-per-byte executor/src/time.rs Link.bits_val \
  'BITS_PER_BYTE: u128 = 8;' 'BITS_PER_BYTE: u128 = 7;' "Tactic \`rfl\` failed"
mutate propagation executor/src/time.rs Link.link_arrival_time_ns_refines \
  'time_ns.checked_add(propagation_ns)' 'time_ns.checked_sub(propagation_ns)' 'Tactic '
