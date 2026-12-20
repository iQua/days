#!/usr/bin/env bash
# Change one shipped residency or association-list expression at a time. Only the named
# PacketStore proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:|1:residency|1:assoc) ;;
  *) echo "usage: $0 [residency|assoc]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time PacketStore
residency=executor/src/scalar/residency.rs
store=executor/src/packet_store.rs

if [[ $selected == all || $selected == residency ]]; then
  mutate start-step "$residency" Residency.start_refines \
    '.checked_add(1)' '.checked_add(2)' 'unsolved goals'
  mutate release-both "$residency" Residency.finish_refines \
    '(packet.terminal || partitioned)' '(packet.terminal && partitioned)' 'unsolved goals'
  mutate drop-unmarked "$residency" Residency.terminal_refines \
    'packet.terminal = true;' 'packet.terminal = false;' 'unsolved goals'
  mutate enter-busy "$residency" Residency.enter_refines \
    'transmitters: 0,' 'transmitters: 1,' 'unsolved goals'
fi

if [[ $selected == all || $selected == assoc ]]; then
  mutate keep-hole "$store" Assoc.assoc_remove \
    'self.0[index] = self.0[last];' 'self.0[last] = self.0[index];' 'unsolved goals'
fi
