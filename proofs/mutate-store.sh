#!/usr/bin/env bash
# Change one shipped residency or association-list expression at a time. Only the named
# PacketStore proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:|1:residency|1:assoc|1:slab) ;;
  *) echo "usage: $0 [residency|assoc|slab]" >&2; exit 2 ;;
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
  # A fresh entry has no original length saved from an earlier cut.
  mutate enter-saved "$residency" Residency.enter_refines \
    'before_trim: 0,' 'before_trim: 1,' 'unsolved goals'
fi

if [[ $selected == all || $selected == assoc ]]; then
  mutate keep-hole "$store" Assoc.assoc_remove \
    'self.0[index] = self.0[last];' 'self.0[last] = self.0[index];' 'unsolved goals'
fi

# The slab: any proof error in the named theorem counts (the reason prefix is empty).
if [[ $selected == all || $selected == slab ]]; then
  mutate shift-zero "$store" Index.remove_loop_spec \
    'if to_home == 0 || to_home > to_next {' 'if to_home > to_next {' ''
  mutate shift-copy "$store" Index.remove_loop_spec \
    'self.buckets[hole] = self.buckets[next];' 'self.buckets[next] = self.buckets[hole];' ''
  mutate probe-step "$store" Index.find_loop_spec \
    'return Some(index);
            }
            index = (index + 1) & mask;' 'return Some(index);
            }
            index = (index + 2) & mask;' ''
  mutate grow-shift "$store" Index.grow_spec \
    'self.shift -= 1;' 'self.shift -= 2;' ''
  mutate grow-limit "$store" Index.grow_full \
    'LARGEST_GROWN: usize = 0x4000_0000;' 'LARGEST_GROWN: usize = 0x8000_0000;' ''
  mutate free-head "$store" Slab.slab_remove \
    'self.free = slot;' 'self.free = NO_SLOT;' ''
fi
