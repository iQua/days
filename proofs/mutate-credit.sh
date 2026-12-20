#!/usr/bin/env bash
# Each edit must reach the kernel-checked live code and fail in its own theorem.
set -euo pipefail
case "$#:${1-}" in
  0:|1:return|1:service|1:arrival) ;;
  *) echo "usage: $0 [return|service|arrival]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Credit
credit=executor/src/scalar/credit.rs

if [[ $selected == all || $selected == return ]]; then
  mutate refund-short-of-grant "$credit" Refund.refund_refines \
    'if updated > egress.initial_credits {' 'if updated >= egress.initial_credits {' \
    'unsolved goals'
  mutate release-late-batch "$credit" Release.release_refines \
    'if ingress.pending_return_units >= ingress.coalesce_units || ingress.occupancy_units == 0 {' \
    'if ingress.pending_return_units > ingress.coalesce_units || ingress.occupancy_units == 0 {' \
    'unsolved goals'
  mutate wake-strict "$credit" Wake.loop \
    'if credit.available_credits >= needed {' 'if credit.available_credits > needed {' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == service ]]; then
  mutate start-refuse-exact "$credit" Start.start_refines \
    'if credit.available_credits < needed {' 'if credit.available_credits <= needed {' \
    'unsolved goals'
  mutate next-empty-pool "$credit" Next.next_head \
    'if credit.available_credits == 0 {' 'if credit.available_credits == 1 {' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == arrival ]]; then
  mutate arrival-wake-exact "$credit" Arrival.accepted \
    'Some(credit) if credit.available_credits < credit.packet_units(bytes) => Wake::None,' \
    'Some(credit) if credit.available_credits <= credit.packet_units(bytes) => Wake::None,' \
    'unsolved goals'
fi
