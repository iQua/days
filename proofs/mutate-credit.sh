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
    'omega could not prove the goal'
  mutate release-late-batch "$credit" Release.release_refines \
    'if ingress.pending_return_units >= ingress.coalesce_units || ingress.occupancy_units == 0 {' \
    'if ingress.pending_return_units > ingress.coalesce_units || ingress.occupancy_units == 0 {' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == service ]]; then
  mutate start-forget-busy "$credit" Start.start_refines \
    '    *busy = Some(id);' '    *busy = None;' \
    'unsolved goals'
  # The credit may be just enough for the packet.
  mutate next-exact "$credit" Next.decide_fit \
    'credit.available_credits >= credit.packet_units(winner.size_bytes)' \
    'credit.available_credits > credit.packet_units(winner.size_bytes)' ''
  # The price of a host's next packet is that of the packet which the sender builds.
  mutate price-go-back-n "$credit" HostReady.go_back_n_price \
    'crate::roce::packet_size(sender, sender.next_psn)' 'crate::roce::packet_size(sender, sender.snd_una)' ''
  mutate next-empty-pool "$credit" Next.next_head \
    'if credit.available_credits == 0 {' 'if credit.available_credits == 1 {' \
    'unsolved goals'
fi
if [[ $selected == all || $selected == arrival ]]; then
  mutate arrival-wake-exact "$credit" Arrival.accepted \
    'Some(credit) if credit.available_credits < credit.packet_units(bytes) => Wake::None,' \
    'Some(credit) if credit.available_credits <= credit.packet_units(bytes) => Wake::None,' \
    'omega could not prove the goal'
fi
