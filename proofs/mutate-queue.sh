#!/usr/bin/env bash
# Change one shipped admission expression at a time. Only the named queue proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:|1:taildrop|1:ramp) ;;
  *) echo "usage: $0 [taildrop|ramp]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Queue
scalar=executor/src/scalar.rs
ramp=executor/src/ecn_ramp.rs

if [[ $selected == all || $selected == taildrop ]]; then
  mutate taildrop-capacity "$scalar" TailDrop.taildrop_action_refines \
    '|| capacity_packets != 0 && post_packets > capacity_packets' \
    '|| capacity_packets != 0 && post_packets >= capacity_packets' "${QUEUE_REASON_CAPACITY:-unsolved goals}"
  mutate taildrop-bytes "$scalar" TailDrop.taildrop_action_refines \
    'if queued_bytes.checked_add(packet_size_bytes).is_none()' \
    'if queued_bytes.checked_add(packet_size_bytes).is_some()' "${QUEUE_REASON_BYTES:-unsolved goals}"
  mutate mark-swap "$scalar" Scalar.scalar_refines \
    'EcnRampAction::Mark => QueueAdmissionAction::Mark,' \
    'EcnRampAction::Mark => QueueAdmissionAction::Enqueue,' "${QUEUE_REASON_SWAP:-unsolved goals}"
fi

if [[ $selected == all || $selected == ramp ]]; then
  mutate ramp-capacity "$ramp" Decision.decision_exact \
    'if depth > policy.capacity_bytes {' 'if depth >= policy.capacity_bytes {' \
    "${QUEUE_REASON_RAMP_CAPACITY:-unsolved goals}"
  mutate ramp-kmin "$ramp" Decision.decision_exact \
    'if !ecn_capable || depth < policy.kmin_bytes {' 'if !ecn_capable || depth <= policy.kmin_bytes {' \
    "${QUEUE_REASON_KMIN:-unsolved goals}"
  mutate ramp-shift "$ramp" Decision.decision_exact \
    '(u128::from(draw()) * span) >> 64 < bound' '(u128::from(draw()) * span) >> 63 < bound' \
    "${QUEUE_REASON_SHIFT:-unsolved goals}"
  mutate key-order "$ramp" Mix.key_refines \
    'mix(mix(mix(seed ^ ECN_RAMP_DOMAIN) ^ node) ^ queue)' \
    'mix(mix(mix(seed ^ ECN_RAMP_DOMAIN) ^ queue) ^ node)' "${QUEUE_REASON_KEY:-unsolved goals}"
  mutate step-pmax "$ramp" Policy.policy_check_refines \
    'if policy.kmin_bytes == policy.kmax_bytes && numerator != denominator {' \
    'if policy.kmin_bytes == policy.kmax_bytes && numerator == denominator {' \
    "${QUEUE_REASON_STEP:-unsolved goals}"
fi
