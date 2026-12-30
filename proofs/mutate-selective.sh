#!/usr/bin/env bash
# Run one semantic mutation or the entire selective recovery suite.
# Each mutant must change the re-extracted Lean program and fail its named proof.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  for case_name in sack_or frontier_mtu targeted_nack stale_timer retry_limit backoff overflow nack_retry \
    header_received stale_blame fixed_header_size; do
    "$0" "$case_name" || failed=1
  done
  exit $failed
fi

case "$#:$1" in
  1:sack_or|1:frontier_mtu|1:targeted_nack|1:stale_timer|1:retry_limit|1:backoff|1:overflow|1:nack_retry) group=Time ;;
  1:header_received|1:stale_blame|1:fixed_header_size) group=Time ;;
  *) echo "usage: $0 [sack_or|frontier_mtu|targeted_nack|stale_timer|retry_limit|backoff|overflow|nack_retry|header_received|stale_blame|fixed_header_size]" >&2; exit 2 ;;
esac

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" "$group" Selective
core=executor/src/roce_selective.rs
selective=executor/src/scalar/selective.rs
host=executor/src/scalar/host.rs
validate=executor/src/validate/selective.rs

case "$1" in
  backoff)
    mutate backoff "$core" Repairs.selective_deadline_refines \
      'match base.checked_mul(1_u64 << retries) {' \
      'match base.checked_mul(1_u64) {' '' ;;
  overflow)
    mutate overflow "$core" Repairs.selective_deadline_refines \
      '        None => u64::MAX,' '        None => 0,' '' ;;
  nack_retry)
    mutate nack_retry "$core" Apply.nack_applied \
      '    selective.pending_repair_count += 1;' \
      '    selective.pending_repair_count += 1;
    selective.retry_count += 1;' '`simp` made no progress' ;;
  header_received)
    mutate header_received "$selective" Trim.trimmed_reply_refines \
      'TrimmedAnswer::Nack(nack) => {' \
      'TrimmedAnswer::Nack(nack) => {
            if let Some((receiver, _)) = find_receiver_mut(&mut state.roce_selective, packet.flow) {
                let ord = header.psn / receiver.mtu_bytes;
                let _ = crate::roce_selective::ring_set(&mut receiver.received, ord);
            }' 'Tactic `rcases` failed' ;;
  stale_blame)
    mutate stale_blame "$host" Trim.trim_blame_refines \
      'Ok(crate::trim::blames_path(' \
      'Ok(matches!(header.reason, crate::RoceNackReason::Trimmed) || crate::trim::blames_path(' 'unsolved goals' ;;
  fixed_header_size)
    mutate fixed_header_size "$validate" Admit.validate_selective_packet_admits_header \
      'config.size_bytes.min(pacer.total_bytes - header.psn)' 'config.size_bytes' 'Type mismatch' ;;
  sack_or)
    mutate sack_or "$core" Ring.ring_or_sack_refines \
      'acked[w0] |= lo_mask;' 'acked[w0] = lo_mask;' '' ;;
  frontier_mtu)
    mutate frontier_mtu "$core" Receiver.receive_selective_refines \
      'let advance = receiver.expected_psn - old_psn;' \
      'let advance = if ord == expected { mtu } else { 0 };' '' ;;
  targeted_nack)
    mutate targeted_nack "$core" Apply.nack_applied \
      'let _ = ring_set(&mut selective.pending_repairs, target_ord);' \
      'let _ = ring_set(&mut selective.pending_repairs, selective.una_ord);' 'Application type mismatch' ;;
  stale_timer)
    mutate stale_timer "$core" Repairs.live_selective_timeout_refines \
      '&& selective.active_timer_generation == selective.timer_generation' \
      '&& selective.active_timer_generation <= selective.timer_generation' '' ;;
  retry_limit)
    mutate retry_limit "$core" Repairs.apply_selective_timeout_full \
      '    if selective.retry_count >= selective.retry_limit {' \
      '    if selective.retry_count > selective.retry_limit {' '' ;;
esac
