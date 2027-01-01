#!/usr/bin/env bash
# Run one semantic mutation or the entire R26 per-packet spraying suite.
# Each mutant must change the re-extracted Lean program and fail its named proof.
set -euo pipefail
if [[ $# == 0 ]]; then
  failed=0
  for case_name in permute_epoch omit_channel feedback_skip saturated_cmp gbn_admit reply_direction static_gbn; do
    "$0" "$case_name" || failed=1
  done
  exit $failed
fi

case "$#:$1" in
  1:permute_epoch|1:omit_channel|1:feedback_skip|1:saturated_cmp|1:gbn_admit|1:reply_direction|1:static_gbn) group=Time ;;
  *) echo "usage: $0 [permute_epoch|omit_channel|feedback_skip|saturated_cmp|gbn_admit|reply_direction|static_gbn]" >&2; exit 2 ;;
esac

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" "$group" Spray
core=executor/src/spray.rs
val=executor/src/validate/spray.rs

case "$1" in
  static_gbn)
    mutate static_gbn "$val" Admit.validate_static_neighbor \
      'if matches!(config.mode, SprayMode::Static) && sf.plb.is_none() {' \
      'if matches!(config.mode, SprayMode::Static) && sf.plb.is_none() && !is_roce_gbn {' 'unsolved goals' ;;
  reply_direction)
    mutate reply_direction "$core" Path.slots_refines \
      'if reply { (dst, src) } else { (src, dst) }' \
      'if reply { (src, dst) } else { (dst, src) }' '' ;;
  permute_epoch)
    mutate permute_epoch "$core" Permute.permute_refines \
      '    let epoch = j / d;
    let i = (j % d) as u32;
    let (b, desc) = epoch_params(seed, key, domain, epoch);' \
      '    let epoch = 0_u64;
    let i = (j % d) as u32;
    let (b, desc) = epoch_params(seed, key, domain, epoch);' '' ;;
  omit_channel)
    mutate omit_channel "$core" Channels.collect_pair_forward_hops_covers_all_ranks \
      '            out.push((l2, Some(l3)));' \
      '            // omitted candidate core hop' '' ;;
  feedback_skip)
    mutate feedback_skip "$core" Feedback.feedback_select_refines \
      '        if fb.blocked_until[ev as usize] == 0 {' \
      '        if step == 0 {' '' ;;
  saturated_cmp)
    mutate saturated_cmp "$core" Feedback.is_saturated_refines \
      '    (blocked_count as u64) * 100 >= (entropy_count as u64) * (saturated_pct as u64)' \
      '    (blocked_count as u64) * 100 > (entropy_count as u64) * (saturated_pct as u64)' '' ;;
  gbn_admit)
    mutate gbn_admit "$val" Admit.validate_flow_spray_state_refuses_gbn \
      '    if is_roce_gbn {' \
      '    if is_roce_gbn && !route_is_empty {' 'unsolved goals' ;;
esac
