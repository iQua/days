#!/usr/bin/env bash
# Change one shipped TCP controller expression at a time. Only the named TCP proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:|1:reno|1:cubic|1:control) ;;
  *) echo "usage: $0 [reno|cubic|control]" >&2; exit 2 ;;
esac
selected=${1-all}

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Tcp
tcp=executor/src/tcp.rs

if [[ $selected == all || $selected == reno ]]; then
  mutate reno-credit "$tcp" Reno.count_loop \
    'while self.ca_credit >= self.cwnd_bytes.max(1) {' \
    'while self.ca_credit > self.cwnd_bytes.max(1) {' 'unsolved goals'
  mutate partial-ack "$tcp" Reno.deflate_eq \
    'let debit = if acked >= segment {' 'let debit = if acked > segment {' "Tactic \`rfl\` failed"
fi

if [[ $selected == all || $selected == cubic ]]; then
  mutate cubic-beta "$tcp" Loss.reduce_eq \
    'mul_ratio(flight, 7, 10).max(2 * CUBIC_WINDOW_SCALE)' \
    'mul_ratio(flight, 8, 10).max(2 * CUBIC_WINDOW_SCALE)' "Tactic \`rfl\` failed"
  mutate cubic-alpha "$tcp" Cubic.grow_eq \
    '(9, 17)' '(9, 16)' '`simp` made no progress'
  mutate cubic-root "$tcp" Root.k_loop \
    'if middle_wide * middle_wide * middle_wide <= radicand {' \
    'if middle_wide * middle_wide * middle_wide < radicand {' '`simp` made no progress'
  mutate rto-variation "$tcp" Rto.rto_core \
    '(u128::from(*rtt_var_ns) * 3 + u128::from(deviation)) / 4' \
    '(u128::from(*rtt_var_ns) * 3 + u128::from(deviation)) / 8' "Tactic \`rfl\` failed"
fi

if [[ $selected == all || $selected == control ]]; then
  mutate dup-threshold "$tcp" Control.dup_ack_refines \
    '} else if duplicate_acks == 3 && self.recovery_high_sequence() == 0 {' \
    '} else if duplicate_acks == 2 && self.recovery_high_sequence() == 0 {' 'unsolved goals'
  mutate recovery-clear "$tcp" Control.new_ack_refines \
    'if high != 0 && acknowledgment > high {' 'if high != 0 && acknowledgment >= high {' \
    'Type mismatch'
fi
