#!/usr/bin/env bash
# Measure Lean heartbeats in the collective checker's checkRows alone. Each pair uses
# the same scenario at two sizes. The heartbeat ratio must stay within twice the row
# ratio, and each input must meet the per-row cap.
#
# Scalar fixtures in lean/fixtures/days/protocols/budget/ from revision 26dc1d1:
# - collective_roce_ring_lossy_150000.csv uses configs/roce/roce_ring_lossy.toml at
#   150,000 B (1,073 rows). The 40,000 B run has 225 rows.
# - collective_ring_allreduce_lossy_100000.csv uses lossy_ring_config() from
#   tests/collective_certificates.rs at 100,000 B and duration 60.0 (1,027 rows).
#   The 20,000 B run has 220 rows.
# - collective_operations_a2a_uniform_roce_40000.csv uses two RoCE all-to-alls with
#   compute joins from tests/collective_operations.rs at 40,000 B (528 rows).
#   The 8,000 B run has 144 rows.
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"

cd "$lean_dir"
lake build days_collective_diff

diff_checker="$lean_dir/.lake/build/bin/days_collective_diff"
fixture_dir="$lean_dir/fixtures/days/protocols"
max_ratio_percent=200
max_per_row=200

status=0
# Heartbeats count allocations, so they miss a scan that allocates nothing (a find? over earlier
# rows). The shipped checker must also hold no whole-trace list scan: rows, previous rows and the
# canonical trace are walked only by `for` passes that build or read keyed state.
echo "== no whole-trace list scan in the shipped checker"
scan_pattern='\b(rows|previous|canonical)[[:space:]]*\.[[:space:]]*(find\?|filter|filterMap|any|all|count|contains|lookup|find)\b|for[[:space:]]+prior[[:space:]]+in'
if grep -nE "$scan_pattern" "$lean_dir/LeanGuard/Days/CollectiveEventLog.lean"; then
  echo "SCAN AUDIT FAILED: a whole-trace list scan in LeanGuard/Days/CollectiveEventLog.lean" >&2
  status=1
fi
echo "== RoCE lossy ring"
"$diff_checker" budget "$max_ratio_percent" "$max_per_row" \
  "$fixture_dir/collective_roce_ring_lossy_executor_accept.csv" \
  "$fixture_dir/budget/collective_roce_ring_lossy_150000.csv" || status=1
echo "== TCP lossy ring"
"$diff_checker" budget "$max_ratio_percent" "$max_per_row" \
  "$fixture_dir/collective_ring_allreduce_lossy_executor_accept.csv" \
  "$fixture_dir/budget/collective_ring_allreduce_lossy_100000.csv" || status=1
echo "== RoCE all-to-all joins"
"$diff_checker" budget "$max_ratio_percent" "$max_per_row" \
  "$fixture_dir/collective_operations_a2a_uniform_roce_executor_accept.csv" \
  "$fixture_dir/budget/collective_operations_a2a_uniform_roce_40000.csv" || status=1
exit "$status"
