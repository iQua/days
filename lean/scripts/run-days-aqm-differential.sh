#!/usr/bin/env bash
# Differential test of the Days AQM checker. The keyed continuity check and
# the test-only list-scan reference (LeanGuard/Days/Test/AqmReference.lean) must return the same
# result on every case of the Days AQM campaign, run through the drop-in differential checker
# (exit 3 on any disagreement), and on a generated mutation set from fixed seeds. Extra AQM CSVs
# given as arguments join the generated set.
#
# An example extra input, aqm_red_fattree4_executor_accept.csv, takes the first 1,000
# rows (39 RED queues) of aqm_transitions_csv from a Scalar run at 26dc1d1 on
# configs/fattree.toml with k = 4, 16 flows, a 20-packet capacity and 10 us arrivals
# for 20 ms. All packets are PacketDistribution data packets, so set `packet_kind` to `data`.
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"

cd "$lean_dir"
lake build days_aqm_diff

diff_checker="$lean_dir/.lake/build/bin/days_aqm_diff"
fixture_dir="$lean_dir/fixtures/days/protocols"

echo "== Days AQM campaign through the differential checker"
DAYS_AQM_CHECKER="$diff_checker" bash "$script_dir/run-days-aqm-campaign.sh"

echo "== generated mutation set"
status=0
for seed in 1 2; do
  "$diff_checker" mutate "$seed" 30 "$fixture_dir"/aqm_*.csv "$@" || status=$?
done
exit "$status"
