#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"

cd "$lean_dir"
lake build days_dcqcn_check

checker="$lean_dir/.lake/build/bin/days_dcqcn_check"
fixture_dir="$lean_dir/fixtures/days/protocols"
failures=0
checked=0

check_case() {
  local label="$1"
  local csv="$2"
  local expected_exit="$3"
  local expected_output="$4"
  checked=$((checked + 1))

  set +e
  actual_output="$("$checker" "$csv" 2>&1)"
  actual_exit=$?
  set -e

  if [[ "$actual_exit" != "$expected_exit" || "$actual_output" != "$expected_output" ]]; then
    echo "fixture failed: $label" >&2
    echo "expected exit: $expected_exit" >&2
    echo "actual exit:   $actual_exit" >&2
    echo "expected output: $expected_output" >&2
    echo "actual output:   $actual_output" >&2
    failures=$((failures + 1))
  else
    echo "ok: $label"
  fi
}

for csv in "$fixture_dir"/dcqcn_*_accept.csv; do
  expected="${csv%.csv}.expected"
  expected_exit="$(sed -n '1s/^exit=//p' "$expected")"
  expected_output="$(sed '1d' "$expected")"
  check_case "$(basename "$csv")" "$csv" "$expected_exit" "$expected_output"
done

campaign_tmp="$(mktemp -d)"
campaign_case="$campaign_tmp/mutated.csv"
trap 'rm -rf "$campaign_tmp"' EXIT

mutate_case() {
  local label="$1"
  local source="$2"
  local program="$3"
  local expected_output="$4"
  local expected_exit="${5:-1}"
  awk -F, -v OFS=, "$program" "$source" > "$campaign_case"
  check_case "$label" "$campaign_case" "$expected_exit" "$expected_output"
}

# Mellanox-form controller columns (schema in days-gpu/plans/briefs/p16/dcqcn-schema.md):
# 1 time_ns, 2 event_phase, 3 origin node, 6 flow_id, 7 kind, 8 bound_ns, 9 frozen,
# 10-12 counts, 18 g_q63, 19 alpha_interval_ns, 24-34 before state (24 alpha_q63, 25 current,
# 26 target), 35-45 after state (35 alpha_q63, 36 current, 38 next_alpha, 39 next_decrease,
# 41 stage, 44 decrease_pending).
qp="$fixture_dir/dcqcn_qp_timeout_accept.csv"
ticks="$fixture_dir/dcqcn_single_flow_ticks_accept.csv"
coincident="$fixture_dir/dcqcn_coincident_prefix_accept.csv"

# awk computes in doubles, so Q63 values (above 2^53) are mutated as strings: the last digit
# moves by one modulo 10.
mutate_case "alpha-last-digit" "$qp" \
  'NR == 4 { n = length($35); $35 = substr($35, 1, n - 1) ((substr($35, n) + 1) % 10) } { print }' \
  'REJECT: line 4: DCQCN after-state mismatch'
mutate_case "missing-alpha-tick" "$qp" \
  'NR == 4 { $38 = $38 - $19 } { print }' \
  'REJECT: line 4: DCQCN after-state mismatch'
mutate_case "decrease-grid-without-one-ns" "$qp" \
  'NR == 2 { $39 = $39 - 1 } { print }' \
  'REJECT: line 2: DCQCN after-state mismatch'
mutate_case "skipped-cut" "$qp" \
  'NR == 3 { $36 = $25; $44 = 1 } { print }' \
  'REJECT: line 3: DCQCN after-state mismatch'
mutate_case "increase-average-off-by-one" "$qp" \
  'NR == 6 { $36 = $36 + 1 } { print }' \
  'REJECT: line 6: DCQCN after-state mismatch'
mutate_case "tick-reads-stale-rate" "$ticks" \
  'NR == 8 { $36 = $25 } { print }' \
  'REJECT: line 8: DCQCN after-state mismatch'
mutate_case "counts-mismatch" "$coincident" \
  'NR == 6 { $11 = $11 + 1 } { print }' \
  'REJECT: line 6: DCQCN transition counts mismatch'
mutate_case "wrong-bound" "$qp" \
  'NR == 3 { $8 = $8 + 1 } { print }' \
  'REJECT: line 3: DCQCN bound is not the event time (arrival) or the next nanosecond (timer)'
mutate_case "feedback-on-frozen" "$qp" \
  'NR == 4 { $9 = 1 } { print }' \
  'REJECT: line 4: DCQCN feedback on a frozen controller'
mutate_case "echo-after-completion" "$qp" \
  '{ print } END { $1 = $1 + 1; $2 = 0; $7 = "feedback"; $8 = $1; $9 = 0; for (i = 24; i <= 34; i++) $i = $(i + 11); print }' \
  "REJECT: line $(( $(wc -l < "$qp") + 1 )): DCQCN row after the freeze of source (node_id=2, flow_id=1)"
mutate_case "feedback-phase" "$qp" \
  'NR == 4 { $2 = 1; $8 = $1 + 1 } { print }' \
  'REJECT: line 4: DCQCN feedback must be an arrival (phase 0)'
mutate_case "tick-phase" "$ticks" \
  'NR == 4 { $2 = 0; $8 = $1 } { print }' \
  'REJECT: line 4: DCQCN pacing tick must have phase 1'
mutate_case "advance-without-instant" "$ticks" \
  'NR == 2 { $7 = "advance" } { print }' \
  'REJECT: line 2: DCQCN advance row applied no rate instant and froze nothing'
mutate_case "duplicate-key-flow" "$coincident" \
  'NR == 2 { print } { print }' \
  'REJECT: line 3: duplicate or backward (event key, flow)'
mutate_case "backward-key" "$qp" \
  'NR == 3 { $1 = 600000 } { print }' \
  'REJECT: line 3: duplicate or backward (event key, flow)'
mutate_case "config-splice" "$qp" \
  'NR == 5 { $19 = $19 + 1 } { print }' \
  'REJECT: line 5: DCQCN config discontinuity for source (node_id=2, flow_id=1)'
mutate_case "state-splice" "$qp" \
  'NR == 5 { n = length($24); $24 = substr($24, 1, n - 1) ((substr($24, n) + 1) % 10) } { print }' \
  'REJECT: line 5: DCQCN state discontinuity for source (node_id=2, flow_id=1)'
mutate_case "initial-not-pristine" "$ticks" \
  'NR == 2 { $24 = 1 } { print }' \
  'REJECT: line 2: DCQCN first state is not pristine for source (node_id=0, flow_id=0)'
mutate_case "u64-parser-bound" "$ticks" \
  'NR == 2 { $3 = "18446744073709551616" } { print }' \
  "line 2: value exceeds u64: '18446744073709551616'" 2
mutate_case "invalid-g" "$ticks" \
  'NR == 2 { $18 = "9223372036854775809" } { print }' \
  'REJECT: line 2: invalid DCQCN configuration'
mutate_case "stage-above-saturation" "$qp" \
  'NR == 8 { $41 = 3 } { print }' \
  'REJECT: line 8: invalid DCQCN after-state'
mutate_case "rate-below-floor" "$qp" \
  'NR == 3 { $36 = 1 } { print }' \
  'REJECT: line 3: invalid DCQCN after-state'

# --- Trace mode: the CNP join for unreliable flows ---------------------------------------------
# dcqcn_cnp_join_<name>_accept.{dcqcn,cnp}.csv: the DCQCN log and the CNP arrivals
# (dcqcn_cnp_arrivals_csv) of one Scalar run (days-gpu evidence/P16/dcqcn-impl/tooling/
# p16_cnp_csvs.rs): single_flow (2 live CNPs), dcqcn_mlx_blocked before 1.8 ms (18 live), the unreliable
# coincident image before 2.05 ms (its freezes at 1,999,000 ns, then 7 ignored CNPs), and
# dcqcn_multi (all 195 CNPs after the freezes, ignored). A CNP at or before its flow's freeze is
# exactly one feedback row at its time; every unreliable feedback row is such a CNP.
trace_case() {
  local label="$1"
  local dcqcn="$2"
  local cnp="$3"
  local expected_exit="$4"
  local expected_output="$5"
  checked=$((checked + 1))
  set +e
  actual_output="$("$checker" trace "$dcqcn" "$cnp" 2>&1)"
  actual_exit=$?
  set -e
  if [[ "$actual_exit" != "$expected_exit" || "$actual_output" != "$expected_output" ]]; then
    echo "fixture failed: $label" >&2
    echo "expected exit: $expected_exit" >&2
    echo "actual exit:   $actual_exit" >&2
    echo "expected output: $expected_output" >&2
    echo "actual output:   $actual_output" >&2
    failures=$((failures + 1))
  else
    echo "ok: $label"
  fi
}
join() { echo "$fixture_dir/dcqcn_cnp_join_$1_accept.$2.csv"; }
trace_case "cnp-join/t26" "$(join single_flow dcqcn)" "$(join single_flow cnp)" 0 "ACCEPT"
for name in blocked_prefix coincident_prefix multi; do
  trace_case "cnp-join/$name" "$(join "$name" dcqcn)" "$(join "$name" cnp)" 0 "ACCEPT"
done
cnp_case="$campaign_tmp/cnp.csv"
# mutate_cnp <label> <name> <awk program on the CNP log> <expected REJECT line>
mutate_cnp() {
  awk -F, -v OFS=, "$3" "$(join "$2" cnp)" > "$cnp_case"
  trace_case "cnp-join/$1" "$(join "$2" dcqcn)" "$cnp_case" 1 "$4"
}
# The line of the first feedback row of a log (a dropped CNP leaves it unmatched).
first_feedback() {
  awk -F, 'NR == 1 { for (i = 1; i <= NF; i++) c[$i] = i; next } $c["kind"] == "feedback" { print NR; exit }' "$(join "$1" dcqcn)"
}
mutate_cnp "t26-cnp-dropped" single_flow 'NR != 2 { print }' \
  "REJECT: dcqcn: line $(first_feedback single_flow): DCQCN feedback row of unreliable flow 0 with no CNP arrival at its time"
mutate_cnp "t26-cnp-without-row" single_flow '{ print } END { print 10859, 0, 999999 }' \
  'REJECT: cnp: line 4: CNP arrival at 10859 before the freeze of flow 0 has no DCQCN feedback row'
mutate_cnp "blocked-cnp-dropped" blocked_prefix 'NR != 2 { print }' \
  "REJECT: dcqcn: line $(first_feedback blocked_prefix): DCQCN feedback row of unreliable flow $(awk -F, 'NR == 2 { print $2 }' "$(join blocked_prefix cnp)") with no CNP arrival at its time"
mutate_cnp "blocked-cnp-one-ns-late" blocked_prefix 'NR == 2 { $1 += 1 } { print }' \
  "REJECT: cnp: line 2: CNP arrival at $(( $(awk -F, 'NR == 2 { print $1 }' "$(join blocked_prefix cnp)") + 1 )) before the freeze of flow $(awk -F, 'NR == 2 { print $2 }' "$(join blocked_prefix cnp)") has no DCQCN feedback row"
mutate_cnp "coincident-cnp-of-a-flow-without-ticks" coincident_prefix 'NR == 2 { $2 = 7 } { print }' \
  'REJECT: cnp: line 2: CNP arrival for flow 7, which has no DCQCN tick rows (not an unreliable DCQCN flow)'
mutate_cnp "multi-ignored-cnp-moved-before-the-freeze" multi 'NR == 2 { $1 = 100 } { print }' \
  "REJECT: cnp: line 2: CNP arrival at 100 before the freeze of flow $(awk -F, 'NR == 2 { print $2 }' "$(join multi cnp)") has no DCQCN feedback row"

# --- Coverage JSON checks (--coverage-out in single-file and trace modes) ------------------------
check_coverage() {
  local label="$1"
  local exp_exit="$2"
  local exp_accept="$3"
  local exp_rows="$4"
  local exp_proc="$5"
  local exp_cov="$6"
  shift 6
  checked=$((checked + 1))
  local cov_json="$campaign_tmp/${label//\//_}.json"
  set +e
  "$checker" --coverage-out "$cov_json" "$@" >/dev/null 2>&1
  local actual_exit=$?
  set -e
  if [[ "$actual_exit" != "$exp_exit" ]] || ! python3 - "$cov_json" "$exp_accept" "$exp_rows" "$exp_proc" "$exp_cov" <<'PY'
import json, sys
path, accept, rows, proc, cov = sys.argv[1:]
d = json.load(open(path))
assert d["checker"] == "days_dcqcn_check", d
assert d["accept"] is (accept == "true"), d
assert d["stats"]["rows"] == int(rows), d
assert d["stats"]["processed_rows"] == int(proc), d
assert len(d["cover"]) == int(cov), d
if accept == "false":
    assert d.get("error"), d
PY
  then
    echo "coverage check failed: $label (exit=$actual_exit)" >&2
    failures=$((failures + 1))
  else
    echo "ok: coverage/$label"
  fi
}

check_coverage "t26-single" 0 true 22 22 9 "$ticks"
check_coverage "qp-timeout" 0 true 33 33 14 "$qp"
check_coverage "coincident-prefix" 0 true 40 40 13 "$coincident"
check_coverage "trace-blocked" 0 true 3618 3618 9 trace "$(join blocked_prefix dcqcn)" "$(join blocked_prefix cnp)"
check_coverage "trace-coincident" 0 true 4042 4042 16 trace "$(join coincident_prefix dcqcn)" "$(join coincident_prefix cnp)"
check_coverage "trace-multi" 0 true 400 400 2 trace "$(join multi dcqcn)" "$(join multi cnp)"
awk -F, -v OFS=, 'NR == 4 { $9 = 1 } { print }' "$qp" > "$campaign_case"
check_coverage "reject-feedback-frozen" 1 false 33 3 6 "$campaign_case"
awk -F, -v OFS=, 'NR != 2 { print }' "$(join single_flow cnp)" > "$cnp_case"
check_coverage "trace-reject-cnp-dropped" 1 false 22 22 9 trace "$(join single_flow dcqcn)" "$cnp_case"

echo "Days exact-integer DCQCN (Mellanox form, P16) campaign checks: $checked"
exit "$failures"
