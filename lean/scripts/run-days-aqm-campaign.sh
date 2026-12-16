#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"

cd "$lean_dir"
lake build days_aqm_check

# DAYS_AQM_CHECKER substitutes a drop-in checker (run-days-aqm-differential.sh).
checker="${DAYS_AQM_CHECKER:-$lean_dir/.lake/build/bin/days_aqm_check}"
fixture_dir="$lean_dir/fixtures/days/protocols"
failures=0
checked=0

for csv in "$fixture_dir"/aqm_*.csv; do
  expected="${csv%.csv}.expected"
  checked=$((checked + 1))
  expected_exit="$(sed -n '1s/^exit=//p' "$expected")"
  expected_output="$(sed '1d' "$expected")"

  set +e
  actual_output="$("$checker" "$csv" 2>&1)"
  actual_exit=$?
  set -e

  if [[ "$actual_exit" != "$expected_exit" || "$actual_output" != "$expected_output" ]]; then
    echo "fixture failed: $(basename "$csv")" >&2
    echo "expected exit: $expected_exit" >&2
    echo "actual exit:   $actual_exit" >&2
    echo "expected output: $expected_output" >&2
    echo "actual output:   $actual_output" >&2
    failures=$((failures + 1))
  else
    echo "ok: $(basename "$csv")"
  fi
done

echo "Days executor AQM campaign checks: $checked"

if [[ -z "${DAYS_AQM_CHECKER:-}" ]]; then
  cov_tmp="$(mktemp -d)"
  trap 'rm -rf "$cov_tmp"' EXIT
  for spec in \
    "aqm_executor_accept.csv:0:true:4:4:5" \
    "aqm_ramp_byte_overflow_executor_accept.csv:0:true:1:1:1" \
    "aqm_ramp_executor_accept.csv:0:true:40:40:6" \
    "aqm_roce_acks_compiled_executor_accept.csv:0:true:360:360:7" \
    "aqm_roce_acks_ramp_compiled_executor_accept.csv:0:true:25273:25273:10" \
    "aqm_mark_mutation_reject.csv:1:false:4:3:4"; do
    IFS=: read -r file exp_exit exp_accept exp_rows exp_proc exp_cov <<< "$spec"
    checked=$((checked + 1))
    cov_json="$cov_tmp/$file.json"
    set +e
    "$checker" --coverage-out "$cov_json" "$fixture_dir/$file" >/dev/null 2>&1
    actual_exit=$?
    set -e
    if [[ "$actual_exit" != "$exp_exit" ]] || ! python3 - "$cov_json" "$exp_accept" "$exp_rows" "$exp_proc" "$exp_cov" <<'PY'
import json, sys
path, accept, rows, proc, cov = sys.argv[1:]
d = json.load(open(path))
assert d["checker"] == "days_aqm_check", d
assert d["accept"] is (accept == "true"), d
assert d["stats"]["rows"] == int(rows), d
assert d["stats"]["processed_rows"] == int(proc), d
assert len(d["cover"]) == int(cov), d
if accept == "false":
    assert d.get("error"), d
PY
    then
      echo "coverage check failed: $file (exit=$actual_exit)" >&2
      failures=$((failures + 1))
    else
      echo "ok: $file coverage"
    fi
  done
fi

exit "$failures"
