#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"

cd "$lean_dir"
lake build days_mechanisms_check

checker="$lean_dir/.lake/build/bin/days_mechanisms_check"
fixture_dir="$lean_dir/fixtures/days/protocols"
failures=0
checked=0

for mechanism in rate pfc drr wrr wfq fifo; do
  for csv in "$fixture_dir"/"${mechanism}"_*.csv; do
    [[ -e "$csv" ]] || continue
    # The scheduler checker reads each .pfc.csv companion with its primary fixture.
    [[ "$csv" == *.pfc.csv ]] && continue
    companion=()
    [[ -e "${csv%.csv}.pfc.csv" ]] && companion=("${csv%.csv}.pfc.csv")
    expected="${csv%.csv}.expected"
    checked=$((checked + 1))
    expected_exit="$(sed -n '1s/^exit=//p' "$expected")"
    expected_output="$(sed '1d' "$expected")"

    set +e
    actual_output="$("$checker" "$mechanism" "$csv" ${companion[@]+"${companion[@]}"} 2>&1)"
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

    cov_expected="${csv%.csv}.coverage.expected"
    if [[ -f "$cov_expected" ]]; then
      coverage="$(mktemp -p "$lean_dir")"
      checked=$((checked + 1))
      set +e
      "$checker" --coverage-out "$coverage" "$mechanism" "$csv" ${companion[@]+"${companion[@]}"} >/dev/null 2>&1
      cov_exit=$?
      set -e
      expected_coverage="$(<"$cov_expected")"
      actual_coverage="$(<"$coverage")"
      if [[ "$cov_exit" != "$expected_exit" || "$expected_coverage" != "$actual_coverage" ]]; then
        echo "coverage fixture failed: $(basename "$csv")" >&2
        echo "expected coverage: $expected_coverage" >&2
        echo "actual coverage:   $actual_coverage" >&2
        failures=$((failures + 1))
      else
        echo "ok: $(basename "$csv") coverage"
      fi
      rm -f "$coverage"
    fi
  done
done

echo "Days executor stateful mechanism campaign checks: $checked"
exit "$failures"
