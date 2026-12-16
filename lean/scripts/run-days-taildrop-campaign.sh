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
accepted=0
rejected=0

for csv in "$fixture_dir"/taildrop_*.csv; do
  [[ -e "$csv" ]] || continue
  [[ "$csv" == *.pfc.csv || "$csv" == *.fifo.csv ]] && continue
  args=("$csv")
  [[ -e "${csv%.csv}.pfc.csv" ]] && args+=(--pfc "${csv%.csv}.pfc.csv")
  [[ -e "${csv%.csv}.fifo.csv" ]] && args+=(--fifo "${csv%.csv}.fifo.csv")
  expected="${csv%.csv}.expected"
  if [[ ! -e "$expected" ]]; then
    echo "missing expected file: $expected" >&2
    failures=$((failures + 1))
    continue
  fi
  checked=$((checked + 1))
  expected_exit="$(sed -n '1s/^exit=//p' "$expected")"
  expected_output="$(sed '1d' "$expected")"
  if [[ "$expected_exit" == "0" ]]; then
    accepted=$((accepted + 1))
  else
    rejected=$((rejected + 1))
  fi

  set +e
  actual_output="$("$checker" taildrop "${args[@]}" 2>&1)"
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

if [[ "$accepted" -eq 0 || "$rejected" -eq 0 ]]; then
  echo "TailDrop campaign must have nonempty accepted ($accepted) and rejected ($rejected) cases" >&2
  exit 1
fi

echo "Days TailDrop campaign checks: $checked (accepted=$accepted, rejected=$rejected)"
exit "$failures"
