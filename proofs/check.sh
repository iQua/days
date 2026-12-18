#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CI=true
bash ../lean/scripts/scan-proof-sources.sh Proof Audit.lean TestControl.lean CheckControl.lean \
  ../lean/KernelAudit.lean
./extract.sh
lake --no-cache build +Proof.Result +KernelAudit
lake env lean Audit.lean
lake env lean TestControl.lean

# The default Rust matrix does not require a built proof package.
if ! result=$(cargo test --locked -p days --test pfc_control -- --ignored --show-output); then
  echo "$result" >&2
  exit 1
fi
echo "$result"
grep -Eq '^PASS [1-9][0-9]* PFC control arrivals$' <<< "$result"

lake env leanchecker --fresh --verbose Proof.Result
echo "PASS fresh kernel replay of Proof.Result"
