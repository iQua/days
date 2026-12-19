#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_BUILD_DIR
if [[ -e .lake/build || -e ../lean/.lake/build ]]; then
  # shellcheck source=snapshot.sh
  source ./snapshot.sh
  echo "Rebuilding project proofs in a fresh checkout"
  ./proofs/check.sh
  exit 0
fi
export CI=true
bash ../lean/scripts/scan-proof-sources.sh CheckInFlight.lean CheckValidated.lean CheckReception.lean \
  CheckHostRole.lean CheckSwitchRole.lean
bash ../lean/scripts/scan-proof-sources.sh Proof Audit.lean TestControl.lean CheckControl.lean CheckEndpoints.lean \
  CheckShortest.lean CheckSeeded.lean CheckRail.lean CheckNvlink.lean ../lean/KernelAudit.lean
bash ../lean/scripts/scan-proof-sources.sh CheckQueue.lean
./extract.sh
lake --no-cache build +Proof.Result +KernelAudit
lake env lean Audit.lean
lake env lean TestControl.lean

# The default Rust matrix does not require a built proof package.
if ! result=$(cargo test --locked -p days --test pfc_control --test endpoint_witness --test seeded_witness \
    --test rail_witness --test nvlink_witness -- --ignored --show-output); then
  echo "$result" >&2
  exit 1
fi
echo "$result"
grep -Eq '^PASS [1-9][0-9]* PFC control arrivals$' <<< "$result"
grep -Fxq 'PASS 16 CUBIC endpoints' <<< "$result"
grep -Fxq 'PASS 9 seeded stages' <<< "$result"
grep -Fxq 'PASS 14 SimAI flows' <<< "$result"
grep -Fxq 'PASS 78 NVLink flows' <<< "$result"

if ! routes=$(cargo test --locked -p days --lib -- --ignored --exact \
    topos::route::shortest::tests::shortest_witness --show-output); then
  echo "$routes" >&2
  exit 1
fi
echo "$routes"
grep -Fxq 'PASS 7 shortest paths' <<< "$routes"

grep -Fxq 'PASS PFC checkpoint order' <<< "$result"
grep -Fxq 'PASS PFC switch and host reception witnesses' <<< "$result"
if ! roles=$(cargo test --locked -p days --test pfc_validated --test pfc_host_role \
    --test pfc_switch_role -- --ignored --show-output); then
  echo "$roles" >&2
  exit 1
fi
echo "$roles"
grep -Fxq 'PASS PFC checkpoint admission' <<< "$roles"
grep -Fxq 'PASS PFC host role' <<< "$roles"
grep -Fxq 'PASS PFC switch role' <<< "$roles"

if ! queue=$(cargo test --locked -p days --test queue_witness -- --ignored --show-output); then
  echo "$queue" >&2
  exit 1
fi
echo "$queue"
grep -Fxq 'PASS 6 ECN decisions' <<< "$queue"

lake env leanchecker --fresh --verbose Proof.Result
echo "PASS fresh kernel replay of Proof.Result"
