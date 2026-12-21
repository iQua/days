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
python3 -I groups.py generate
./extract.sh
bash ../lean/scripts/scan-proof-sources.sh Proof ./*.lean ../tests ../lean/KernelAudit.lean
lake --no-cache build +Proof.Result +KernelAudit
lake env lean Audit.lean
python3 -I groups.py check
lake env leanchecker --fresh --verbose Proof.Result
echo "PASS fresh kernel replay of Proof.Result"
