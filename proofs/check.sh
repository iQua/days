#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CI=true
bash ../lean/scripts/scan-proof-sources.sh Proof Audit.lean ../lean/KernelAudit.lean
./extract.sh
lake --no-cache build +Proof.Result +KernelAudit
lake env lean Audit.lean
lake env leanchecker --fresh --verbose Proof.Result
echo "PASS fresh kernel replay of Proof.Result"
