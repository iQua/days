#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"
cd "$lean_dir"

bash scripts/scan-proof-sources.sh DaysExecutor DaysExecutor.lean DaysExecutorAxiomAudit.lean KernelAudit.lean

lake build DaysExecutor KernelAudit
# The audit checks every source module is imported and emits THEOREM_ROOT signatures,
# their transitive kernel axioms and the PREDICATE bodies containing named assumptions.
lake env lean DaysExecutorAxiomAudit.lean
