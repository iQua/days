#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lean_dir="$(cd "$script_dir/.." && pwd)"
cd "$lean_dir"

set +e
matches="$(
  rg --line-number --no-ignore --hidden --glob '*.lean' \
    -e '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)' \
    -e '^[[:space:]]*((private|protected|public|unsafe)[[:space:]]+)*axiom\b' \
    DaysExecutor DaysExecutor.lean DaysExecutorAxiomAudit.lean
)"
scan_result=$?
set -e

case "$scan_result" in
  0)
    echo "Forbidden Lean placeholder, native decision or project axiom found:" >&2
    printf '%s\n' "$matches" >&2
    exit 1
    ;;
  1)
    echo "PASS forbidden-token scan"
    ;;
  *)
    echo "Failed to scan DaysExecutor Lean sources" >&2
    exit "$scan_result"
    ;;
esac

lake build DaysExecutor
# The audit checks every source module is imported and emits THEOREM_ROOT signatures,
# their transitive kernel axioms and the PREDICATE bodies containing named assumptions.
lake env lean DaysExecutorAxiomAudit.lean
