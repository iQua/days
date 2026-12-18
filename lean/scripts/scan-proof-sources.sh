#!/usr/bin/env bash
set -euo pipefail

set +e
matches="$(
  rg --line-number --no-ignore --hidden --glob '*.lean' \
    -e '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)' \
    -e '^[[:space:]]*((private|protected|public|unsafe)[[:space:]]+)*axiom\b' \
    "$@"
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
    echo "Failed to scan Lean sources" >&2
    exit "$scan_result"
    ;;
esac
