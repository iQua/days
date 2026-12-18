#!/usr/bin/env bash
# Fetch just the transitive Mathlib cache needed by Aeneas and the local proofs.
set -euo pipefail
cd "$(dirname "$0")"
export CI=true MATHLIB_NO_CACHE_ON_UPDATE=1
lake env true
lib=.lake/packages/aeneas/backends/lean
modules=$(grep -rhoE '^(public |meta )*import (all )?(Mathlib|Batteries)\.[A-Za-z0-9_.]+' \
  "$lib/Aeneas" "$lib/AeneasMeta" Proof | awk '{print $NF}' | sort -u)
test -n "$modules"
# Module names are whitespace-separated Lean identifiers.
echo "$modules" | xargs lake exe cache get
