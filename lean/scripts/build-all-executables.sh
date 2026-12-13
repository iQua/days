#!/usr/bin/env bash
# Build every LeanGuard executable declared as `lean_exe` in lean/lakefile.lean.
set -euo pipefail

lean_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
targets=()
while IFS= read -r target; do
  targets+=("$target")
done < <(awk '/^lean_exe[[:space:]]+/ { print $2 }' "$lean_dir/lakefile.lean")

if [ "${#targets[@]}" -eq 0 ]; then
  echo "error: no lean_exe targets found in $lean_dir/lakefile.lean" >&2
  exit 1
fi

(cd "$lean_dir" && lake build "${targets[@]}")
