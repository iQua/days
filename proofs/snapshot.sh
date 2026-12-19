#!/usr/bin/env bash
# Sourced from a checkout. Keep the caller's development builds intact.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root=$(pwd -P)
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_BUILD_DIR
work=$(mktemp -d "${TMPDIR:-/tmp}/days-proof.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/tree"
git ls-files -z --cached --others --exclude-standard |
  tar -cf - --null -T - | tar -xf - -C "$work/tree"
mkdir -p "$work/tree/proofs/.lake"
ln -s "$root/proofs/.lake/packages" "$work/tree/proofs/.lake/packages"
export PATH="$root/proofs/target/bin:$PATH"
export CARGO_TARGET_DIR="$work/target"
test -d "$root/proofs/.lake/packages"
cd "$work/tree"
test ! -e proofs/.lake/build && test ! -e lean/.lake/build || exit 1
