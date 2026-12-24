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

# Put the extraction of the unchanged tree into the copy. EXTRACTED=DIR keeps it in DIR, by the hash
# of its inputs, for the next run.
extract_unchanged() {
  local key kept
  key=$(git -C "$root" ls-files -z --cached --others --exclude-standard -- ':!lean' ':!legacy' ':!docs' \
    ':!tests' ':!proofs/*.md' ':!proofs/*.lean' ':!proofs/mutate-*.sh' ':!proofs/compiler-mutation.sh' |
    python3 -c 'import hashlib, sys
h = hashlib.sha256()
for name in sorted(filter(None, sys.stdin.buffer.read().split(b"\0"))):
    h.update(name + b"\0" + hashlib.sha256(open(name, "rb").read()).digest())
print(h.hexdigest())')
  kept=${EXTRACTED:+$EXTRACTED/$key.tar}
  if [[ -n $kept && -f $kept ]]; then
    tar -xf "$kept"
  else
    ./proofs/extract.sh
    if [[ -n $kept ]]; then
      mkdir -p "$EXTRACTED"
      (cd proofs && python3 -I groups.py extract) | while read -r name _ types; do
        printf 'proofs/Proof/%s/%s.lean\n' "$name" "$types" "$name" Funs
      done | tar -cf "$kept.$$" -T -
      mv "$kept.$$" "$kept"
    fi
  fi
  echo "unchanged extraction $key"
}
