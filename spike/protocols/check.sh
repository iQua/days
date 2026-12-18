#!/bin/sh
# Run with the pinned Charon and Aeneas on PATH. See README.md.
set -eu
cd "$(dirname "$0")"
export CI=1 CARGO_TARGET_DIR="$PWD/target/cargo"

./prepare.sh
./Proof/DcqcnHost/reuse.sh
./Proof/Tcp/reference.sh >target/TcpTotal.lean
cmp target/TcpTotal.lean Proof/Tcp/Total.lean
(cd "$(rustc --print sysroot)/lib/rustlib/src/rust/library" &&
  shasum -a 256 -c -) <rust-library.sha256
(cd target/source && cargo test --locked -p days-executor -p days --lib)
(cd "${CARGO_HOME:-$HOME/.cargo}/registry/src" &&
  shasum -a 256 -c -) <registry-library.sha256

set --
for dir in Proof/*/; do
  dir=${dir%/}
  group=${dir#Proof/}
  test -s "$dir/roots"
  grep -Fxq 'audit_protocols' "$dir/Audit.lean"
  grep -q '^#print axioms ' "$dir/Audit.lean"
  ./extract.sh "$group"
  set -- "$@" "+Proof.$group.Audit"
done
lake build "$@"

# --fresh replays all imported declarations in an empty environment.
# leanchecker accepts exactly one module at a time with this flag.
for module do
  echo "${module#+}"
done | lake env xargs -n 1 -P "${REPLAY_JOBS:-2}" leanchecker --fresh --verbose
