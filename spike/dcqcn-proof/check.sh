#!/bin/sh
# Run with the pinned charon and aeneas binaries on PATH.
set -eu
cd "$(dirname "$0")"

# Avoid proving a stale copy. Only the trace record needs these three types.
cmp ../../executor/src/dcqcn.rs src/dcqcn.rs
sed -n '3,11p;19,25p;51,62p' ../../executor/src/event.rs | cmp - src/event.rs
cmp ../../lean/LeanGuard/Days/Dcqcn/Semantics.lean Proof/Semantics.lean
cargo test

# The only representation choice in Proof/Types.lean unwraps this newtype.
grep -Fxq 'pub struct TryFromIntError(pub(crate) IntErrorKind);' \
  "$(rustc --print sysroot)/lib/rustlib/src/rust/library/core/src/num/error.rs"

# Extract into a fresh directory. Include the real u128 -> u64 conversion.
mkdir -p target
scratch=$(mktemp -d target/extract.XXXXXXXX)
trap 'rm -rf "$scratch"' EXIT
charon cargo --preset=aeneas --sysroot=default \
  --extract-foreign-types --include='core::convert::num::_::try_from' \
  --start-from=crate::dcqcn::DcqcnController::on_feedback \
  --start-from=crate::dcqcn::DcqcnController::materialize \
  --start-from=crate::dcqcn::DcqcnController::settle \
  --start-from=crate::dcqcn::DcqcnController::new \
  --start-from=crate::dcqcn::DcqcnController::due_ns \
  --start-from=crate::dcqcn::DcqcnController::validate_state \
  --start-from=crate::dcqcn::dcqcn_rate_floor_bps \
  --start-from=crate::dcqcn::DcqcnController::fixed_rate \
  --start-from=crate::dcqcn::DcqcnAdvance::applied_rate_change \
  --dest-file="$scratch/generated.llbc"
aeneas -backend lean -dest "$scratch" -subdir Proof -split-files \
  -loops-to-rec -all-computable -checks -no-progress-bar "$scratch/generated.llbc"
for template in "$scratch"/Proof/*External_Template.lean; do
  if [ -f "$template" ]; then
    echo "Unexpected Aeneas external definitions in $template" >&2
    exit 1
  fi
done
cmp "$scratch/Proof/Types.lean" Proof/RawTypes.lean
cmp "$scratch/Proof/Funs.lean" Proof/Funs.lean

export CI=1
lake build
lake env leanchecker --fresh --verbose Proof
