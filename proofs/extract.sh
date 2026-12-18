#!/usr/bin/env bash
# Compare by default. Only --write replaces the two generated files.
set -euo pipefail
cd "$(dirname "$0")"
case "$#:${1-}" in
  0:|1:--write) ;;
  *) echo "usage: $0 [--write]" >&2; exit 2 ;;
esac

source ./pins.sh
export PATH="$PWD/target/bin:$PATH"
test "$(charon version)" = "0.1.343 ($charon_rev)"
test "$(charon toolchain-version)" = "$RUSTUP_TOOLCHAIN"
version=$(aeneas -version)
if [[ ! $version =~ ^aeneas\ ([0-9a-f]{8,40})$ || $aeneas_rev != "${BASH_REMATCH[1]}"* ]]; then
  echo "Expected Aeneas $aeneas_rev, found $version" >&2
  exit 1
fi
(cd "$(rustc --print sysroot)/lib/rustlib/src/rust/library" && shasum -a 256 -c -) < rust-library.sha256

dir=Proof/Time
mkdir -p target
scratch=$(mktemp -d "$PWD/target/extract.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
args=()
{
  read -r package
  while IFS= read -r entry || [[ -n $entry ]]; do
    case "$entry" in
      --include=*) args+=("$entry") ;;
      -*|"") echo "Invalid root: $entry" >&2; exit 1 ;;
      *) args+=("--start-from=crate::$entry") ;;
    esac
  done
} < "$dir/roots"
test "$package" = days-executor
export CARGO_TARGET_DIR="$PWD/target/cargo"
(
  cd ..
  charon cargo --preset=aeneas --sysroot=default "${args[@]}" \
    --dest-file="$scratch/generated.llbc" -- --lib -p "$package" --locked
)
aeneas -backend lean -dest "$scratch" -subdir "$dir" -namespace RustTime \
  -split-files -loops-to-rec -all-computable -checks -no-progress-bar "$scratch/generated.llbc"

# No external templates, omitted functions or post-processing of generated Lean.
if [[ -n $(find "$dir" "$scratch/$dir" -name '*External*' -print) ]]; then
  echo "Unexpected external definitions in $dir" >&2
  exit 1
fi
if [[ ${1-} == --write ]]; then
  cp "$scratch/$dir/Types.lean" "$dir/RawTypes.lean"
  cp "$scratch/$dir/Funs.lean" "$dir/Funs.lean"
else
  cmp "$scratch/$dir/Types.lean" "$dir/RawTypes.lean"
  cmp "$scratch/$dir/Funs.lean" "$dir/Funs.lean"
  echo "PASS extraction of $dir from $package"
fi
