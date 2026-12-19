#!/usr/bin/env bash
# Compare by default. Only --write replaces the generated files.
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

mkdir -p target
scratch=$(mktemp -d "$PWD/target/extract.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
export CARGO_TARGET_DIR="$PWD/target/cargo"
mode=${1-}

extract() {
  local dir="Proof/$1" package entry
  local args=()
  {
    read -r package
    while IFS= read -r entry || [[ -n $entry ]]; do
      case "$entry" in
        --include=*|--start-from=*) args+=("$entry") ;;
        -*|"") echo "Invalid root: $entry" >&2; exit 1 ;;
        *) args+=("--start-from=crate::$entry") ;;
      esac
    done
  } < "$dir/roots"
  test "$package" = "$2"
  (
    cd ..
    charon cargo --preset=aeneas --sysroot=default "${args[@]}" \
      --dest-file="$scratch/$1.llbc" -- --lib -p "$package" --locked
  )
  # Charon can report translation errors while returning a zero exit status.
  jq -e '.has_errors == false' "$scratch/$1.llbc" > /dev/null
  aeneas -sequential -backend lean -dest "$scratch" -subdir "$dir" -namespace "Rust$1" \
    -split-files -loops-to-rec -all-computable -checks -no-progress-bar "$scratch/$1.llbc"

  # No external templates or omitted functions.
  if [[ -n $(find "$dir" "$scratch/$dir" -name '*External*' -print) ]]; then
    echo "Unexpected external definitions in $dir" >&2
    exit 1
  fi
  # Check both fresh outputs before sharing declarations across crates.
  if [[ $1 == Endpoints ]]; then
    python3 -I ./share-types.py "$scratch/Proof/Time/Types.lean" "$scratch/Proof/Seeded/Types.lean" \
      "$scratch/$dir/Types.lean"
  fi
  if [[ $mode == --write ]]; then
    cp "$scratch/$dir/Types.lean" "$dir/$3.lean"
    cp "$scratch/$dir/Funs.lean" "$dir/Funs.lean"
  else
    cmp "$scratch/$dir/Types.lean" "$dir/$3.lean"
    cmp "$scratch/$dir/Funs.lean" "$dir/Funs.lean"
    echo "PASS extraction of $dir from $package"
  fi
}

extract Time days-executor RawTypes
extract Seeded days-executor Types
extract Endpoints days Types
extract Shortest days Types
extract AllToAll days Types
extract Rail days Types
