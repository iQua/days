#!/bin/sh
# Recreate the unmodified Days inputs at the main revision under review.
set -eu
cd "$(dirname "$0")"
base=9b11f32df81a0405f53053a94b448197ae9e30a8
mkdir -p target
set -- Cargo.toml Cargo.lock build.rs src executor/Cargo.toml executor/build.rs executor/src \
  crates/nexosim legacy/Cargo.toml legacy/src legacy/examples validation/Cargo.toml validation/src \
  xtask/Cargo.toml xtask/src viz/recorder/main.rs lean/LeanGuard lean/DaysExecutor \
  configs tests/fixtures
git -C ../.. diff --exit-code "$base" -- "$@" >/dev/null || {
  echo "Days inputs differ from main at $base" >&2
  exit 1
}
git -C ../.. ls-tree -r --name-only -z "$base" -- "$@" >target/paths
(cd ../.. && xargs -0 shasum -a 256) <target/paths >target/sources.sha256
git -C ../.. archive --format=tar -o "$PWD/target/source.tar" "$base" -- "$@"
rm -rf target/source target/reference
mkdir target/source
tar -xf target/source.tar -C target/source
rm target/source.tar
(cd target/source && shasum -a 256 --status -c ../sources.sha256)
echo "Verified $(wc -l <target/sources.sha256 | tr -d ' ') input files at $base"
# The intact copy stays in target/source. Only the build view of the CSV
# dependency needs an import for names removed between Lean 4.26 and 4.36.
cp -R target/source/lean target/reference
{
  echo 'import Proof.String426'
  cat target/source/lean/LeanGuard/Shared/Csv.lean
} >target/reference/LeanGuard/Shared/Csv.lean
