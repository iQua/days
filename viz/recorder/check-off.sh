#!/bin/bash
# From a Days checkout: bash viz/recorder/check-off.sh <base-ref> [candidate-ref]
# Keep all artifacts for inspection. Use the same clean paths on every arm.
set -euo pipefail
base=${1:?supply the unmodified base revision}
candidate=${2:-HEAD}
export CARGO_BUILD_JOBS=4
root=$(mktemp -d "${TMPDIR:-/tmp}/days-viz-off.XXXXXX")
echo "Evidence in $root"
git_root=$(git rev-parse --show-toplevel)
cd "$root"
for arm in Base Repeat Out; do
    ref=$base
    if [ "$arm" = Out ]; then ref=$candidate; fi
    mkdir source
    git -C "$git_root" archive "$ref" | tar -xf - -C source
    (
        cd source
        git -C "$git_root" rev-parse "$ref"
        rustc -vV
        cargo -V
        shasum -a 256 Cargo.toml executor/Cargo.toml Cargo.lock
        cargo build --locked --release --bin days
        cp target/release/days days-cpu
        cargo build --locked --release --bin days --features metal
        cp target/release/days days-metal
        shasum -a 256 days-cpu days-metal
    ) | tee "$arm.manifest"
    mv source "$arm"
    cmp Base/days-cpu "$arm/days-cpu"
    cmp Base/days-metal "$arm/days-metal"
done
