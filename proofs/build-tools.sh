#!/usr/bin/env bash
# Build the two front ends and charon-driver. No global opam switch is modified.
set -euo pipefail
cd "$(dirname "$0")"
source ./pins.sh
# Dune evaluates CI as a boolean when building the OCaml dependencies.
export CI=true
out="$PWD/target/bin"
mkdir -p "$out"
build=$(mktemp -d "$PWD/target/tools.XXXXXXXX")
trap 'rm -rf "$build"' EXIT

checkout() {
  git init -q "$1"
  git -C "$1" fetch --depth 1 "https://github.com/$2.git" "$3"
  git -C "$1" checkout -q --detach FETCH_HEAD
  test "$(git -C "$1" rev-parse HEAD)" = "$3"
}

cd "$build"
checkout aeneas AeneasVerif/aeneas "$aeneas_rev"
cd aeneas
test "$(tail -n 1 charon-pin)" = "$charon_rev"
checkout charon AeneasVerif/charon "$charon_rev"
git -C charon submodule update --init --recursive --depth 1

(
  cd charon/charon
  CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --target-dir "$build/cargo" \
    --bin charon --bin charon-driver
)

# Pin the dependency solver's inputs along with the two front ends.
export OPAMROOT="$build/opam"
checkout "$build/packages" ocaml/opam-repository 099542b2e9545ff71abeba5100e0ab72737a5d27
opam init --bare --no-setup -y default "$build/packages"
opam switch create proofs ocaml-base-compiler.5.3.0 -y
eval "$(opam env --switch=proofs)"
opam install -y --deps-only --assume-depexts ./src ./charon
make -C charon charon-ml/src/CharonVersion.ml
(cd src && AENEAS_VERSION="$aeneas_rev" dune build main.exe)
install -m 755 "$build/cargo/debug/"{charon,charon-driver} "$out/"
install -m 755 src/_build/default/main.exe "$out/aeneas"
"$out/charon" version
"$out/aeneas" -version
