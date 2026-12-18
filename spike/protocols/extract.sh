#!/bin/sh
# Usage: ./extract.sh Group [--write]   (default: compare, never overwrite)
set -eu
cd "$(dirname "$0")"
group=${1:?missing extraction group}
case "${2:-}" in ''|--write) ;; *) exit 2 ;; esac
mode=${2:-}
dir=Proof/$group
scratch=$(mktemp -d "$PWD/target/extract-$group.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
filter=
set --
{
  read -r package
  while IFS= read -r arg; do
    case "$arg" in
      ''|'#'*) ;;
      -filter-trait-methods) filter=-filter-trait-methods ;;
      --*) set -- "$@" "$arg" ;;
      *) set -- "$@" "--start-from=crate::$arg" ;;
    esac
  done
} < "$dir/roots"
(
  cd target/source
  charon cargo --preset=aeneas --sysroot=default "$@" \
    --dest-file="$scratch/generated.llbc" -- --lib -p "$package" --locked
)
aeneas $filter -backend lean -dest "$scratch" -subdir "$dir" -namespace "Rust$group" \
  -split-files -loops-to-rec -all-computable -checks -no-progress-bar "$scratch/generated.llbc"
# An unmatched external is a hard error. The few library adapters are
# transparent definitions with a pinned interface, never generated axioms.
for stem in TypesExternal FunsExternal; do
  template="$scratch/$dir/${stem}_Template.lean"
  digest="$dir/$stem.sha256"
  if [ -f "$digest" ]; then
    test -f "$dir/$stem.lean"
    printf '%s  %s\n' "$(cat "$digest")" "$template" | shasum -a 256 -c -
  elif [ -f "$template" ]; then
    cat "$template" >&2
    echo "Unexpected external definitions for $group" >&2
    exit 1
  fi
done
# A Rust parameter can shadow a module name in generated Lean. Qualify
# global references, then check that erasing just that prefix recovers
# the verbatim output, byte for byte.
if [ -f "$dir/qualify.sed" ]; then
  raw="$scratch/$dir/Funs.lean"
  sed -E -f "$dir/qualify.sed" "$raw" >"$scratch/qualified"
  sed "s/Rust${group}[.]//g" "$scratch/qualified" | cmp - "$raw"
  mv "$scratch/qualified" "$raw"
fi
for file in Types Funs; do
  out=$dir/$file.lean
  if [ "$file" = Types ] && [ -f "$dir/RawTypes.lean" ]; then
    out=$dir/RawTypes.lean
  fi
  if [ "$mode" = --write ]; then
    cp "$scratch/$dir/$file.lean" "$out"
  else
    cmp "$scratch/$dir/$file.lean" "$out"
  fi
done
