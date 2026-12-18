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
if [ -f "$dir/worklist" ]; then
  python3 worklist.py "$dir/worklist" "$scratch/generated.llbc"
fi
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
for file in Types Funs; do
  # A Rust parameter or field can shadow a module name in generated Lean.
  # Qualify globals only. Erasing that prefix must recover the raw bytes.
  raw="$scratch/$dir/$file.lean"
  names="$dir/qualify.sed"
  if [ "$file" = Types ]; then names="$dir/qualify-types.sed"; fi
  if [ -f "$names" ]; then
    sed -E -f "$names" "$raw" >"$scratch/qualified"
    sed "s/Rust${group}[.]//g" "$scratch/qualified" | cmp - "$raw"
    mv "$scratch/qualified" "$raw"
  fi
  out=$dir/$file.lean
  if [ "$file" = Types ] && [ -f "$dir/RawTypes.lean" ]; then
    out=$dir/RawTypes.lean
  fi
  if [ "$mode" = --write ]; then
    cp "$raw" "$out"
  else
    cmp "$raw" "$out"
  fi
done
