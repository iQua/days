#!/usr/bin/env bash
# Generate the Lean extraction outputs in place, of every group or of the named one.
set -euo pipefail
cd "$(dirname "$0")"
[[ ${1-} != --write ]] || shift
only=${1-}
# Endpoints is generated together with the groups whose declarations it shares.
if (( $# > 1 )) || [[ $only == -* || $only == Endpoints ]]; then
  echo "usage: $0 [--write] [GROUP]" >&2
  exit 2
fi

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
background=
trap 'if [[ -n $background ]]; then kill -- "-$background" 2> /dev/null || true; fi; rm -rf "$scratch"' EXIT
export CARGO_TARGET_DIR="$PWD/target/cargo"

# Rust to LLBC. Cargo runs one of these at a time.
charon_group() {
  local dir="Proof/$1" package entry
  local args=()
  read -r package < "$dir/roots"
  bash ./roots.sh "$dir" > "$scratch/$1.roots"
  while IFS= read -r entry || [[ -n $entry ]]; do
    case "$entry" in
      --include=*|--start-from=*) args+=("$entry") ;;
      -*|"") echo "Invalid root: $entry" >&2; exit 1 ;;
      *) args+=("--start-from=crate::$entry") ;;
    esac
  done < "$scratch/$1.roots"
  test "$package" = "$2"
  (
    cd ..
    charon cargo --preset=aeneas --sysroot=default "${args[@]}" \
      --dest-file="$scratch/$1.llbc" -- --lib -p "$package" --locked
  )
  # Charon can report translation errors while returning a zero exit status. The top-level
  # `has_errors` is the file's last field; reading the tail avoids jq's nesting-depth limit,
  # which large crates exceed (jq 1.7 in CI). Any other ending fails closed.
  [[ $(tail -c 32 "$scratch/$1.llbc") == *'"has_errors":false}' ]] || { echo "Charon reported errors (or an unexpected LLBC ending) for $1" >&2; exit 1; }
}

# LLBC to Lean. Time uses all cores, with the same output. OCaml's default minor heap of 256k words
# would make its threads wait for each other most of the time.
aeneas_group() {
  local dir="Proof/$1" sequential=-sequential
  if [[ $1 == Time ]]; then
    sequential=
    export OCAMLRUNPARAM=s=4M
  fi
  # shellcheck disable=SC2086
  aeneas $sequential -backend lean -dest "$scratch" -subdir "$dir" -namespace "Rust$1" \
    -split-files -loops-to-rec -all-computable -checks -no-progress-bar "$scratch/$1.llbc"

  # No external templates or omitted functions, except the library models of Time: exactly these
  # two reviewed files (proofs/THREAT_MODEL.md). Aeneas writes a template for each; Lean fails if
  # one names an item the model lacks, and the audit fails if a model adds an axiom.
  local models templates
  models=$(find "$dir" -name '*External*' -print | LC_ALL=C sort)
  templates=$(find "$scratch/$dir" -name '*External*' -print | LC_ALL=C sort)
  if [[ $1 == Time ]]; then
    if [[ $models != "$dir/FunsExternal.lean"$'\n'"$dir/TypesExternal.lean" ||
          $templates != "$scratch/$dir/FunsExternal_Template.lean"$'\n'"$scratch/$dir/TypesExternal_Template.lean" ]]; then
      printf 'Unexpected external definitions in %s:\n%s\n%s\n' "$dir" "$models" "$templates" >&2
      exit 1
    fi
    # Our own code is extracted, never modelled. Only workspace items have a relative source path.
    if grep -h "^ *Source: '[^/]" "$scratch/$dir"/*External_Template.lean >&2; then
      echo "Workspace items are external in $dir" >&2
      exit 1
    fi
  elif [[ -n $models$templates ]]; then
    echo "Unexpected external definitions in $dir" >&2
    exit 1
  fi
}

python3 -I groups.py extract | awk -v only="$only" 'only == "" || $1 == only' > "$scratch/groups"
test -s "$scratch/groups"
# Aeneas takes longer for Time than all other groups need together, so it runs beside them. It has
# its own process group, which the trap above stops: nothing outlives this script.
crate=$(awk '$1 == "Time" { print $2 }' "$scratch/groups")
if [[ -n $crate ]]; then
  charon_group Time "$crate" < /dev/null
  set -m
  aeneas_group Time < /dev/null > "$scratch/Time.log" 2>&1 &
  background=$!
  set +m
fi
while read -r group crate types; do
  if [[ $group != Time ]]; then
    charon_group "$group" "$crate" < /dev/null
    aeneas_group "$group" < /dev/null
  fi
done < "$scratch/groups"
if [[ -n $background ]]; then
  status=0
  wait "$background" || status=$?
  background=
  cat "$scratch/Time.log"
  if [[ $status != 0 ]]; then
    echo "FAIL extraction of Proof/Time (exit $status)" >&2
    exit 1
  fi
fi

# Endpoints needs the fresh executor declarations, regardless of directory order.
[[ -n $only ]] || python3 -I ./share-types.py "$scratch/Proof/Time/Types.lean" \
  "$scratch/Proof/Seeded/Types.lean" "$scratch/Proof/Endpoints/Types.lean"

while read -r group crate types; do
  dir="Proof/$group"
  cp "$scratch/$dir/Types.lean" "$dir/$types.lean"
  cp "$scratch/$dir/Funs.lean" "$dir/Funs.lean"
  echo "PASS extraction of $dir from $crate"
done < "$scratch/groups"
