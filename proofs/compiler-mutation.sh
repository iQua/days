#!/usr/bin/env bash
# Sourced by each mutation script. Work only in a private copy.
# MUTANTS="label ..." runs only these. EXTRACTED=DIR keeps the extraction of the unchanged tree
# in DIR, by the hash of its inputs, for the next run. LOOK=1 only lists the errors for plant.py.
set -euo pipefail
if [[ -n ${LOOK:-} ]]; then
  mutate() { printf '%s\0' "$1" "$2" "$4" "$5"; }
  return
fi
group=${1:?expected an extraction group}
proof_dir=${2:-$group}
# shellcheck source=snapshot.sh
source "$(dirname "${BASH_SOURCE[0]}")/snapshot.sh"
# An error that cannot be planted does not stop the others, but the run fails at its end.
missing=
trap 'rm -rf "$work"; [[ -z $missing ]] || { echo "FAIL not planted:$missing" >&2; exit 1; }' EXIT
echo "snapshot base $(git -C "$root" rev-parse HEAD), group $group"
generated=proofs/Proof/$group/Funs.lean
only=$group
[[ $group != Endpoints ]] || only=
key=$(git -C "$root" ls-files -z --cached --others --exclude-standard -- ':!lean' ':!legacy' ':!docs' \
  ':!tests' ':!proofs/*.md' ':!proofs/*.lean' ':!proofs/mutate-*.sh' ':!proofs/compiler-mutation.sh' |
  python3 -c 'import hashlib, sys
h = hashlib.sha256()
for name in sorted(filter(None, sys.stdin.buffer.read().split(b"\0"))):
    h.update(name + b"\0" + hashlib.sha256(open(name, "rb").read()).digest())
print(h.hexdigest())')
kept=${EXTRACTED:+$EXTRACTED/$key.tar}
if [[ -n $kept && -f $kept ]]; then
  tar -xf "$kept"
else
  ./proofs/extract.sh
  if [[ -n $kept ]]; then
    mkdir -p "$EXTRACTED"
    (cd proofs && python3 -I groups.py extract) | while read -r name _ types; do
      printf 'proofs/Proof/%s/%s.lean\n' "$name" "$types" "$name" Funs
    done | tar -cf "$kept.$$" -T -
    mv "$kept.$$" "$kept"
  fi
fi
echo "unchanged extraction $key $(git hash-object "$generated")"
cp "$generated" "$work/original.lean"

mutate() {
  local label=$1 file=$2 proof=$3 old=$4 new=$5 reason=$6 log="$work/check.log"
  [[ -z ${MUTANTS:-} || " $MUTANTS " == *" $label "* ]] || return 0
  echo "MUTATE $label in $file: $old -> $new"
  local module=${proof%.*}  # Module, or Folder.Module
  echo "proof    $(git hash-object "proofs/Proof/$proof_dir/${module//.//}.lean") $proof"
  echo "original $(git hash-object "$file")"
  cp "$file" "$work/original.rs" && python3 -I proofs/plant.py "$label" "$file" "$old" "$new" ||
    { missing+=" $label"; return 0; }
  echo "mutated  $(git hash-object "$file")"
  if ! ./proofs/extract.sh --write "$only" > "$work/extract.log" 2>&1; then
    tail -60 "$work/extract.log" >&2
    exit 1
  fi
  if cmp -s "$work/original.lean" "$generated"; then
    echo "Mutation did not change the extracted program" >&2
    exit 1
  fi
  echo "extracted $(git hash-object "$generated")"
  # Only the module of the named theorem and its imports: another module may break as well.
  cp "$work/extract.log" "$log"
  if (cd proofs && CI=true lake --no-cache build "+Proof.$proof_dir.$module") >> "$log" 2>&1; then
    echo "Mutation survived: $label" >&2
    exit 1
  fi
  # Check Lake's failed target, compiler diagnostic and enclosing theorem.
  python3 - "$log" "$proof" "$group" "$reason" "$proof_dir" <<'PY'
from pathlib import Path
import re, sys
log = Path(sys.argv[1]).read_text()
module, lemma = sys.argv[2].rsplit(".", 1)
group, reason, proof_dir = sys.argv[3:]
source = f"Proof/{proof_dir}/{module.replace('.', '/')}.lean"
failure = f"Some required targets logged failures:\n- Proof.{proof_dir}.{module}\nerror: build failed"
error = re.search(r"^error: (.+\.lean):(\d+):\d+: (.+)", log, re.M)
package = Path("proofs", "Proof", group, "roots").read_text().split()[0]
if (f"PASS extraction of Proof/{group} from {package}\n" not in log or failure not in log
    or not error or error[1] != source
    or not error[3].startswith(reason) or "(deterministic) timeout" in error[3]):
    sys.exit(f"Expected proof failure in {source}\n" + log[-5000:])
prefix = Path("proofs", source).read_text().splitlines()[:int(error[2])]
names = re.findall(r"^(?:private )?theorem (\w+)", "\n".join(prefix), re.M)
if not names or names[-1] != lemma:
    sys.exit(f"Expected {lemma}, got {error[0]}")
print(error[0])
PY
  cp "$work/original.rs" "$file"
  cmp "$file" "$root/$file"
  echo "PASS $label failed in $proof and original $(git hash-object "$root/$file") is unchanged"
}
