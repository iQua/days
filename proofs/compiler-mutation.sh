#!/usr/bin/env bash
# Sourced by each compiler mutation script. Work only in a private copy.
set -euo pipefail
group=${1:?expected an extraction group}
cd "$(dirname "$0")/.."
root=$(pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/days-compiler.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/tree"
git ls-files -z --cached --others --exclude-standard |
  tar -cf - --null -T - | tar -xf - -C "$work/tree"
mkdir -p "$work/tree/proofs/.lake"
ln -s "$root/proofs/.lake/packages" "$work/tree/proofs/.lake/packages"
export PATH="$root/proofs/target/bin:$PATH"
export CARGO_TARGET_DIR="$work/target"
echo "snapshot base $(git rev-parse HEAD), group $group"
test -d "$root/proofs/.lake/packages"
cd "$work/tree"
generated=proofs/Proof/$group/Funs.lean
cp "$generated" "$work/original.lean"

mutate() {
  local label=$1 file=$2 proof=$3 old=$4 new=$5 reason=$6 log="$work/check.log"
  echo "MUTATE $label in $file: $old -> $new"
  test -f "$file" && test ! -L "$file" || exit 1
  cp "$file" "$work/original.rs"
  echo "proof    $(git hash-object "proofs/Proof/$group/${proof%.*}.lean") $proof"
  echo "original $(git hash-object "$file")"
  python3 - "$file" "$old" "$new" <<'PY'
from pathlib import Path
import sys
path, old, new = sys.argv[1:]
p = Path(path)
text = p.read_text()
if text.count(old) != 1 or old == new:
    raise SystemExit(f"Expected exactly one mutation site in {p}: {old}")
p.write_text(text.replace(old, new))
PY
  echo "mutated  $(git hash-object "$file")"
  if ! ./proofs/extract.sh --write > "$work/extract.log" 2>&1; then
    tail -60 "$work/extract.log" >&2
    exit 1
  fi
  if cmp -s "$work/original.lean" "$generated"; then
    echo "Mutation did not change the extracted program" >&2
    exit 1
  fi
  echo "extracted $(git hash-object "$generated")"
  rm -rf "$work/tree/proofs/.lake/build" "$work/tree/lean/.lake/build"
  if ./proofs/check.sh > "$log" 2>&1; then
    echo "Mutation survived: $label" >&2
    exit 1
  fi
  # Check Lake's failed target, compiler diagnostic and enclosing theorem.
  python3 - "$log" "$proof" "$group" "$reason" <<'PY'
from pathlib import Path
import re, sys
log = Path(sys.argv[1]).read_text()
module, lemma = sys.argv[2].split(".")
group, reason = sys.argv[3:]
source = f"Proof/{group}/{module}.lean"
failure = f"Some required targets logged failures:\n- Proof.{group}.{module}\nerror: build failed"
error = re.search(r"^error: (.+\.lean):(\d+):\d+: (.+)", log, re.M)
package = Path("proofs", "Proof", group, "roots").read_text().split()[0]
if (f"PASS extraction of Proof/{group} from {package}\n" not in log or failure not in log
    or not error or error[1] != source
    or not error[3].startswith(reason)):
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
