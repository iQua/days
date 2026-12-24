#!/usr/bin/env bash
# Mutate one LeanGuard checker expression at a time inside an isolated snapshot
# and confirm that the corresponding bridge proof rejects the mutant.
set -euo pipefail

suite=${1:-all}
case "$suite" in
  all|endpoints|ecmp|collectives|seeded|trees) ;;
  *) echo "usage: $0 [all|endpoints|ecmp|collectives|seeded|trees]" >&2; exit 2 ;;
esac

if [[ -z ${LOOK:-} ]]; then
  # shellcheck source=snapshot.sh
  source "$(dirname "$0")/snapshot.sh"
  # An error that cannot be planted does not stop the others, but the run fails at its end.
  missing=
  trap 'rm -rf "$work"; [[ -z $missing ]] || { echo "FAIL not planted:$missing" >&2; exit 1; }' EXIT
  echo "snapshot base $(git -C "$root" rev-parse HEAD), suite $suite"

  # Bridge mutants edit LeanGuard (.lean) only. Reuse existing extracted Lean
  # sources from the caller checkout if present; otherwise extract once.
  (cd proofs && python3 -I groups.py generate)
  need_extract=0
  while read -r group _crate types; do
    if [[ -f "$root/proofs/Proof/$group/Funs.lean" && -f "$root/proofs/Proof/$group/$types.lean" ]]; then
      cp "$root/proofs/Proof/$group/Funs.lean" "proofs/Proof/$group/Funs.lean"
      cp "$root/proofs/Proof/$group/$types.lean" "proofs/Proof/$group/$types.lean"
    else
      need_extract=1
    fi
  done < <(cd proofs && python3 -I groups.py extract)
  if [[ $need_extract == 1 ]]; then
    ./proofs/extract.sh > "$work/extract.log" 2>&1 || { tail -60 "$work/extract.log" >&2; exit 1; }
  fi
fi

mutate_guard() {
  if [[ -n ${LOOK:-} ]]; then
    printf '%s\0' "$1" "$2" "$5" "$6"
    return
  fi
  local label=$1 file=$2 module=$3 lemma=$4 old=$5 new=$6 reason=$7 log="$work/check.log"
  local rel="${module//.//}"
  echo "MUTATE $label in $file: $old -> $new"
  echo "proof    $(git hash-object "proofs/$rel.lean") $module.$lemma"
  echo "original $(git hash-object "$file")"
  cp "$file" "$work/original.lean" && python3 -I proofs/plant.py "$label" "$file" "$old" "$new" ||
    { missing+=" $label"; return 0; }
  echo "mutated  $(git hash-object "$file")"
  rm -rf "$work/tree/lean/.lake/build" "$work/tree/proofs/.lake/build/lib/lean/$rel"* \
    "$work/tree/proofs/.lake/build/ir/$rel"*
  if (cd proofs && CI=true LEAN_NUM_THREADS=4 lake --no-cache build "+$module") > "$log" 2>&1; then
    echo "Mutation survived: $label" >&2
    exit 1
  fi
  python3 - "$log" "$module" "$lemma" "$reason" <<'PY'
from pathlib import Path
import re, sys
log = Path(sys.argv[1]).read_text()
module, lemma, reason = sys.argv[2:]
source = module.replace(".", "/") + ".lean"
failure = f"Some required targets logged failures:\n- {module}\nerror: build failed"
error = re.search(r"^error: (.+\.lean):(\d+):\d+: (.+)", log, re.M)
if failure not in log or not error or error[1] != source or reason not in error[3]:
    sys.exit(f"Expected proof failure in {source} ({reason})\n" + log[-5000:])
prefix = Path("proofs", source).read_text().splitlines()[:int(error[2])]
names = re.findall(r"^(?:private )?theorem (\w+)", "\n".join(prefix), re.M)
if not names or names[-1] != lemma:
    sys.exit(f"Expected {lemma}, got {names[-1] if names else '<none>'} at {error[0]}")
print(error[0])
PY
  cp "$work/original.lean" "$file"
  cmp "$file" "$root/$file"
  echo "PASS $label failed in $module.$lemma and original $(git hash-object "$root/$file") is unchanged"
}

if [[ "$suite" == "all" || "$suite" == "endpoints" ]]; then
  mutate_guard endpoints-distinct-bound \
    lean/LeanGuard/Days/EcmpEventLog.lean \
    Proof.Endpoints.GuardSample sample_gt_err \
    'if count > len then' \
    'if count ≥ len then' \
    'Tactic `rfl` failed'
  mutate_guard endpoints-structural-shift \
    lean/LeanGuard/Days/EcmpEventLog.lean \
    Proof.Endpoints.Guard structural_ok_of_rect \
    '| .switchOffsetHalf => grid[(sw + switches / 2) % switches]![ord]!' \
    '| .switchOffsetHalf => grid[(sw + switches / 3) % switches]![ord]!' \
    'Tactic `rfl` failed'
fi

if [[ "$suite" == "all" || "$suite" == "ecmp" ]]; then
  mutate_guard ecmp-shortest-direction \
    lean/LeanGuard/Days/EcmpEventLog.lean \
    Proof.Shortest.GuardRoute route_loops \
    'let forwardHops ← materializeHops fabric f.srcHost f.dstHost rev.reverse' \
    'let forwardHops ← materializeHops fabric f.srcHost f.dstHost rev' \
    'Application type mismatch'
  mutate_guard ecmp-rail-order \
    lean/LeanGuard/Days/EcmpEventLog.lean \
    Proof.Rail.Guard routed_step \
    'let pswCands ← shortestNextSwitches fabric fwdDist srcSw true' \
    'let pswCands ← shortestNextSwitches fabric fwdDist srcSw false' \
    'Application type mismatch'
  mutate_guard ecmp-fattree-core \
    lean/LeanGuard/Days/EcmpEventLog.lean \
    Proof.FatTree.Guard ft_routed_step \
    '((h >>> 32) % coreCands.size)' \
    '((h >>> 31) % coreCands.size)' \
    'Application type mismatch'
  mutate_guard ecmp-row-direction \
    lean/LeanGuard/Days/EcmpEventLog.lean \
    Proof.Shortest.GuardRows row_loops \
    'let expectedPath := if isData then fRoute.forwardHops else fRoute.reverseHops' \
    'let expectedPath := if isData then fRoute.reverseHops else fRoute.forwardHops' \
    'Type mismatch'
  mutate_guard ecmp-column-direction \
    lean/LeanGuard/Days/EcmpEventLog.lean \
    Proof.Shortest.GuardColumns split_routes \
    'f.reverse == path.reverseHops.toList.map (·.linkId)' \
    'f.reverse == path.forwardHops.toList.map (·.linkId)' \
    'Type mismatch: After simplification'
fi

if [[ "$suite" == "all" || "$suite" == "collectives" ]]; then
  mutate_guard collectives-owner \
    lean/LeanGuard/Days/Collective/Semantics.lean \
    Proof.Collective.Guard owner_offset \
    '| .ringAllReduce, .allGather => 2' \
    '| .ringAllReduce, .allGather => 1' \
    'Application type mismatch'
  mutate_guard collectives-predecessor \
    lean/LeanGuard/Days/CollectiveWitness.lean \
    Proof.Collective.Guard prev_rank \
    'g.rankAt ch ((g.posOf ch rank + n - 1) % n)' \
    'g.rankAt ch ((g.posOf ch rank + n - 2) % n)' \
    'Did not find an occurrence of the pattern'
  mutate_guard collectives-block \
    lean/LeanGuard/Days/CollectiveEventLog.lean \
    Proof.Collective.GuardReplay partition_iff \
    '(row.chunkBytes = bytes && row.chunkOffsetBytes = owner * bytes)' \
    '(row.chunkBytes = bytes && row.chunkOffsetBytes = row.rank * bytes)' \
    '`grind` failed'
  mutate_guard collectives-derive \
    lean/LeanGuard/Days/CollectiveWitness.lean \
    Proof.Collective.GuardDerive ring_derive \
    '[StagePos.collective g.id phase ch prev (s - 1)], sz)' \
    '[StagePos.collective g.id phase ch r (s - 1)], sz)' \
    'Tactic `rfl` failed'
fi

if [[ "$suite" == "all" || "$suite" == "seeded" ]]; then
  mutate_guard seeded-restore \
    lean/LeanGuard/Days/Collective/SeededMatrix.lean \
    Proof.Seeded.Guard restore_eq \
    'restoreDraw (draw + weight) tail' \
    'restoreDraw draw tail' \
    'Type mismatch'
fi

if [[ "$suite" == "all" || "$suite" == "trees" ]]; then
  mutate_guard trees-derive \
    lean/LeanGuard/Days/CollectiveWitness.lean \
    Proof.Trees.GuardWitness derive \
    'let (loc, inb, b) := if atEntry then entry else ([], [], 0)' \
    'let (loc, inb, b) := entry' \
    'Tactic `rewrite` failed'
  mutate_guard trees-stripe \
    lean/LeanGuard/Days/CollectiveEventLog.lean \
    Proof.Trees.GuardReplay partition_iff \
    'Collective.Tree.fits row.groupSize c row.declaredTotalBytes && row.channel < c &&' \
    'Collective.Tree.fits row.groupSize c row.declaredTotalBytes &&' \
    'unsolved goals'
  mutate_guard trees-group \
    lean/LeanGuard/Days/CollectiveEventLog.lean \
    Proof.Trees.GuardGroup checkTreeGroup_steps \
    'let need := bytes * waits.length' \
    'let need := bytes' \
    'Application type mismatch'
  mutate_guard trees-exit \
    lean/LeanGuard/Days/CollectiveEventLog.lean \
    Proof.Trees.GuardLog exchanged \
    '(if inbound then dst else src) == some row.nodeId' \
    '(if inbound then src else src) == some row.nodeId' \
    'Application type mismatch'
fi
