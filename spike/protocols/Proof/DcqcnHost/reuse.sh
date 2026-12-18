#!/bin/sh
# Only the proof imports and namespaces differ from the earlier controller spike.
# Funs.lean and RawTypes.lean come from the independent workspace extraction.
set -eu
cd "$(dirname "$0")"
revision=6163c907d2b83fe9570f041ec8639dea7c3801de
git cat-file -e "$revision^{commit}"
for file in Types Bridge Words AlphaMath Alpha Grid Cut Rates Materialize New Image Validity \
            Transitions Composition
do
  test -s "$file.lean"
  git show "$revision:spike/dcqcn-proof/Proof/$file.lean" | sed -E '
    s/^import Proof[.]Semantics$/import LeanGuard.Days.Dcqcn.Semantics/
    s/^((public )?import )Proof[.]/\1Proof.DcqcnHost./
    s/dcqcn[.](dcqcn|U64|core)/RustDcqcnHost.\1/g
    s/DcqcnProof/DcqcnHostProof/g
  ' | cmp - "$file.lean"
done
