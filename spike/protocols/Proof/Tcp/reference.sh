#!/bin/sh
# Run from spike/protocols. Keep the executable partial version in scope
# separately. This copy changes only termination and the namespace.
set -eu
ref=target/source/lean/LeanGuard/Days/TcpEventLog.lean
cat <<'LEAN'
-- Reproduced by Proof/Tcp/reference.sh. See the original checker for comments.
import LeanGuard.Days.TcpEventLog

namespace TcpProof.Total

open LeanGuard.Shared LeanGuard.Days.TcpEventLog

LEAN
sed -n '218,220s/^partial //;218,220p' "$ref"
cat <<'LEAN'
termination_by credit
decreasing_by omega

LEAN
sed -n '237,294p;450,474p;508,510p;514,516p;524,536p;555,558p' "$ref"
printf '\nend TcpProof.Total\n'
