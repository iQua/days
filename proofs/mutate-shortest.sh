#!/usr/bin/env bash
# Each edit must survive re-extraction and fail the indicated theorem.
set -euo pipefail
if [[ $# != 0 ]]; then
  echo "usage: $0" >&2
  exit 2
fi

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Shortest

route=src/topos/route/shortest.rs
mutate destination "$route" Walk.walk_suffix \
  'prior == t' 'prior != t' 'unsolved goals'
mutate direct-link "$route" Near.near_refines \
  'if net.linked(s, t) {' 'if !net.linked(s, t) {' 'Application type mismatch'
mutate distance-gap "$route" General.gap_refines \
  'a - b > step' 'a - b >= step' 'omega could not prove the goal'
mutate cross-pod "$route" Pod.tier_refines \
  'lo / w == (hi - e) / w' 'lo / w != (hi - e) / w' 'Type mismatch'
mutate skipped-vertex "$route" Repeated.same_path_refines \
  'let mut k = 0;' 'let mut k = 1;' 'Type mismatch'
