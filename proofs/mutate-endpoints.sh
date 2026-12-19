#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
case "$#:${1-}" in
  0:|1:sampler|1:assembly) ;;
  *) echo "usage: $0 [sampler|assembly]" >&2; exit 2 ;;
esac

# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Endpoints

if [[ ${1-} != assembly ]]; then
  mutate distinct-limit src/topos/build/endpoints.rs Sample.distinct_sources \
    'if count > hosts {' 'if count >= hosts {' 'unsolved goals'
  mutate distinct-stride src/topos/build/endpoints.rs Sample.distinct_sources \
    'let mut target = hosts / 2;' 'let mut target = hosts / 3;' 'unsolved goals'
fi
if [[ ${1-} != sampler ]]; then
  mutate grid-stride src/topos/build/grid.rs StructuralShift.grid_partner \
    'let half = hosts / 2;' 'let half = hosts / 3;' "Tactic \`split\` failed"
  mutate duplicate-step src/scenario/compile/flow_sets.rs KeyNext.advance \
    'previous + 1' 'previous + 2' 'Application type mismatch'
  mutate member-direction src/scenario/compile/flow_sets.rs FlowRows.append_loop \
    'let (source, target) = pairs[i];' 'let (target, source) = pairs[i];' "'change' tactic failed"
fi
