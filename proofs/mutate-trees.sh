#!/usr/bin/env bash
# Swap the complementary numbering rules. Even node counts now shift instead of reflecting.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Trees
mutate mirror-as-shift executor/src/trees.rs Pair.node_parent_refines \
  'if nodes % 2 == 0 {' 'if nodes % 2 == 1 {' 'unsolved goals'
