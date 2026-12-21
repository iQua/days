#!/usr/bin/env bash
# Stop before rank zero even when another rank is the root.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Endpoints Broadcast
mutate fixed-stop src/scenario/compile/broadcast.rs Geometry.forwards_refines \
  'peer != root' \
  'peer != 0' \
  'unsolved goals'
