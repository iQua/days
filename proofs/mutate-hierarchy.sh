#!/usr/bin/env bash
# Skip one server on the rail, leaving the local ring and validator intact.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Endpoints Hierarchy
mutate skip-server src/scenario/compile/hierarchy.rs Geometry.ring_refines \
  'let next = (server + 1) % s;' \
  'let next = (server + 2) % s;' \
  'unsolved goals'
