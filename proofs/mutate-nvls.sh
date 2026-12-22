#!/usr/bin/env bash
# Force every stripe onto the first head, including stripes assigned to other heads.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Nvls
mutate first-head executor/src/nvls.rs Placement.fill \
  'head: heads[(j % h) as usize]' \
  'head: heads[0]' \
  'unsolved goals'
