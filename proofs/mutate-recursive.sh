#!/usr/bin/env bash
# Use stride one at the first gather step instead of the last scatter stride.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Endpoints Recursive
mutate first-reverse-stride src/scenario/compile/recursive.rs Exchange.exchange_refines \
  'let d = if gather { depth - step } else { step - 1 };' \
  'let d = if gather { if step == 1 { 0 } else { depth - step } } else { step - 1 };' \
  'unsolved goals'
