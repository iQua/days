#!/usr/bin/env bash
# Every edit must survive extraction and fail at its own semantic theorem.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Stage
mutate inclusive-stop executor/src/scalar/stage.rs Start.start_refines \
  'if deadline > stop {' 'if deadline >= stop {' 'Tactic `rewrite` failed'
