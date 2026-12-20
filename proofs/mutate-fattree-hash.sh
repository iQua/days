#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Endpoints FatTree
compile=src/scenario/compile.rs
mutate window "$compile" Hash.traffic_val \
  'if roce.window_bytes != 0 {' 'if roce.window_bytes > 1 {' 'Application type mismatch'
mutate channel-shift "$compile" Hash.seed_val \
  '(u64::from(stage.channel) << 32)' '(u64::from(stage.channel) << 31)' 'Application type mismatch'
mutate mixer "$compile" Mix.mix_seed_val \
  'value = (value ^ (value >> 30))' 'value = (value ^ (value >> 29))' 'unsolved goals'
mutate dcqcn-order "$compile" Hash.dcqcn_words \
  $'self.alpha_interval_ns,\n            self.decrease_interval_ns,' \
  $'self.decrease_interval_ns,\n            self.alpha_interval_ns,' 'scalar_tac failed'
mutate explicit-priority "$compile" Hash.seed_val \
  $'state = mix_seed(state ^ semantic.target);\n            if semantic.priority != 0 {' \
  $'state = mix_seed(state ^ semantic.target);\n            if semantic.priority > 1 {' \
  'Application type mismatch'
