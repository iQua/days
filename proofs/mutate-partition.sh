#!/usr/bin/env bash
# Change one Rust expression of the executor's partition check at a time. Only the
# corresponding Lean proof may reject it. (Time group: the check extracts from days-executor.)
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Time Collective
partitions=executor/src/validate/partitions.rs
mutate partition-owner-offset "$partitions" Partition.owner_spec \
  '        (Algorithm::RingAllReduce, Phase::AllGather) => 2,' \
  '        (Algorithm::RingAllReduce, Phase::AllGather) => 1,' "\`simp\` made no progress"
mutate partition-copies "$partitions" Partition.owners_spec \
  '    let copies = phases * (n - 1);' '    let copies = phases * n;' "\`simp\` made no progress"
