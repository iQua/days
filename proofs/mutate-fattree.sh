#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Rail FatTree
route=src/topos/route/fat_tree.rs
build=src/topos/build/fat_tree.rs
routes=src/scenario/compile/routes.rs
mutate group-hash "$route" Select.select_inside \
  'let group = (hash % groups) as usize;' 'let group = ((hash >> 1) % groups) as usize;' \
  "Tactic \`rewrite\` failed"
mutate core-hash "$route" Select.select_inside \
  'let core = ((hash >> 32) % groups) as usize;' 'let core = ((hash >> 31) % groups) as usize;' \
  'unsolved goals'
mutate same-pod "$route" Select.select_inside \
  'if source_pod != target_pod {' 'if source_pod == target_pod {' 'unsolved goals'
mutate edge-count "$route" Shape.shape_spec \
  'cables == graph.edge_count()' 'cables <= graph.edge_count()' 'unsolved goals'
mutate core-row "$route" Shape.first_uplink_spec \
  '2 * leaves + (switch - leaves) % width * width' '2 * leaves + (switch - leaves) / width * width' \
  'unsolved goals'
mutate even-step "$route" Shape.even_root_loop_spec \
  'Some(k_squared) if k_squared < square => k += 2,' 'Some(k_squared) if k_squared < square => k += 1,' \
  'unsolved goals'
mutate reversal "$routes" Route.reversed_loop \
  'reverse.push(path[position]);' 'reverse.push(path[0]);' "Tactic \`rewrite\` failed"
mutate unrouted "$routes" Route.loop_refines \
  $'if flows.routed(index) {\n            let source = flows.source(index);\n            let target = flows.target(index);\n            let Some(path)' \
  $'if !flows.routed(index) {\n            let source = flows.source(index);\n            let target = flows.target(index);\n            let Some(path)' \
  'unsolved goals'
mutate feedback-path "$routes" Route.loop_refines \
  'image_route(links, target, source, &reversed(&path));' 'image_route(links, source, target, &reversed(&path));' \
  "Tactic \`rewrite\` failed"
mutate core-count "$build" Builder.admission_refines \
  'let cores = square / 4;' 'let cores = square / 2;' 'unsolved goals'
mutate agg-row "$build" Builder.agg_loop_spec \
  'let row = 2 * leaves + aggregation % width * width;' \
  'let row = 2 * leaves + aggregation / width * width;' 'unsolved goals'
mutate host-id "$build" Builder.rack_loop_spec \
  'host_id: base + switch_id,' 'host_id: base + switch_count,' 'unsolved goals'
