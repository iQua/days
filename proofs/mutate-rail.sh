#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Rail
rail=src/topos/rail.rs
routes=src/scenario/compile/routes.rs
mutate hash-rotation "$rail" Hash.hash_loop \
  'k = k.rotate_left(15);' 'k = k.rotate_left(16);' 'unsolved goals'
mutate address "$rail" Hash.ip_refines \
  '0x0b00_0001_u32.wrapping_add(id << 8)' '0x0b00_0001_u32.wrapping_add(id << 7)' 'unsolved goals'
mutate data-port "$rail" Select.data_psw_refines \
  'sport as u32 | (SIMAI_DPORT << 16),' 'sport as u32 | (SIMAI_DPORT << 15),' 'unsolved goals'
mutate data-seed "$rail" Select.data_psw_refines \
  $'sport as u32 | (SIMAI_DPORT << 16),\n        ];\n        let entry = simai_ecmp_hash(words, self.simai_switch_id(asw))' \
  $'sport as u32 | (SIMAI_DPORT << 16),\n        ];\n        let entry = simai_ecmp_hash(words, self.simai_switch_id(self.asw_of(target)))' \
  'unsolved goals'
mutate ascending-psws "$rail" Select.feedback_psw_refines \
  $'SIMAI_DPORT | ((sport as u32) << 16),\n        ];\n        let entry = simai_ecmp_hash(words, self.simai_switch_id(asw)) % self.psws;\n        Some(self.psws - 1 - entry)' \
  $'SIMAI_DPORT | ((sport as u32) << 16),\n        ];\n        let entry = simai_ecmp_hash(words, self.simai_switch_id(asw)) % self.psws;\n        Some(entry)' \
  'unsolved goals'
mutate feedback-swap "$rail" Select.feedback_psw_refines \
  'SIMAI_DPORT | ((sport as u32) << 16),' '(sport as u32) | (SIMAI_DPORT << 16),' 'unsolved goals'
mutate rail-index "$rail" Fabric.asw_of_refines \
  '* self.gpus_per_server + gpu % self.gpus_per_server' \
  '* self.gpus_per_server + gpu % self.nics_per_asw' 'unsolved goals'
mutate cable-limit "$rail" Admit.tail_agrees \
  'if asws as u64 * psws as u64 > u32::MAX as u64 {' \
  'if asws as u64 * psws as u64 >= u32::MAX as u64 {' 'unsolved goals'
mutate port-ordinal "$routes" Message.message_refines \
  'ordinals.put(source, target, ordinal.wrapping_add(1));' \
  'ordinals.put(source, target, ordinal);' 'unsolved goals'
mutate unrouted "$routes" Flows.loop_refines \
  $'if flows.routed(index) {\n            let source = flows.source(index);\n            let target = flows.target(index);\n            let (forward' \
  $'if !flows.routed(index) {\n            let source = flows.source(index);\n            let target = flows.target(index);\n            let (forward' \
  'unsolved goals'
mutate switch-hop "$routes" Route.route_loop \
  'target: PhysicalNodeKey::Switch(switches[hop].index()),' \
  'target: PhysicalNodeKey::Switch(switches[hop - 1].index()),' 'unsolved goals'
