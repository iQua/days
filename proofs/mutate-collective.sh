#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Endpoints Collective
stages=src/scenario/compile/stages.rs
mutate owner-offset "$stages" Chunk.offset_eq \
  '(CollectiveAlgorithm::RingAllReduce, CollectivePhase::AllGather) => 2,' \
  '(CollectiveAlgorithm::RingAllReduce, CollectivePhase::AllGather) => 1,' 'unsolved goals'
mutate remainder "$stages" Stage.chunk_bounds_spec \
  '        total - offset' '        base' 'unsolved goals'
mutate uniform-slice "$stages" Stage.ring_chunk_spec \
  '((owner * channels + channel as u64) * bytes, bytes)' \
  '((owner + channel as u64) * bytes, bytes)' 'unsolved goals'
mutate inbound-rank "$stages" Expand.later_loop \
  'PredecessorKeys::One(key(stamp, phase, channel, previous, step - 1)),' \
  'PredecessorKeys::One(key(stamp, phase, channel, rank, step - 1)),' 'Application type mismatch'
mutate boundary-step "$stages" Expand.ring_steps_spec \
  'PredecessorKeys::One(key(stamp, first, channel, previous, n - 1)),' \
  'PredecessorKeys::One(key(stamp, first, channel, previous, n - 2)),' 'unsolved goals'
mutate ring-previous "$stages" Chunk.previous_spec \
  '(self.position(channel, rank) + n - 1) % n' '(self.position(channel, rank) + 1) % n' \
  'unsolved goals'
mutate priority "$stages" Expand.stage_spec \
  '        priority: semantic.priority,' '        priority: 0,' "\`simp\` made no progress"
mutate pair-target "$stages" Expand.run_pairs \
  'let target = self.semantic.sources[target as usize];' \
  'let target = self.semantic.sources[rank as usize];' 'unsolved goals'
mutate diagonal "$stages" Layout.diagonal_loop \
  'pairs[rank * n + rank] = 0;' 'pairs[rank * n + rank] = 1;' 'Type mismatch'
mutate positions "$stages" Layout.fill_loop \
  'positions[order[position] as usize] = position as u32;' \
  'positions[order[position] as usize] = 0;' 'Type mismatch'
mutate send-recv-count "$stages" Count.count_refines \
  '        CollectiveAlgorithm::SendRecv => 1,' '        CollectiveAlgorithm::SendRecv => 2,' \
  'unsolved goals'
mutate send-recv-target "$stages" Expand.expand_refines \
  '                semantic.sources[1],' '                semantic.sources[0],' 'unsolved goals'
mutate phase-order "$stages" Expand.ring_phase_spec \
  'CollectiveAlgorithm::RingAllReduce if index == 0 =>' \
  'CollectiveAlgorithm::RingAllReduce if index == 1 =>' 'unsolved goals'
