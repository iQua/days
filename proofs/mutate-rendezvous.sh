#!/usr/bin/env bash
# Change one Rust expression at a time. Only the corresponding Lean proof may reject it.
set -euo pipefail
# shellcheck source=compiler-mutation.sh
source "$(dirname "$0")/compiler-mutation.sh" Endpoints Rendezvous
rendezvous=src/scenario/compile/rendezvous.rs
mutate slot-limit "$rendezvous" Plan.settings_refines \
  'if slots == 0 || slots > MAX_SLOTS {' 'if slots == 0 || slots >= MAX_SLOTS {' 'unsolved goals'
mutate chunk-count "$rendezvous" Plan.chunk_count_refines \
  $'        full\n    } else {\n        full + 1' $'        full + 1\n    } else {\n        full + 1' \
  'unsolved goals'
mutate last-chunk "$rendezvous" Plan.cut_loop_refines \
  'while rest > chunk_bytes {' 'while rest >= chunk_bytes {' 'unsolved goals'
mutate connection-ends "$rendezvous" Connect.connect_refines \
  $'                source: message.source,\n                target: message.target,\n                chunks' \
  $'                source: message.target,\n                target: message.source,\n                chunks' \
  'unsolved goals'
mutate earlier-end "$rendezvous" Waits.add_loop_refines \
  'if end(waits[index]) < end(wait) {' 'if end(wait) < end(waits[index]) {' \
  'Tactic `rfl` failed'
mutate one-slot-less "$rendezvous" Gates.through_refines \
  'first: end.saturating_sub(slots),' 'first: (end + 1).saturating_sub(slots),' 'unsolved goals'
mutate arrival-not-consumption "$rendezvous" Gates.consumed_refines \
  'through(Task::Copy, connection, 1, end)' 'through(Task::Data, connection, 1, end)' \
  'unsolved goals'
mutate later-stage-of-one-chunk "$rendezvous" Gates.completion_refines \
  'through(Task::Data, place.connection, config.slots, place.end)' \
  'through(Task::Data, place.connection, 1, place.end)' 'unsolved goals'
mutate slot-freed-late "$rendezvous" Tasks.freed_refines \
  'chunk - config.slots + 1' 'chunk - config.slots' 'unsolved goals'
mutate own-cts "$rendezvous" Tasks.data_waits_refines \
  'through(Task::Cts, connection, config.slots, chunk + 1)' \
  'through(Task::Cts, connection, config.slots, first)' 'unsolved goals'
mutate new-message "$rendezvous" Tasks.gates_loop_refines \
  'if index == first || message' 'if index != first && message' 'unsolved goals'
mutate cts-direction "$rendezvous" Lower.ends_refines \
  'Task::Cts => (line.target, line.source, config.cts_bytes),' \
  'Task::Cts => (line.source, line.target, config.cts_bytes),' 'Application type mismatch'
join=src/scenario/compile/rendezvous_join.rs
mutate cts-entry "$join" Messages.message_refines \
  '|| inbound.len() != count(&s.inbound);' '|| inbound.len() != count(&s.local);' \
  'Tactic `tauto` failed'
mutate cts-chunk-wait "$join" Append.append_loop_spec \
  $'                    let p = Position {\n                        task,\n                        connection,\n                        chunk,' \
  $'                    let p = Position {\n                        task,\n                        connection,\n                        chunk: connection,' \
  'unsolved goals'
mutate cts-receipt-bytes "$join" Rewrite.receive_spec \
  'bytes - self.old_bytes as u128 + self.new_bytes as u128' \
  'bytes - self.old_bytes as u128 + self.old_bytes as u128' 'unsolved goals'
mutate cts-ranks "$rendezvous" Options.options_refines \
  'if ranks <= 1 {' 'if ranks <= 2 {' 'unsolved goals'
mutate cts-copy-branch "$join" Flow.is_copy_spec \
  'Identity::Chunk(p) if p.task == Task::Copy' 'Identity::Chunk(p) if p.task == Task::Data' \
  'unsolved goals'
mutate cts-copy-duration "$join" Flow.consumption_spec \
  'timer, config.consume_ns, waits)' 'timer, config.cts_bytes, waits)' 'Application type mismatch'
mutate cts-flow-source "$join" Flow.flow_spec \
  'flow.source = source;' 'flow.source = target;' 'unsolved goals'
mutate cts-priority-and-cursor "$join" Flow.flow_spec \
  $'if grant {\n            flow.priority = cts_priority(config, key.priority);' \
  $'if !grant {\n            flow.priority = cts_priority(config, key.priority);' \
  'Application type mismatch'
mutate cts-entry-gate "$join" Append.stage_waits \
  'if stage.entry {' 'if !stage.entry {' 'unsolved goals'
mutate cts-entry-bytes "$join" Append.stage_waits \
  '.checked_add(stage.inbound_bytes)' '.checked_add(stage.bytes)' 'unsolved goals'
mutate cts-send-delivery "$join" Rewrite.rewrite_spec \
  'exit.stamp.append(local, &[], exit.completion);' \
  'exit.stamp.append(local, &[], exit.delivery);' 'Type mismatch'
mutate cts-receipt-miss "$join" Successors.receipt \
  'entries::push(inbound, key);' 'entries::push(local, key);' 'unsolved goals'
mutate cts-narrow-wrap "$join" Successors.narrow_spec \
  'Err(_) => Err(Refusal::Bytes),' 'Err(_) => Ok(total as u64),' 'unsolved goals'
