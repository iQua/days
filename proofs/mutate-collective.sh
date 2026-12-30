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
admission=src/scenario/compile/admission.rs
descriptors=src/scenario/compile/descriptors.rs
compile=src/scenario/compile.rs
mutate descriptor-id "$descriptors" Descriptor.descriptors_loop_spec \
  '            id: FlowId(index as u64),' '            id: FlowId(0),' 'Type mismatch'
mutate descriptor-source "$descriptors" Descriptor.descriptors_loop_spec \
  '            source: nodes.host(flow.source),' '            source: nodes.host(flow.target),' \
  'Type mismatch'
mutate admission-count "$admission" Admission.count_inv \
  '        CollectiveAlgorithm::SendRecv => (2, 2),' '        CollectiveAlgorithm::SendRecv => (2, 3),' \
  'scalar_tac failed'
mutate channel-sinks "$admission" Admission.lists_inv \
  '        if sources.len() != n || !sinks.is_empty() {' '        if sources.len() != n {' \
  "Tactic \`split_ifs\` failed"
mutate ring-next "$admission" Admission.ring_order_loop_inv \
  '        if sinks[rank] != sources[(rank + 1) % sources.len()] {' \
  '        if sinks[rank] != sources[rank] {' "Tactic \`split\` failed"
mutate allreduce-bytes "$admission" Admission.key_inv \
  '    if matches!(algorithm, CollectiveAlgorithm::RingAllReduce) && total < flow_count {' \
  '    if matches!(algorithm, CollectiveAlgorithm::RingAllReduce) && total < 1 {' 'scalar_tac failed'
mutate all-to-all-default "$admission" Admission.policy_inv \
  '            CollectiveAlgorithm::AllToAll => CollectiveChunkPolicy::UniformFloor,' \
  '            CollectiveAlgorithm::AllToAll => CollectiveChunkPolicy::EqualRemainderLast,' \
  'unsolved goals'
mutate channel-members "$admission" Admission.rank_orders_loop_inv \
  '        if !same(&tools.sorted(ring), &sorted) {' \
  '        if !same(&tools.sorted(ring), &tools.sorted(ring)) {' 'Application type mismatch'
mutate several-channels "$admission" Admission.attach_channels_inv \
  '    if rings.len() > 1 && !matches!(key.chunk, CollectiveChunkPolicy::UniformFloor) {' \
  '    if rings.len() > 2 && !matches!(key.chunk, CollectiveChunkPolicy::UniformFloor) {' \
  'Type mismatch'
mutate unique "$admission" Admission.participants_inv \
  '    if !ascending(&key.sources) && !tools.distinct(&key.sources) {' \
  '    if !ascending(&key.sources) && tools.distinct(&key.sources) {' 'unsolved goals'
mutate ascending "$admission" Admission.ascending_loop_inv \
  '        if hosts[index - 1] >= hosts[index] {' '        if hosts[index - 1] > hosts[index] {' \
  'Type mismatch'
mutate set-route-feedback "$descriptors" Descriptor.set_route_spec \
  '    descriptors[index].reverse_route = feedback;' \
  '    descriptors[index].reverse_route = Vec::new();' 'unsolved goals'
mutate uniform-message "$admission" Admission.message_eq \
  '        (_, CollectiveChunkPolicy::UniformFloor) => total / n / channel_count(key),' \
  '        (_, CollectiveChunkPolicy::UniformFloor) => total / channel_count(key),' 'unsolved goals'
# Tighter admission: the converse must reject a refusal of an admissible declaration.
mutate min-ranks "$admission" AdmissionComplete.count_ok \
  '        _ => (1, u64::MAX),' '        _ => (2, u64::MAX),' 'scalar_tac failed'
mutate omitted-sources "$admission" AdmissionComplete.lists_ok \
  '        if !sources.is_empty() && sources.len() != n {' '        if sources.len() != n {' \
  'omega could not prove'
# The after rules, the cycle check and the entry waits.
groups=src/scenario/compile/groups.rs
entries=src/scenario/compile/entries.rs
mutate host-order "$groups" Groups.same_hosts_loop_spec \
  '        if a[index] != b[index] {' \
  '        if a[0] != b[index] {' "Tactic \`split\` failed"
mutate repeated-self "$groups" Groups.repeated_loop_spec \
  '    while earlier < index {' \
  '    while earlier <= index {' "\`simp\` made no progress"
mutate stageless "$groups" Groups.dependent_loop_spec \
  '                if flow_count <= 1 {' \
  '                if flow_count < 1 {' "\`simp\` made no progress"
mutate uncovered "$groups" Groups.dependent_final \
  '    if !rendezvous && !others.is_empty() && others.len() == names.len() {' \
  '    if !rendezvous && !others.is_empty() && others.len() < names.len() {' 'Application type mismatch'
mutate collective-compute "$groups" Groups.dependent_final \
  '    if collective && !names.is_empty() && !follows_compute {' \
  '    if collective && names.len() > 1 && !follows_compute {' 'Application type mismatch'
mutate send-recv-starts "$groups" Resolution.check_spec \
  '        Some(CollectiveAlgorithm::SendRecv) if !rendezvous => (1, true),' \
  '        Some(CollectiveAlgorithm::SendRecv) if !rendezvous => (hosts.len(), true),' 'unsolved goals'
mutate cycle-gray "$groups" Acyclic.walk_loop_spec \
  '            if state[next] == 1 {' \
  '            if state[next] == 2 {' "Tactic \`rfl\` failed"
mutate key-step "$entries" Entries.same_spec \
  '                && a.3 == b.3' \
  '                && a.3 <= b.3' 'unsolved goals'
mutate dedup-flag "$entries" Entries.insert_spec \
  '    if dedup && listed(keys, key) {' \
  '    if listed(keys, key) {' 'Application type mismatch'
mutate ring-final-step "$entries" Follow.ring_completion_spec \
  '    let step = n - 1;' \
  '    let step = n - 2;' "\`simp\` made no progress"
mutate ring-bytes-rank "$entries" Entries.ring_loop_spec \
  '            let chunk = stages::ring_chunk(semantic, layout, phase, channel, previous, step as u64);' \
  '            let chunk = stages::ring_chunk(semantic, layout, phase, channel, rank, step as u64);' "\`simp\` made no progress"
mutate zero-send "$entries" Follow.completion_spec \
  '            if any {' \
  '            if true {' "\`simp\` made no progress"
mutate send-recv-receiver "$entries" Follow.completion_spec \
  '            if rank == 0 {' \
  '            if rank == 1 {' "Tactic \`rewrite\` failed"
mutate join-bytes "$entries" Entries.receipts_run \
  '            self.bytes = add(self.bytes, bytes)?;' \
  '            self.bytes = add(self.bytes, 0)?;' 'unsolved goals'
mutate rank-table "$entries" Ranks.table_loop_spec \
  '        table.push((theirs[rank as usize], rank));' \
  '        table.push((theirs[rank as usize], 0));' "Tactic \`apply\` failed"
mutate rank-at "$entries" Ranks.rank_at_spec \
  '                Some(position) => Some(table[position].1),' \
  '                Some(position) => Some(rank),' 'Application type mismatch'
mutate skip-listed "$entries" Follow.follow_one_spec \
  '    if groups.lists(skip, name) {' \
  '    if groups.lists(names, name) {' "\`simp\` made no progress"
mutate entry-initial-bytes "$entries" Entry.entry_spec \
  '        (PredecessorKeys::None, PredecessorKeys::None, 0),' \
  '        (PredecessorKeys::None, PredecessorKeys::None, 1),' 'Application type mismatch'
mutate compute-interval "$entries" Entry.compute_loop_spec \
  '            interval_ns: duration_ns,' \
  '            interval_ns: 0,' 'Application type mismatch'
plan=src/scenario/compile/plan.rs
identities=src/scenario/compile/identities.rs
declare=src/scenario/compile/declare.rs
mutate index-insert "$plan" Plan.index_loop_spec \
  '        if plan.name(group).is_some() && !names.insert(group) {' \
  '        if plan.name(group).is_some() && names.insert(group) {' "Tactic \`apply\` failed"
mutate edges-unnamed "$plan" Plan.check_all_loop_spec \
  '        if plan.name(group).is_some() && !after.is_empty() {' \
  '        if !after.is_empty() {' "Tactic \`apply\` failed"
mutate fold-after "$plan" Fold.fold_loop_spec \
  '                after: key.after,' \
  '                after: None,' "Type mismatch"
mutate resolve-one "$identities" Joins.resolve_spec \
  '            if count == 1 {' \
  '            if count == 0 {' "Application type mismatch"
mutate unordered-self "$identities" Joins.unordered_loop_spec \
  '        if !order.below(index - 1, index) {' \
  '        if !order.below(index, index) {' "\`simp\` made no progress"
mutate record-inbound "$identities" Joins.record_spec \
  '    let inbound = resolve(ids, &stage.inbound, joins)?;' \
  '    let inbound = resolve(ids, &stage.local, joins)?;' "unsolved goals"
mutate dup-reuse "$identities" Identities.collectives_loop_spec \
  '        duplicates[ordinal as usize] = duplicate + 1;' \
  '        duplicates[ordinal as usize] = duplicate;' "Application type mismatch"
mutate id-ordinal "$identities" Identities.collectives_loop_spec \
  '        let id = index as u64;' \
  '        let id = ordinal;' "Type mismatch"
mutate staged-equal "$identities" Identities.collectives_loop_spec \
  '        if flows.len() != first {' \
  '        if flows.len() == first {' "Application type mismatch"
mutate after-first "$declare" Declare.after_names_spec \
  '        return Some(AfterGroups::One(declare.name(after[0])));' \
  '        return Some(AfterGroups::One(declare.name(0)));' "unsolved goals"
mutate ring-last "$declare" Declare.decl_ring_next_spec \
  '        sinks.push(hosts[0]);' \
  '        sinks.push(hosts[hosts.len() - 1]);' "\`simp\` made no progress"
mutate stream-zero "$declare" Declare.record_stream_spec \
  '    if stream != 0 {' \
  '    if stream != 1 {' "unsolved goals"
mutate chunk-uniform "$declare" Declare.collective_spec \
  '        _ => Some(collective.uniform_floor),' \
  '        _ => Some(true),' "unsolved goals"
mutate cts-task-key src/scenario/compile/rendezvous.rs Position.seed_fields_spec \
  '(6 + self.task as u8, 0, self.connection, self.chunk)' \
  '(6 + self.task as u8, 0, self.chunk, self.connection)' 'unsolved goals'
mutate cts-broadcast-hosts "$plan" Rendezvous.rendezvous_hosts \
  '    if key.rendezvous.is_some() {' '    if !key.rendezvous.is_some() {' 'unsolved goals'
mutate cts-data-identity src/scenario/compile/rendezvous_join.rs TaskIdentity.identity_spec \
  'Chunk(p) => (Data, p.connection, p.chunk),' \
  'Chunk(p) => (Data, p.chunk, p.connection),' 'unsolved goals'
