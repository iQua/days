import Proof.Result
import KernelAudit
import Lean.Util.Path

open Lean

/-- Published protocol results. A missing or renamed theorem fails the check. -/
private def results : Array Name := #[
  ``FlowWitness.applies,
  ``FlowWitness.succeeds,
  ``FlowWitness.captured_entries,
  ``FlowProof.flow_sets_refine,
  ``FlowProof.published_id,
  ``FlowProof.assemble_refines,
  ``FlowProof.stream_refines,
  ``FlowProof.policy_refines,
  ``FlowProof.append_refines,
  ``FlowProof.explicit_refines,
  ``FlowProof.initial_capacity_refines,
  ``FlowProof.TableModel.valid,
  ``EndpointProof.structural_refines,
  ``EndpointProof.Model.valid,
  ``KeyProof.checker_key,
  ``KeyProof.set_cmp,
  ``KeyProof.set_partial_cmp,
  ``KeyProof.set_eq,
  ``KeyProof.set_eq_iff,
  ``KeyProof.explicit_cmp,
  ``KeyProof.explicit_partial_cmp,
  ``KeyProof.explicit_eq,
  ``KeyProof.explicit_eq_iff,
  ``KeyProof.roce_cmp,
  ``KeyProof.roce_partial_cmp,
  ``KeyProof.roce_eq,
  ``KeyProof.roceWords_injective,
  ``KeyProof.ordered_sets,
  ``KeyProof.ordered_explicit,
  ``KeyProof.set_next,
  ``KeyProof.explicit_next,
  ``RankProof.canonical_refines,
  ``RankProof.ranks_refines,
  ``RankProof.intern_refines,
  ``RankProof.Model.valid,
  ``EndpointWitness.applies,
  ``EndpointSpec.stride_get,
  ``EndpointSpec.distinct_stride,
  ``EndpointProof.uniform_host_count_refines,
  ``EndpointProof.distinct_sources,
  ``EndpointProof.independent_pairs,
  ``EndpointProof.sample_refuses,
  ``EndpointProof.sample_refines,
  ``TimeProof.serialization_time_ns_refines,
  ``TimeProof.link_arrival_time_ns_refines,
  ``TimeProof.delay_ns_refines,
  ``TimeProof.arrival_time_ns_refines,
  ``TimeProof.departure_refines,
  ``TimeProof.transmit_refines,
  ``TimeProof.channel_to_refines,
  ``TimeProof.channel_refines,
  ``TimeProof.channel_valid,
  ``TimeProof.channel_positive_iff,
  ``TimeProof.channel_bound_iff,
  ``TimeProof.channel_bound,
  ``TimeProof.channel_image,
  ``TimeProof.arrival_iff,
  ``TimeProof.lower_bound,
  ``TimeProof.direct_iff,
  ``TimeProof.path_iff,
  ``TimeProof.transport_duration,
  ``TimeProof.transport_iff,
  ``TimeProof.endpoint_iff,
  ``TimeProof.round_trip_iff,
  ``EventProof.event_phase_refines,
  ``EventProof.event_fel_class_refines,
  ``EventProof.from_node_sequence_refines,
  ``EventProof.cmp_refines,
  ``EventProof.lt_refines,
  ``EventProof.continuation_refines,
  ``EventProof.key_eq_refines,
  ``EventProof.ord_refines,
  ``EventProof.le_refines,
  ``EventProof.witness_kind_refines,
  ``EventProof.replay_phase_refines,
  ``EventProof.replay_earlier_refines,
  ``EventProof.cursor_refines,
  ``EventProof.monitor_payload_refines,
  ``EventProof.injection_payload_refines,
  ``EventProof.handler_iff,
  ``EventProof.supported_iff,
  ``EventProof.unsupported_iff,
  ``EventProof.replay_dispatch_iff,
  ``EventProof.child_order,
  ``EventProof.insert_child_refines,
  ``EventProof.overflow,
  ``EventProof.emit_exact,
  ``EventProof.wrote_spec,
  ``EventProof.can_write,
  ``EventProof.batch_result,
  ``EventProof.batch_iff,
  ``EventProof.keys_member,
  ``EventProof.keys_unique,
  ``EventProof.origin_iff,
  ``EventProof.emission_iff,
  ``EventProof.handler_correct,
  ``EventProof.initial_roles_iff,
  ``EventProof.dispatch_roles_iff,
  ``EventProof.child_roles_iff,
  ``EventProof.role_correct,
  ``EventProof.child_headers,
  ``EventProof.child_obligations,
  ``TimeProof.word,
  ``ServiceProof.service_channel_iff,
  ``ServiceProof.remote_children,
  ``ServiceProof.resume_pair,
  ``ServiceProof.decision_iff,
  ``ServiceProof.batch_append,
  ``ServiceProof.service_origin,
  ``ServiceProof.service_rows,
  ``ServiceProof.service_replay,
  ``ServiceProof.pair_keys,
  ``ServiceProof.pair_iff,
  ``ServiceProof.time_order,
  ``ServiceProof.sent_iff,
  ``ServiceProof.sent_result,
  ``ServiceProof.sent_unique,
  ``ServiceProof.transmit_iff,
  ``PfcControl.step_other_priority,
  ``PfcControl.step_controller_mem,
  ``PfcControl.step_strict,
  ``PfcControl.step_preserves_service,
  ``PfcControl.released_iff,
  ``PfcControl.step_no_release,
  ``PfcControl.step_stale,
  ``PfcControl.step_idempotent,
  ``PfcControl.wake_iff,
  ``PfcControl.step_ready_iff,
  ``PfcControl.restart_le_grid_iff,
  ``PfcControl.restart_later,
  ``PfcControl.restart_grid,
  ``PfcControl.restart_time,
  ``PfcControl.restart_sender,
  ``PfcControl.step_switch,
  ``PfcControl.step_partition,
  ``PfcControl.step_resume_iff,
  ``PfcControl.step_order,
  ``PfcControl.failure_none_iff,
  ``PfcControl.issue_length,
  ``PfcControl.cursor_after,
  ``PfcControl.child_sequence,
  ``PfcControl.child_source,
  ``PfcControl.step_origin,
  ``PfcControl.arrival_supported,
  ``PfcControl.child_headers,
  ``PfcControl.emission_iff,
  ``PfcControl.check_after_iff,
  ``PfcControl.check_row_iff,
  ``PfcControl.step_row_iff,
  ``PfcControl.step_local,
  ``PfcControl.step_terminal,
  ``PfcControl.Switch.assign_refines,
  ``PfcControl.Switch.at_refines,
  ``PfcControl.Switch.rank_refines,
  ``PfcControl.Switch.rank_sum,
  ``PfcControl.Switch.minimum_refines,
  ``PfcControl.Switch.index_refines,
  ``PfcControl.Switch.Rows.length,
  ``PfcControl.Switch.Rows.payload,
  ``PfcControl.Switch.scan_refines,
  ``PfcControl.Switch.waiting_refines,
  ``PfcControl.Switch.emit_eq,
  ``PfcControl.Switch.append_ready,
  ``PfcControl.Switch.receive_refines,
  ``PfcControl.Switch.Output.controller_edit,
  ``PfcControl.Switch.Output.success_iff
]

run_cmd do
  let env ← getEnv
  let mut modules := NameSet.empty
  let mut declarations := NameSet.empty
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if [`Proof, `DaysExecutor, `LeanGuard, `KernelAudit].contains modName.getRoot then
      modules := modules.insert modName
      declarations := data.constNames.foldl NameSet.insert declarations

  forEachModuleInDir "Proof" fun path => do
    unless modules.contains (`Proof ++ path) do
      throwError m!"Unimported proof module Proof.{path}"

  -- Audit all imported project declarations, including unused and private ones.
  let graph ← KernelAudit.collect env declarations
  for ax in graph.axioms do
    unless KernelAudit.allowed.contains ax do
      throwError m!"Forbidden kernel axiom {ax}"

  unless (NameSet.ofList results.toList).toArray.size = results.size do
    throwError "Duplicate result name"
  for root in results do
    unless declarations.contains root do
      throwError m!"Missing theorem {root}"
    let some (.thmInfo _) := env.checked.get.find? root
      | throwError m!"Expected a theorem at {root}"
    let axioms := (graph.axioms.filter (graph.closure root).contains).toArray.qsort Name.lt
    logInfo m!"{root} axioms={axioms.toList}"
  logInfo m!"PASS {declarations.toArray.size} declarations, {results.size} named results, \
    axioms={graph.axioms.toArray.qsort Name.lt |>.toList}"
