import Proof.Time.Result
import KernelAudit
import Lean.Util.Path

open Lean

/-- Public results from the Time campaign. A missing or renamed theorem fails the check. -/
private def results : Array Name := #[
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
  ``ServiceProof.transmit_iff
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
