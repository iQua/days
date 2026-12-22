import Proof.Dispatch.StageLaws

/-! # Which stages the index names for a flow

With the agreement of the index and the records (`StageIndexed`), a stage message counts at exactly
the stages that list its flow among the flows that they wait for (`counted_stage`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **The index names exactly the stages that wait for the flow.** -/
theorem waiters_named {joins : Slice event.FlowId} {count : Nat} {stages : Records} {index : stage_index.HostStageIndex}
    {flow : event.FlowId} {r} (old : StageIndexed joins count stages index)
    (run : stage_index.HostStageIndex.inbound_successors_of index flow = ok r) :
    waiters index flow = awaiting joins (·.inbound) stages count flow := by
  unfold waiters
  rw [run]
  unfold stage_index.HostStageIndex.inbound_successors_of at run
  unfold StageIndexed at old
  cases has : index.stage_views with
  | none =>
    rw [has] at run old
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    refine (List.flatMap_eq_nil_iff.mpr fun p mem => ?_).symm
    rw [old p (List.mem_range.mp mem)]; rfl
  | some views =>
    rw [has] at run old
    obtain ⟨o, get, run⟩ := bound run
    have table := listed_get get
    rw [old.2.1 flow] at table
    rw [table]
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run; rfl
    | some successors =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; rfl

/-- A stage awaits the flow exactly if it lists it among the flows that it waits for. -/
theorem named_mem {joins : Slice event.FlowId} {side : image.StageDependencies → image.StagePredecessors} {stages : Records} {count : Nat} {flow : event.FlowId} {p : Nat} :
    p ∈ awaiting joins side stages count flow ↔ p < count ∧ ∃ s, stages[p]? = some (some s) ∧ flow ∈ parents joins (side s.dependencies) := by
  simp only [awaiting, List.mem_flatMap, List.mem_range, List.mem_replicate, ne_eq, List.count_eq_zero, not_not]
  constructor
  · rintro ⟨q, less, inside, rfl⟩
    refine ⟨less, ?_⟩
    cases look : stages[p]?.join with
    | none => rw [look] at inside; simp at inside
    | some s => rw [look] at inside; exact ⟨s, Option.join_eq_some_iff.mp look, inside⟩
  · rintro ⟨less, s, look, inside⟩
    exact ⟨p, less, by rw [look]; exact inside, rfl⟩

/-- **No stage awaits a flow twice**, if no stage lists a flow twice. The validator checks that the flows of a join ascend. -/
theorem named_once {joins : Slice event.FlowId} {side : image.StageDependencies → image.StagePredecessors} {stages : Records} {count : Nat} {flow : event.FlowId}
    (once : ∀ (p : Nat) (s : image.CollectiveStage), stages[p]? = some (some s) → (parents joins (side s.dependencies)).Nodup) :
    (awaiting joins side stages count flow).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, List.nodup_range.imp fun ne => ?_⟩
  · refine List.nodup_replicate.mpr ?_
    cases look : stages[p]?.join with
    | none => simp
    | some s => exact List.nodup_iff_count_le_one.mp (once p s (Option.join_eq_some_iff.mp look)) flow
  · intro q one two
    exact ne ((List.eq_of_mem_replicate one).symm.trans (List.eq_of_mem_replicate two))

/-- **A stage message counts at exactly the stages that wait for its flow**: a stage below the number of senders that
    lists the flow among the flows that it waits for, has not started and lacks bytes takes one step of the
    specification, and every other record keeps its counters. The index does not occur in the statement. -/
theorem counted_stage {joins : Slice event.FlowId} {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {inbound : event.FlowId} {q b n : U64} {node : event.NodeId} {causes causes' : scalar.PendingCauses}
    (run : scalar.record_inbound_progress gens stages index inbound (.Segment q b n) node causes =
      ok (.Ok (), gens', stages', index', causes'))
    (old : StageIndexed joins gens.items.val.length stages.items.val index)
    (once : ∀ (p : Nat) (s : image.CollectiveStage), stages.items.val[p]? = some (some s) →
      (parents joins s.dependencies.inbound).Nodup)
    {p : Nat} {s : image.CollectiveStage} (at' : stages.items.val[p]? = some (some s)) :
    ∃ s', stages'.items.val[p]? = some (some s') ∧ s'.activated = s.activated ∧
      StageProof.required s'.dependencies = StageProof.required s.dependencies ∧
      StageProof.current s'.dependencies =
        if (p < gens.items.val.length ∧ inbound ∈ parents joins s.dependencies.inbound) ∧ owes s n.val = true
        then StageSpec.advance (StageProof.current s.dependencies) (.delivered n.val)
        else StageProof.current s.dependencies := by
  have asked : ∃ r, stage_index.HostStageIndex.inbound_successors_of index inbound = ok r := by
    unfold scalar.record_inbound_progress at run
    obtain ⟨r, look, _⟩ := bound run
    exact ⟨r, look⟩
  obtain ⟨r, look⟩ := asked
  have tallies := counted_spec run
  rw [waiters_named old look] at tallies
  obtain ⟨s', now, live, same', counts⟩ := tallies.stage (named_once once) at'
  refine ⟨s', now, live, same', counts.trans ?_⟩
  have here : p ∈ awaiting joins (·.inbound) stages.items.val gens.items.val.length inbound ↔
      p < gens.items.val.length ∧ inbound ∈ parents joins s.dependencies.inbound := by
    rw [named_mem]
    refine and_congr_right fun _ => ⟨?_, fun mem => ⟨s, at', mem⟩⟩
    rintro ⟨t, there, mem⟩
    cases at'.symm.trans there
    exact mem
  simp only [here]

end DispatchProof.HostArm
