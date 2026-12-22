import Proof.Dispatch.StageIndex
import Proof.Dispatch.StageLaws
import Proof.Stage.Index

/-! # The calls that keep the stage index in agreement

Three calls write stage records: a delivery counts bytes (`record_inbound_progress`), a completion
counts a local parent (`complete_local_successors`), and a start sets the flag of a stage
(`Opens`). Each writes one record and then the membership of that record in the set, so
`StageIndexed` holds after each of them. From it follow what the index names (`waiters_named`), at
which stages a stage message counts (`counted_stage`), and that a search returns the first stage of
the table that can start (`ready_first`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## One write -/

/-- The fixed part of the records gives the stages that wait. -/
theorem named_planned {joins : Slice event.FlowId} {side : image.StageDependencies → image.StagePredecessors} {stages stages' : Records} (blind : ∀ s, side (plannedOf s).dependencies = side s.dependencies)
    (same' : planned stages' = planned stages) (count : Nat) (flow : event.FlowId) :
    named joins side stages' count flow = named joins side stages count flow := by
  have parts : ∀ (l : Records) (p : Nat), (l[p]?.join).elim [] (fun s => parents joins (side s.dependencies)) =
      ((planned l)[p]?.join).elim [] fun s => parents joins (side s.dependencies) := by
    intro l p
    simp only [planned, List.getElem?_map]
    rcases l[p]? with _ | _ | s
    · rfl
    · rfl
    · exact congrArg (parents joins) (blind s).symm
  refine congrArg (fun f : Nat → List Nat => (List.range count).flatMap f) (funext fun p => ?_)
  rw [parts stages' p, parts stages p, same']

/-- **A write of one record and of its place in the set.** -/
theorem FreshSet.write {stages : Records} {count : Nat} {set set' : stage_index.ReleasableStages} {position : Usize}
    {s s' : image.CollectiveStage} (fresh : FreshSet stages count set) (inside : position.val < count)
    (at' : stages[position.val]? = some (some s)) (run : stage_index.ReleasableStages.refresh set position (some s') = ok set') :
    FreshSet (stages.set position.val (some s')) count set' := by
  obtain ⟨order, all⟩ := refreshed run fresh.1
  refine ⟨order, fun p => ?_⟩
  rw [all p]
  obtain ⟨low, _⟩ := List.getElem?_eq_some_iff.mp at'
  by_cases eq : p = position.val
  · subst eq; simp [inside, List.getElem?_set_self low]
  · rw [ite_eq_right eq, fresh.2 p, List.getElem?_set_ne (Ne.symm eq)]

/-- The tables name flows by the fixed part of the records, so only the set has to be kept. -/
theorem StageIndexed.of {joins : Slice event.FlowId} {count : Nat} {stages stages' : Records}
    {index index' : stage_index.HostStageIndex} {views : stage_index.StageViews} {set : stage_index.ReleasableStages}
    (old : StageIndexed joins count stages index) (has : index.stage_views = some views)
    (now : index'.stage_views = some { views with releasable := set }) (same' : planned stages' = planned stages)
    (fresh : FreshSet stages' count set) : StageIndexed joins count stages' index' := by
  unfold StageIndexed at old ⊢
  rw [has] at old
  rw [now]
  exact ⟨fun flow => (old.1 flow).trans (named_planned (fun _ => rfl) same' count flow).symm,
    fun flow => (old.2.1 flow).trans (named_planned (fun _ => rfl) same' count flow).symm, fresh⟩

/-- A call that writes no record and no view of the index. -/
theorem StageIndexed.still {joins : Slice event.FlowId} {count : Nat} {stages : Records}
    {index index' : stage_index.HostStageIndex} (old : StageIndexed joins count stages index)
    (now : index'.stage_views = index.stage_views) : StageIndexed joins count stages index' := by
  unfold StageIndexed at old ⊢; rw [now]; exact old

theorem StageIndexed.fresh {joins : Slice event.FlowId} {count : Nat} {stages : Records}
    {index : stage_index.HostStageIndex} {views : stage_index.StageViews} (old : StageIndexed joins count stages index)
    (has : index.stage_views = some views) : FreshSet stages count views.releasable := by
  unfold StageIndexed at old; rw [has] at old; exact old.2.2

/-! ## A delivery -/

private theorem below {s : Slice image.FlowGeneratorState} {position : Usize} {g : image.FlowGeneratorState}
    (run : stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index ⟨s⟩ position = ok g) : position.val < s.val.length :=
  (List.getElem?_eq_some_iff.mp (Start.slice_at run)).1

/-- **`record_inbound_progress` keeps the agreement.** -/
theorem counted_indexed {joins : Slice event.FlowId} {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {inbound : event.FlowId} {progress : scalar.InboundProgress} {node : event.NodeId} {causes causes' : scalar.PendingCauses}
    (run : scalar.record_inbound_progress gens stages index inbound progress node causes =
      ok (.Ok (), gens', stages', index', causes'))
    (old : StageIndexed joins gens.items.val.length stages.items.val index) :
    StageIndexed joins gens.items.val.length stages'.items.val index' := by
  have same' : planned stages'.items.val = planned stages.items.val := (noted (fixed := plannedOf) (fun _ _ => rfl) run).2.1.same
  have loop : ∀ (give : Option (alloc.vec.Vec Usize × stage_index.ReleasableStages) → stage_index.HostStageIndex)
      (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
        (releasable : stage_index.ReleasableStages) (i : Usize),
      Sizes.Holds (scalar.record_inbound_progress_loop give back gens l inbound progress node causes successors releasable i)
        fun res => (∀ s, back s = s) → FreshSet l.val gens.val.length releasable →
          ∃ set, res.2.1 = give (some (successors, set)) ∧ FreshSet res.2.2.2.val gens.val.length set := by
    intro give gens successors
    refine scalar.record_inbound_progress_loop.fixpoint_induct give gens inbound progress node successors
      (motive := fun f => ∀ back l causes releasable i, Sizes.Holds (f back l causes releasable i)
        fun res => (∀ s, back s = s) → FreshSet l.val gens.val.length releasable →
          ∃ set, res.2.1 = give (some (successors, set)) ∧ FreshSet res.2.2.2.val gens.val.length set) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · obtain ⟨position, _, run1⟩ := bound run
        obtain ⟨g, pick, run2⟩ := bound run1
        obtain ⟨stage, look, run3⟩ := bound run2
        obtain ⟨r, receive, run4⟩ := bound run3
        clear run run1 run2 run3
        cases r with
        | Err e => cases same run4; exact fun keeps fresh => ⟨releasable, rfl, by rw [keeps]; exact fresh⟩
        | Ok o =>
        dsimp only at run4
        cases o with
        | none =>
          simp only [bind_ok, uncurry] at run4
          obtain ⟨_, _, run5⟩ := bound run4
          exact step _ _ _ _ _ res run5
        | some p =>
        obtain ⟨cause, next⟩ := p
        obtain ⟨⟨s2, causes1, releasable1, back1⟩, write, run5⟩ := bound run4
        clear run4
        simp only [uncurry] at write
        obtain ⟨⟨t, set_back⟩, set, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        obtain ⟨_, refresh, write⟩ := bound write
        cases same write
        obtain ⟨items, rfl⟩ := stage_set set
        obtain ⟨s, bytes, rfl, rfl⟩ := received_stage receive
        have was := stage_read look
        simp only [uncurry] at run5
        obtain ⟨_, _, run6⟩ := bound run5
        intro keeps fresh
        exact step _ _ _ _ _ res run6 (fun s => keeps s) (by rw [items]; exact fresh.write (below pick) was refresh)
      · cases same run
        exact fun keeps fresh => ⟨releasable, rfl, by rw [keeps]; exact fresh⟩
  unfold scalar.record_inbound_progress at run
  obtain ⟨⟨o, give⟩, look, run1⟩ := bound run
  clear run
  unfold stage_index.HostStageIndex.inbound_successors_of at look
  cases has : index.stage_views with
  | none =>
    rw [has] at look
    obtain ⟨_, _, look⟩ := bound look
    cases same look; cases same run1; exact old.still (by rw [has])
  | some views =>
    rw [has] at look
    obtain ⟨o', _, look⟩ := bound look
    cases o' with
    | none => obtain ⟨_, _, look⟩ := bound look; cases same look; cases same run1; exact old.still (by rw [has])
    | some successors =>
      obtain ⟨_, _, look⟩ := bound look
      obtain ⟨_, _, look⟩ := bound look
      cases same look
      simp only [uncurry] at run1
      obtain ⟨⟨r, index1, causes1, l'⟩, all, run2⟩ := bound run1
      cases same run2
      obtain ⟨set, eq, fresh⟩ := loop _ gens.items successors _ stages.items causes views.releasable 0#usize _ all (fun _ => rfl)
        (old.fresh has)
      simp only at eq fresh
      exact old.of has (by rw [eq]) same' fresh

/-! ## A completion -/

/-- What `complete_stage` writes. -/
theorem completed_stage {stage : Option image.CollectiveStage} {flow completed : event.FlowId}
    {completion : scalar.CompletionSignal} {cause : scalar.PendingCollectiveProgress} {next : image.CollectiveStage}
    (run : scalar.complete_stage stage flow completed completion = ok (some (cause, next))) :
    ∃ s n, stage = some s ∧ next = { s with dependencies := { s.dependencies with local_completed := n } } := by
  unfold scalar.complete_stage at run
  cases stage with
  | none => cases same run
  | some s =>
  obtain ⟨⟨o, deps⟩, complete, run⟩ := bound run
  cases o with
  | none => cases same run
  | some c =>
  cases same run
  unfold scalar.stage.complete at complete
  obtain ⟨b, _, complete⟩ := bound complete
  split at complete
  · cases same complete
  obtain ⟨n, _, complete⟩ := bound complete
  obtain ⟨_, _, complete⟩ := bound complete
  cases same complete
  exact ⟨s, n, rfl, rfl⟩

/-- **`complete_local_successors` keeps the agreement**, the senders, the fixed part of the records and the
    flags of the stages. -/
theorem completed_indexed {joins : Slice event.FlowId} {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {flow : event.FlowId} {completion : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (run : scalar.complete_local_successors gens stages index flow completion causes = ok (gens', stages', index', causes'))
    (old : StageIndexed joins gens.items.val.length stages.items.val index) :
    StageIndexed joins gens.items.val.length stages'.items.val index' ∧ gens' = gens ∧
      Counts' plannedOf stages.items.val stages'.items.val := by
  have loop : ∀ (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
        (releasable : stage_index.ReleasableStages) (i : Usize),
      Sizes.Holds (scalar.complete_local_successors_loop back gens l flow completion causes successors releasable i)
        fun res => (∀ s, back s = s) → FreshSet l.val gens.val.length releasable →
          FreshSet res.2.2.val gens.val.length res.2.1 ∧ Counts' plannedOf l.val res.2.2.val := by
    intro gens successors
    refine scalar.complete_local_successors_loop.fixpoint_induct gens flow completion successors
      (motive := fun f => ∀ back l causes releasable i, Sizes.Holds (f back l causes releasable i)
        fun res => (∀ s, back s = s) → FreshSet l.val gens.val.length releasable →
          FreshSet res.2.2.val gens.val.length res.2.1 ∧ Counts' plannedOf l.val res.2.2.val) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · obtain ⟨position, _, run1⟩ := bound run
        obtain ⟨g, pick, run2⟩ := bound run1
        obtain ⟨stage, look, run3⟩ := bound run2
        obtain ⟨o, complete, run4⟩ := bound run3
        clear run run1 run2 run3
        cases o with
        | none =>
          simp only [bind_ok, uncurry] at run4
          obtain ⟨_, _, run5⟩ := bound run4
          exact step _ _ _ _ _ res run5
        | some p =>
        obtain ⟨cause, next⟩ := p
        obtain ⟨⟨s2, causes1, releasable1, back1⟩, write, run5⟩ := bound run4
        clear run4
        simp only [uncurry] at write
        obtain ⟨⟨t, set_back⟩, set, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        obtain ⟨_, refresh, write⟩ := bound write
        cases same write
        obtain ⟨items, rfl⟩ := stage_set set
        obtain ⟨s, n, rfl, rfl⟩ := completed_stage complete
        have was := stage_read look
        simp only [uncurry] at run5
        obtain ⟨_, _, run6⟩ := bound run5
        intro keeps fresh
        obtain ⟨now, counts⟩ := step _ _ _ _ _ res run6 (fun s => keeps s)
          (by rw [items]; exact fresh.write (below pick) was refresh)
        rw [items] at counts
        exact ⟨now, (Counts'.set (s' := { s with dependencies := { s.dependencies with local_completed := n } }) was rfl rfl).trans counts⟩
      · cases same run
        exact fun keeps fresh => by rw [keeps]; exact ⟨fresh, .refl _⟩
  unfold scalar.complete_local_successors at run
  obtain ⟨⟨o, give⟩, look, run1⟩ := bound run
  clear run
  unfold stage_index.HostStageIndex.local_successors_of at look
  cases has : index.stage_views with
  | none =>
    rw [has] at look
    obtain ⟨_, _, look⟩ := bound look
    cases same look; cases same run1; exact ⟨old.still (by rw [has]), rfl, .refl _⟩
  | some views =>
    rw [has] at look
    obtain ⟨o', _, look⟩ := bound look
    cases o' with
    | none => obtain ⟨_, _, look⟩ := bound look; cases same look; cases same run1; exact ⟨old.still (by rw [has]), rfl, .refl _⟩
    | some successors =>
      obtain ⟨_, _, look⟩ := bound look
      obtain ⟨_, _, look⟩ := bound look
      cases same look
      simp only [uncurry] at run1
      obtain ⟨⟨causes1, set, l'⟩, all, run2⟩ := bound run1
      cases same run2
      obtain ⟨fresh, counts⟩ := loop gens.items successors _ stages.items causes views.releasable 0#usize _ all (fun _ => rfl)
        (old.fresh has)
      exact ⟨old.of has rfl counts.same fresh, rfl, counts⟩

/-! ## The starts -/

/-- **A start keeps the agreement.** -/
theorem Opens.indexed {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel}
    {b c : Board} {m : Begun} (one : Opens net node now sel b c m)
    (old : StageIndexed joins b.senders.val.length b.stages.val b.index) :
    StageIndexed joins c.senders.val.length c.stages.val c.index := by
  obtain ⟨position, _, stage, _, _, _, _, at', waiting, refresh, _, _, _, stages, _, senders, _⟩ := one
  have inside := (List.getElem?_eq_some_iff.mp waiting).1
  have low := (List.getElem?_eq_some_iff.mp at').1
  have table : c.stages.val = b.stages.val.set position.val (some (started stage)) := by rw [stages]; simp
  have count : c.senders.val.length = b.senders.val.length := by rw [senders]; simp
  have same' : planned (b.stages.val.set position.val (some (started stage))) = planned b.stages.val := by
    unfold planned
    rw [List.map_set]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : position.val = j
    · subst eq; rw [List.getElem?_set_self (by simpa using low), List.getElem?_map, at']; rfl
    · rw [List.getElem?_set_ne eq]
  rw [table, count]
  unfold stage_index.HostStageIndex.refresh_releasable at refresh
  cases has : b.index.stage_views with
  | none =>
    unfold StageIndexed at old
    rw [has] at old
    have := old _ inside
    rw [at'] at this; cases this
  | some views =>
    rw [has] at refresh
    obtain ⟨set, write, refresh⟩ := bound refresh
    have eq := same refresh
    exact old.of has (by rw [← eq]) same' ((old.fresh has).write inside at' write)

/-- **All starts of one event keep the agreement.** -/
theorem Openings.indexed {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel}
    {b c : Board} {ms : List Begun} (all : Openings net node now sel b ms c)
    (old : StageIndexed joins b.senders.val.length b.stages.val b.index) :
    StageIndexed joins c.senders.val.length c.stages.val c.index := by
  induction all with
  | done => exact old
  | more one _ ih => exact ih (one.indexed old)

/-! ## What the index then says -/

/-- **The index names exactly the stages that wait for the flow.** -/
theorem waiters_named {joins : Slice event.FlowId} {count : Nat} {stages : Records} {index : stage_index.HostStageIndex}
    {flow : event.FlowId} {r} (old : StageIndexed joins count stages index)
    (run : stage_index.HostStageIndex.inbound_successors_of index flow = ok r) :
    waiters index flow = named joins (·.inbound) stages count flow := by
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

/-- A stage is named exactly if it lists the flow among the flows that it waits for. -/
theorem named_mem {joins : Slice event.FlowId} {side : image.StageDependencies → image.StagePredecessors} {stages : Records} {count : Nat} {flow : event.FlowId} {p : Nat} :
    p ∈ named joins side stages count flow ↔ p < count ∧ ∃ s, stages[p]? = some (some s) ∧ flow ∈ parents joins (side s.dependencies) := by
  simp only [named, List.mem_flatMap, List.mem_range, List.mem_replicate, ne_eq, List.count_eq_zero, not_not]
  constructor
  · rintro ⟨q, less, inside, rfl⟩
    refine ⟨less, ?_⟩
    cases look : stages[p]?.join with
    | none => rw [look] at inside; simp at inside
    | some s => rw [look] at inside; exact ⟨s, Option.join_eq_some_iff.mp look, inside⟩
  · rintro ⟨less, s, look, inside⟩
    exact ⟨p, less, by rw [look]; exact inside, rfl⟩

/-- **No stage is named twice**, if no stage lists a flow twice. The validator checks that the flows of a join ascend. -/
theorem named_once {joins : Slice event.FlowId} {side : image.StageDependencies → image.StagePredecessors} {stages : Records} {count : Nat} {flow : event.FlowId}
    (once : ∀ (p : Nat) (s : image.CollectiveStage), stages[p]? = some (some s) → (parents joins (side s.dependencies)).Nodup) :
    (named joins side stages count flow).Nodup := by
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
  have here : p ∈ named joins (·.inbound) stages.items.val gens.items.val.length inbound ↔
      p < gens.items.val.length ∧ inbound ∈ parents joins s.dependencies.inbound := by
    rw [named_mem]
    refine and_congr_right fun _ => ⟨?_, fun mem => ⟨s, at', mem⟩⟩
    rintro ⟨t, there, mem⟩
    cases at'.symm.trans there
    exact mem
  simp only [here]

/-- **A search returns the first stage of the table that can start** and whose sender waits. If it returns none, there is no
    such stage. -/
theorem ready_first {joins : Slice event.FlowId} {b : Board} {o : Option Usize}
    (old : StageIndexed joins b.senders.val.length b.stages.val b.index) (run : Ready b o) :
    StageSpec.First (fun p => StageProof.blocked b.senders.slice p ∧ ∃ s, b.stages.val[p]? = some (some s) ∧
      s.activated = false ∧ StageProof.required s.dependencies = StageProof.current s.dependencies) (o.map UScalar.val) := by
  have low : ∀ p, StageProof.blocked b.senders.slice p = true → p < b.senders.val.length := by
    intro p is
    by_contra out
    have : b.senders.slice.val[p]? = none := List.getElem?_eq_none (Nat.le_of_not_lt out)
    simp [StageProof.blocked, this] at is
  unfold Ready stage_index.HostStageIndex.first_ready stage_index.HostStageIndex.first_ready_in at run
  obtain ⟨⟨views', ready, examined⟩, look, run1⟩ := bound run
  have answer : o = ready := by
    simp only [uncurry] at run1
    obtain ⟨_, _, run2⟩ := bound run1
    obtain ⟨_, _, run3⟩ := bound run2
    obtain ⟨_, _, run4⟩ := bound run3
    obtain ⟨t, _, run5⟩ := bound run4
    cases t with
    | true => exact (Prod.mk.inj (same run5)).1.symm
    | false => obtain ⟨_, _, run6⟩ := bound run5; simp at run6
  subst answer
  cases has : b.index.stage_views with
  | none =>
    rw [has] at look
    unfold StageIndexed at old
    rw [has] at old
    cases same look
    rintro p ⟨is, s, at', _⟩
    have := old p (low p is)
    rw [at'] at this; cases this
  | some views =>
    rw [has] at look
    obtain ⟨it, iter, look1⟩ := bound look
    obtain ⟨⟨o', n⟩, search, look2⟩ := bound look1
    cases same look2
    cases same iter
    obtain ⟨order, all⟩ := old.fresh has
    let stages : Nat → Option image.CollectiveStage := fun p => if p < b.senders.val.length then b.stages.val[p]?.join else none
    obtain ⟨out, k, found, first, _⟩ := StageProof.first_ready b.senders.slice ⟨views.releasable.entries⟩ stages
      (fun p out => ite_eq_right (Nat.not_lt.mpr out)) (fun p => by
        have here := all p
        change p ∈ members views.releasable ↔ _
        rw [here, StageProof.releasable_refines, ok.injEq]
        by_cases less : p < b.senders.val.length
        · simp only [stages, less, ite_true, true_and]; rfl
        · simp [stages, less]) order
    have eq := same (found.symm.trans search)
    cases eq
    have same' : (fun p => StageProof.blocked b.senders.slice p = true ∧ ∃ s, stages p = some s ∧
        s.activated = false ∧ StageProof.required s.dependencies = StageProof.current s.dependencies) =
        fun p => StageProof.blocked b.senders.slice p = true ∧ ∃ s, b.stages.val[p]? = some (some s) ∧
          s.activated = false ∧ StageProof.required s.dependencies = StageProof.current s.dependencies := by
      funext p
      refine propext (and_congr_right fun is => ?_)
      simp only [stages, low p is, ite_true, Option.join_eq_some_iff]
    rw [← same']; exact first

/-- **After the starts of one event no stage can start**: each stage that has all its inputs has started, or its sender does
    not wait. -/
theorem Openings.exhausted {joins : Slice event.FlowId} {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel}
    {b c : Board} {ms : List Begun} (all : Openings net node now sel b ms c)
    (old : StageIndexed joins b.senders.val.length b.stages.val b.index) {p : Nat} {s : image.CollectiveStage}
    (at' : c.stages.val[p]? = some (some s)) (waits : StageProof.blocked c.senders.slice p = true)
    (full : StageProof.required s.dependencies = StageProof.current s.dependencies) : s.activated = true := by
  have now' : Ready c none := by
    clear old at' waits full
    induction all with
    | done none' => exact none'
    | more _ _ ih => exact ih
  have none' := ready_first (all.indexed old) now'
  cases is : s.activated with
  | true => rfl
  | false => exact absurd ⟨waits, s, at', is, full⟩ (none' p)

end DispatchProof.HostArm
