import Proof.Dispatch.StageNamed
import Proof.Dispatch.StageDone

/-! # The counters of the stages in one step, against the specification

The end of a flow at its own host, and data or a message from another host, move the counters of the stages that wait for
the flow. `CountedAt` says so without the index of the host: each stage that lists the flow and still waits takes one
`StageSpec.advance`, and no other record changes. `completed_at` and `delivered_at` prove it for the two shipped calls.
A call that leaves no cause has moved no counter (`completed_quiet`, `delivered_quiet`). The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- No stage has counted more local parents than it has. The validator compares the count with the finished parents. -/
def Within (l : Records) : Prop := ∀ (p : Nat) (s : image.CollectiveStage), l[p]? = some (some s) →
  (StageProof.current s.dependencies).finished ≤ (StageProof.required s.dependencies).finished

/-- **One step of progress of `flow` at the stages of a host.** `side` is the part of the dependencies that lists the flow,
    and `count` is the number of senders of the host. -/
structure CountedAt (joins : Slice event.FlowId) (side : image.StageDependencies → image.StagePredecessors) (count : Nat)
    (flow : event.FlowId) (step : StageSpec.Progress) (l l' : Records) : Prop where
  planned : HostArm.planned l' = HostArm.planned l
  counts : ∀ (p : Nat) (s : image.CollectiveStage), l[p]? = some (some s) → ∃ s', l'[p]? = some (some s') ∧
    s'.activated = s.activated ∧ StageProof.required s'.dependencies = StageProof.required s.dependencies ∧
    StageProof.current s'.dependencies =
      if (p < count ∧ flow ∈ parents joins (side s.dependencies)) ∧
          StageSpec.waiting (StageProof.required s.dependencies) (StageProof.current s.dependencies) step = true
      then StageSpec.advance (StageProof.current s.dependencies) step else StageProof.current s.dependencies

/-- A record after the step comes from one before it. -/
theorem planned_back {l l' : Records} (same' : planned l' = planned l) {p : Nat} {s' : image.CollectiveStage}
    (at' : l'[p]? = some (some s')) : ∃ s, l[p]? = some (some s) ∧ plannedOf s = plannedOf s' := by
  have here := congrArg (·[p]?) same'
  simp only [HostArm.planned, List.getElem?_map, at', Option.map_some] at here
  obtain ⟨o, was, eq⟩ := Option.map_eq_some_iff.mp here.symm
  cases o with
  | none => cases eq
  | some s => exact ⟨s, was, Option.some.inj eq⟩

theorem CountedAt.within {joins side count flow step} {l l' : Records} (one : CountedAt joins side count flow step l l')
    (old : Within l) : Within l' := by
  intro p s' at'
  obtain ⟨s, was, _⟩ := planned_back one.planned at'
  obtain ⟨s2, there, _, same', now⟩ := one.counts p s was
  cases at'.symm.trans there
  rw [now, same']
  have := old p s was
  split
  · rename_i active
    cases step with
    | completed => exact of_decide_eq_true active.2
    | delivered n => exact this
  · exact this

/-! ## The end of a flow at its own host -/

/-- The stages `positions` count one finished parent each, in order. -/
inductive Finishes : List Nat → Records → Records → Prop
  | done (l : Records) : Finishes [] l l
  | skip {p : Nat} {ps : List Nat} {l l' : Records} (idle : ∀ s, l[p]?.join = some s →
      (StageProof.current s.dependencies).finished = (StageProof.required s.dependencies).finished)
      (rest : Finishes ps l l') : Finishes (p :: ps) l l'
  | count {p : Nat} {ps : List Nat} {l l' : Records} {s : image.CollectiveStage} {n : U32}
      (at' : l[p]? = some (some s))
      (active : (StageProof.current s.dependencies).finished ≠ (StageProof.required s.dependencies).finished)
      (now : StageProof.current { s.dependencies with local_completed := n } =
        StageSpec.advance (StageProof.current s.dependencies) .completed)
      (rest : Finishes ps (l.set p (some { s with dependencies := { s.dependencies with local_completed := n } })) l') :
      Finishes (p :: ps) l l'

theorem Finishes.other {ps : List Nat} {l l' : Records} (h : Finishes ps l l') {p : Nat} (out : p ∉ ps) : l'[p]? = l[p]? := by
  induction h with
  | done => rfl
  | skip _ _ ih => exact ih fun inside => out (List.mem_cons_of_mem _ inside)
  | count _ _ _ _ ih =>
    rw [ih fun inside => out (List.mem_cons_of_mem _ inside)]
    exact List.getElem?_set_ne fun eq => out (by subst eq; exact List.mem_cons_self ..)

/-- What one stage has afterwards, if no stage is named twice. -/
theorem Finishes.stage {ps : List Nat} {l l' : Records} (h : Finishes ps l l') (once : ps.Nodup)
    {p : Nat} {s : image.CollectiveStage} (at' : l[p]? = some (some s)) :
    ∃ s', l'[p]? = some (some s') ∧ s'.activated = s.activated ∧
      StageProof.required s'.dependencies = StageProof.required s.dependencies ∧
      StageProof.current s'.dependencies = if p ∈ ps ∧
          (StageProof.current s.dependencies).finished ≠ (StageProof.required s.dependencies).finished
        then StageSpec.advance (StageProof.current s.dependencies) .completed else StageProof.current s.dependencies := by
  induction h with
  | done => exact ⟨s, at', rfl, rfl, by simp⟩
  | @skip q ps l l' idle rest ih =>
    obtain ⟨apart, once⟩ := List.nodup_cons.mp once
    by_cases eq : p = q
    · subst eq
      have := idle s (by rw [at']; rfl)
      exact ⟨s, by rw [rest.other apart]; exact at', rfl, rfl, by simp [this]⟩
    · obtain ⟨s', now, live, same', counts⟩ := ih once at'
      exact ⟨s', now, live, same', by simpa [eq] using counts⟩
  | @count q ps l l' s0 n here active now rest ih =>
    obtain ⟨apart, once⟩ := List.nodup_cons.mp once
    by_cases eq : p = q
    · subst eq
      obtain rfl : s = s0 := by rw [at'] at here; exact Option.some.inj (Option.some.inj here)
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
      refine ⟨{ s with dependencies := { s.dependencies with local_completed := n } },
        by rw [rest.other apart]; exact List.getElem?_set_self inside, rfl, rfl, ?_⟩
      rw [ite_eq_left ⟨List.mem_cons_self .., active⟩]
      exact now
    · obtain ⟨s', now, live, same', counts⟩ := ih once (by rw [List.getElem?_set_ne (Ne.symm eq)]; exact at')
      exact ⟨s', now, live, same', by simpa [eq] using counts⟩

/-- **`complete_stage` is one step of the specification.** -/
theorem finishes {stage : Option image.CollectiveStage} {flow done : event.FlowId} {signal : scalar.CompletionSignal}
    {o : Option (scalar.PendingCollectiveProgress × image.CollectiveStage)}
    (run : scalar.complete_stage stage flow done signal = ok o) :
    match o with
    | none => ∀ s, stage = some s → (StageProof.current s.dependencies).finished = (StageProof.required s.dependencies).finished
    | some (_, s') => ∃ s n, stage = some s ∧
        (StageProof.current s.dependencies).finished ≠ (StageProof.required s.dependencies).finished ∧
        s' = { s with dependencies := { s.dependencies with local_completed := n } } ∧
        StageProof.current s'.dependencies = StageSpec.advance (StageProof.current s.dependencies) .completed := by
  unfold scalar.complete_stage at run
  cases stage with
  | none => cases same run; rintro s ⟨⟩
  | some s =>
  obtain ⟨⟨r, deps⟩, step, run⟩ := bound run
  unfold scalar.stage.complete image.StageDependencies.local_complete image.StageDependencies.inbound_complete at step
  simp only [StageProof.count_refines, bind_ok, decide_eq_true_eq] at step
  split at step
  · rename_i full
    cases same step
    cases same run
    rintro _ ⟨⟩
    simp [StageProof.current, StageProof.required, full]
  · rename_i short
    obtain ⟨n, add, step⟩ := bound step
    cases same step
    cases same run
    have value : n.val = s.dependencies.local_completed.val + 1 := by
      have := UScalar.add_equiv s.dependencies.local_completed 1#u32
      rw [add] at this
      simpa using this.2.1
    exact ⟨s, n, rfl, fun eq => short (UScalar.eq_of_val_eq eq), rfl, by simp [StageProof.current, StageSpec.advance, value]⟩

theorem pushed_cause {p q : scalar.PendingCauses} {cause : scalar.PendingCollectiveProgress} (run : scalar.PendingCauses.push p cause = ok q) :
    q.causes.val.length = p.causes.val.length + 1 := by
  unfold scalar.PendingCauses.push at run
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, two, run⟩ := bound run
  cases same run
  rw [show _ = _ from Route.pushed two]; simp

/-- The local successors of a finished flow, as the index has them. -/
def successors (index : stage_index.HostStageIndex) (flow : event.FlowId) : List Nat :=
  match ControlFrame.result (stage_index.HostStageIndex.local_successors_of index flow) with
  | some (some (positions, _), _) => positions.val.map (·.val)
  | _ => []

/-- **`complete_local_successors` is one step of the specification at each named stage.** Without a new cause no stage
    has moved. -/
theorem completed_spec {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {flow : event.FlowId} {signal : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (run : scalar.complete_local_successors gens stages index flow signal causes = ok (gens', stages', index', causes')) :
    Finishes (successors index flow) stages.items.val stages'.items.val ∧
      causes.causes.val.length ≤ causes'.causes.val.length ∧
      (causes'.causes.val.length = causes.causes.val.length → stages'.items = stages.items) := by
  have loop : ∀ (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
      (l : Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
      (releasable : stage_index.ReleasableStages) (i : Usize),
      Sizes.Holds (scalar.complete_local_successors_loop back gens l flow signal causes successors releasable i)
        fun res => (∀ s, back s = s) → Finishes ((successors.val.drop i.val).map (·.val)) l.val res.2.2.val ∧
          causes.causes.val.length ≤ res.1.causes.val.length ∧
          (res.1.causes.val.length = causes.causes.val.length → res.2.2 = l) := by
    intro gens successors
    refine scalar.complete_local_successors_loop.fixpoint_induct gens flow signal successors
      (motive := fun f => ∀ back l causes releasable i, Sizes.Holds (f back l causes releasable i)
        fun res => (∀ s, back s = s) → Finishes ((successors.val.drop i.val).map (·.val)) l.val res.2.2.val ∧
          causes.causes.val.length ≤ res.1.causes.val.length ∧
          (res.1.causes.val.length = causes.causes.val.length → res.2.2 = l)) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · rename_i more
        obtain ⟨position, pick, run1⟩ := bound run
        obtain ⟨g, _, run2⟩ := bound run1
        obtain ⟨stage, look, run3⟩ := bound run2
        obtain ⟨o, complete, run4⟩ := bound run3
        clear run run1 run2 run3
        obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp (looked pick)
        have head : (successors.val.drop i.val).map (·.val) =
            position.val :: (successors.val.drop (i.val + 1)).map (·.val) := by
          rw [List.drop_eq_getElem_cons inside, List.map_cons, value]
        have look : l.val[position.val]?.join = stage := stage_at (l := l) look
        have F := finishes complete
        rw [head]
        cases o with
        | none =>
          simp only [bind_ok, uncurry] at run4
          obtain ⟨j, add, run5⟩ := bound run4
          intro keeps
          obtain ⟨rest, grows, quiet⟩ := step _ _ _ _ _ res run5 keeps
          rw [Start.next add] at rest
          exact ⟨.skip (fun s is => F s (look.symm.trans is)) rest, grows, quiet⟩
        | some p =>
        obtain ⟨cause, next⟩ := p
        obtain ⟨⟨s2, causes1, releasable1, back1⟩, write, run5⟩ := bound run4
        clear run4
        simp only [uncurry] at write
        obtain ⟨⟨t, set_back⟩, set, write⟩ := bound write
        obtain ⟨_, push, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        cases same write
        obtain ⟨items, rfl⟩ := stage_set set
        obtain ⟨s, n, rfl, active, rfl, now⟩ := F
        simp only [uncurry] at run5
        obtain ⟨j, add, run6⟩ := bound run5
        intro keeps
        obtain ⟨rest, grows, _⟩ := step _ _ _ _ _ res run6 (fun s => keeps s)
        have one := pushed_cause push
        rw [Start.next add, items] at rest
        exact ⟨.count (Option.join_eq_some_iff.mp look) active now rest, by omega, fun eq => by omega⟩
      · rename_i less
        cases same run
        intro keeps
        rw [List.drop_eq_nil_of_le (by simpa [UScalar.lt_equiv] using less)]
        dsimp only
        rw [keeps]
        exact ⟨.done _, Nat.le_refl _, fun _ => rfl⟩
  unfold scalar.complete_local_successors at run
  obtain ⟨⟨o, give⟩, look, run1⟩ := bound run
  clear run
  unfold successors
  rw [look]
  cases o with
  | none => cases same run1; exact ⟨.done _, Nat.le_refl _, fun _ => rfl⟩
  | some p =>
  obtain ⟨positions, releasable⟩ := p
  simp only [uncurry] at run1
  obtain ⟨⟨causes1, releasable1, l'⟩, all, run2⟩ := bound run1
  cases same run2
  have := loop gens.items positions _ stages.items causes releasable 0#usize _ all fun _ => rfl
  simpa using this

/-- The index names exactly the stages that list the flow as a local parent. -/
theorem successors_named {joins : Slice event.FlowId} {count : Nat} {stages : Records} {index : stage_index.HostStageIndex}
    {flow : event.FlowId} {r} (old : StageIndexed joins count stages index)
    (run : stage_index.HostStageIndex.local_successors_of index flow = ok r) :
    successors index flow = awaiting joins (·.local) stages count flow := by
  unfold successors
  rw [run]
  unfold stage_index.HostStageIndex.local_successors_of at run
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
    rw [old.1 flow] at table
    rw [table]
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; cases same run; rfl
    | some successors =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; rfl

/-- No stage lists a flow twice as a parent. The validator checks that the flows of a join ascend. -/
def Listing (joins : Slice event.FlowId) (l : Records) : Prop :=
  ∀ (p : Nat) (s : image.CollectiveStage), l[p]? = some (some s) →
    (parents joins s.dependencies.local).Nodup ∧ (parents joins s.dependencies.inbound).Nodup

theorem Listing.planned {joins : Slice event.FlowId} {l l' : Records} (same' : planned l' = planned l) (old : Listing joins l) :
    Listing joins l' := by
  intro p s' at'
  obtain ⟨s, was, eq⟩ := planned_back same' at'
  have deps := congrArg (·.dependencies) eq
  rw [← show s.dependencies.local = s'.dependencies.local from congrArg (·.local) deps,
    ← show s.dependencies.inbound = s'.dependencies.inbound from congrArg (·.inbound) deps]
  exact old p s was

/-- What the index names is what the stages list. -/
theorem named_iff {joins : Slice event.FlowId} {side : image.StageDependencies → image.StagePredecessors} {l : Records} {count : Nat}
    {flow : event.FlowId} {p : Nat} {s : image.CollectiveStage} (at' : l[p]? = some (some s)) :
    p ∈ awaiting joins side l count flow ↔ p < count ∧ flow ∈ parents joins (side s.dependencies) := by
  rw [named_mem]
  refine and_congr_right fun _ => ⟨?_, fun mem => ⟨s, at', mem⟩⟩
  rintro ⟨t, there, mem⟩
  cases at'.symm.trans there
  exact mem

/-- **The end of a flow counts at exactly the stages that list it as a local parent.** -/
theorem completed_at {joins : Slice event.FlowId} {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {flow : event.FlowId} {signal : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (run : scalar.complete_local_successors gens stages index flow signal causes = ok (gens', stages', index', causes'))
    (old : StageIndexed joins gens.items.val.length stages.items.val index) (once : Listing joins stages.items.val)
    (within : Within stages.items.val) :
    CountedAt joins (·.local) gens.items.val.length flow .completed stages.items.val stages'.items.val := by
  refine ⟨(completed_indexed run old).2.2.same, fun p s at' => ?_⟩
  have asked : ∃ r, stage_index.HostStageIndex.local_successors_of index flow = ok r := by
    unfold scalar.complete_local_successors at run
    obtain ⟨r, look, _⟩ := bound run
    exact ⟨r, look⟩
  obtain ⟨r, look⟩ := asked
  have F := (completed_spec run).1
  rw [successors_named old look] at F
  obtain ⟨s', now, live, same', counts⟩ := F.stage (named_once fun p s at' => (once p s at').1) at'
  refine ⟨s', now, live, same', counts.trans ?_⟩
  have low := within p s at'
  have test : StageSpec.waiting (StageProof.required s.dependencies) (StageProof.current s.dependencies) .completed = true ↔
      (StageProof.current s.dependencies).finished ≠ (StageProof.required s.dependencies).finished := by
    simp only [StageSpec.waiting, decide_eq_true_eq]; omega
  simp only [named_iff at', test]

/-! ## Data or a message from another host -/

/-- **Bytes from another host count at exactly the stages that list their flow.** -/
theorem delivered_at {joins : Slice event.FlowId} {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {inbound : event.FlowId} {q b n : U64} {node : event.NodeId} {causes causes' : scalar.PendingCauses}
    (run : scalar.record_inbound_progress gens stages index inbound (.Segment q b n) node causes =
      ok (.Ok (), gens', stages', index', causes'))
    (old : StageIndexed joins gens.items.val.length stages.items.val index) (once : Listing joins stages.items.val) :
    CountedAt joins (·.inbound) gens.items.val.length inbound (.delivered n.val) stages.items.val stages'.items.val :=
  ⟨(noted (fixed := plannedOf) (fun _ _ => rfl) run).2.1.same,
    fun p _ at' => counted_stage run old (fun p s at' => (once p s at').2) (p := p) at'⟩

/-- Without a new cause no stage has moved. -/
theorem delivered_quiet {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {inbound : event.FlowId} {progress : scalar.InboundProgress} {node : event.NodeId} {causes causes' : scalar.PendingCauses}
    (run : scalar.record_inbound_progress gens stages index inbound progress node causes = ok (.Ok (), gens', stages', index', causes')) :
    causes.causes.val.length ≤ causes'.causes.val.length ∧
      (causes'.causes.val.length = causes.causes.val.length → stages'.items = stages.items) := by
  have loop : ∀ (give : Option (alloc.vec.Vec Usize × stage_index.ReleasableStages) → stage_index.HostStageIndex)
      (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
        (releasable : stage_index.ReleasableStages) (i : Usize),
      Sizes.Holds (scalar.record_inbound_progress_loop give back gens l inbound progress node causes successors releasable i)
        fun res => res.1 = .Ok () → (∀ s, back s = s) → causes.causes.val.length ≤ res.2.2.1.causes.val.length ∧
          (res.2.2.1.causes.val.length = causes.causes.val.length → res.2.2.2 = l) := by
    intro give gens successors
    refine scalar.record_inbound_progress_loop.fixpoint_induct give gens inbound progress node successors
      (motive := fun f => ∀ back l causes releasable i, Sizes.Holds (f back l causes releasable i)
        fun res => res.1 = .Ok () → (∀ s, back s = s) → causes.causes.val.length ≤ res.2.2.1.causes.val.length ∧
          (res.2.2.1.causes.val.length = causes.causes.val.length → res.2.2.2 = l)) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · obtain ⟨position, _, run1⟩ := bound run
        obtain ⟨g, _, run2⟩ := bound run1
        obtain ⟨stage, _, run3⟩ := bound run2
        obtain ⟨r, _, run4⟩ := bound run3
        clear run run1 run2 run3
        cases r with
        | Err e => cases same run4; exact fun bad => by cases bad
        | Ok o =>
        try dsimp only at run4
        cases o with
        | none =>
          simp only [bind_ok, uncurry] at run4
          obtain ⟨_, _, run5⟩ := bound run4
          exact step _ _ _ _ _ res run5
        | some p =>
        obtain ⟨cause, next⟩ := p
        obtain ⟨⟨s2, causes1, releasable1, back1⟩, write, run5⟩ := bound run4
        clear run4
        try simp only [uncurry] at write
        obtain ⟨⟨t, set_back⟩, set, write⟩ := bound write
        obtain ⟨_, push, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        cases same write
        obtain ⟨_, rfl⟩ := stage_set set
        try simp only [uncurry] at run5
        obtain ⟨_, _, run6⟩ := bound run5
        intro good keeps
        obtain ⟨grows, _⟩ := step _ _ _ _ _ res run6 good (fun s => keeps s)
        have one := pushed_cause push
        exact ⟨by omega, fun eq => by omega⟩
      · cases same run
        exact fun _ keeps => ⟨Nat.le_refl _, fun _ => keeps _⟩
  unfold scalar.record_inbound_progress at run
  obtain ⟨⟨o, give⟩, _, run1⟩ := bound run
  clear run
  cases o with
  | none => cases same run1; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | some p =>
  obtain ⟨successors, releasable⟩ := p
  try simp only [uncurry] at run1
  obtain ⟨⟨r, index1, causes1, l'⟩, all, run2⟩ := bound run1
  cases same run2
  exact loop give gens.items successors _ stages.items causes releasable 0#usize _ all rfl fun _ => rfl

end DispatchProof.OnSpec
