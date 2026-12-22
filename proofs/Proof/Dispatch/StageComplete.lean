import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.Sizes

/-! # A stage that has finished, for the stages that wait for it

An acknowledgment of the last byte of a stage ends the stage at its host. `complete_pair` then
counts this in each stage of the host that waits for it. `completes` says what the call
changes: only the count of finished predecessors of a stage record, and the set of
stages that can be released. It holds for every transport. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes

/-- A stage record with another count of finished predecessors. -/
abbrev oneMoreDone (s : image.CollectiveStage) (count : U32) : image.CollectiveStage :=
  { s with dependencies := { s.dependencies with local_completed := count } }

/-- **One stage after a predecessor finished**: only its count changes. -/
theorem complete_stage {stage : Option image.CollectiveStage} {flow done : event.FlowId}
    {signal : scalar.CompletionSignal} {cause : scalar.PendingCollectiveProgress} {next : image.CollectiveStage}
    (run : scalar.complete_stage stage flow done signal = ok (some (cause, next))) :
    ∃ s count, stage = some s ∧ next = oneMoreDone s count := by
  unfold scalar.complete_stage at run
  cases stage with
  | none => cases same run
  | some s =>
  obtain ⟨⟨o, deps⟩, step, run⟩ := bound run
  cases o with
  | none => cases same run
  | some c =>
  cases same run
  unfold scalar.stage.complete at step
  obtain ⟨b, _, step⟩ := bound step
  split at step
  · cases same step
  obtain ⟨i, _, step⟩ := bound step
  obtain ⟨_, _, step⟩ := bound step
  cases same step
  exact ⟨s, i, rfl, rfl⟩

/-- What a lent stage table reads at a position. -/
private theorem reads {l : Slice (Option image.CollectiveStage)} {position : Usize} {s : image.CollectiveStage}
    (run : stage_index.ProbedTable0OptionCollectiveStage.stage ⟨l⟩ position = ok (some s)) :
    l.val[position.val]? = some (some s) := by
  unfold stage_index.ProbedTable0OptionCollectiveStage.stage stage_index.stage_at at run
  dsimp only at run
  split at run
  · rw [Slice.index_usize, Slice.getElem?_Usize_eq] at run
    cases h : l.val[position.val]? <;> simp [h] at run; rw [run]
  · cases same run

/-- What a lent stage table holds after a write. -/
private theorem writes {l : Slice (Option image.CollectiveStage)} {position : Usize} {v : Option image.CollectiveStage}
    {t : stage_index.ProbedTable (Option image.CollectiveStage)} {back}
    (run : stage_index.ProbedTable.set ⟨l⟩ position v = ok (t, back)) :
    t.items.val = l.val.set position.val v ∧ back = fun t => t := by
  unfold stage_index.ProbedTable.set at run
  obtain ⟨⟨_, put⟩, lend, run⟩ := bound run
  unfold Slice.index_mut_usize at lend
  obtain ⟨_, _, lend⟩ := bound lend
  cases same lend
  obtain ⟨s1, write, run⟩ := bound run
  cases same run
  unfold Slice.update at write
  split at write
  · simp at write
  · cases same write
    exact ⟨by simp, rfl⟩

/-- A relation between two stage tables that holds for one more finished predecessor of one
    stage, and so for any number of them. -/
structure Counting (R : List (Option image.CollectiveStage) → List (Option image.CollectiveStage) → Prop) : Prop where
  refl : ∀ l, R l l
  trans : ∀ {l m n}, R l m → R m n → R l n
  step : ∀ {l : List (Option image.CollectiveStage)} {i : Nat} {s : image.CollectiveStage} (count : U32),
    l[i]? = some (some s) → R l (l.set i (some (oneMoreDone s count)))

/-- The least such relation: some stages count some finished predecessors. -/
inductive StageFinishes : List (Option image.CollectiveStage) → List (Option image.CollectiveStage) → Prop where
  | refl l : StageFinishes l l
  | step {l m : List (Option image.CollectiveStage)} {i : Nat} {s : image.CollectiveStage} (count : U32) :
      l[i]? = some (some s) → StageFinishes (l.set i (some (oneMoreDone s count))) m → StageFinishes l m

theorem StageFinishes.counting : Counting StageFinishes where
  refl := .refl
  trans one two := by
    induction one with
    | refl => exact two
    | step count at' _ ih => exact .step count at' (ih two)
  step count at' := .step count at' (.refl _)

/-- **Each relation of this kind holds** where some stages counted. -/
theorem StageFinishes.gives {R} (C : Counting R) {l m : List (Option image.CollectiveStage)} (h : StageFinishes l m) : R l m := by
  induction h with
  | refl l => exact C.refl l
  | step count at' _ ih => exact C.trans (C.step count at') ih

/-- **The stages that wait for a finished stage count it.** The senders stay, and so does the
    table that finds them; of the stage records only the count changes. -/
theorem completes {R} (C : Counting R) {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {done : event.FlowId} {signal : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (run : scalar.complete_local_successors gens stages index done signal causes = ok (gens', stages', index', causes')) :
    gens' = gens ∧ R stages.items.val stages'.items.val ∧ index'.generators_by_flow = index.generators_by_flow := by
  have loop : ∀ (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
      (l : Slice (Option image.CollectiveStage)) causes releasable i,
      Holds (scalar.complete_local_successors_loop back gens l done signal causes successors releasable i)
        fun res => (∀ s, back s = s) → R l.val res.2.2.val := by
    intro gens successors
    refine scalar.complete_local_successors_loop.fixpoint_induct gens done signal successors
      (fun loop => ∀ (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) causes releasable i, Holds (loop back l causes releasable i)
        fun res => (∀ s, back s = s) → R l.val res.2.2.val) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · obtain ⟨position, _, run1⟩ := bound run
        obtain ⟨g, _, run2⟩ := bound run1
        obtain ⟨stage, look, run3⟩ := bound run2
        obtain ⟨o, finish, run4⟩ := bound run3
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
        obtain ⟨_, _, write⟩ := bound write
        cases same write
        obtain ⟨items, rfl⟩ := writes set
        obtain ⟨s, count, rfl, rfl⟩ := complete_stage finish
        simp only [uncurry] at run5
        obtain ⟨_, _, run6⟩ := bound run5
        intro keeps
        have rest := step _ _ _ _ _ res run6 fun s => keeps s
        rw [items] at rest
        exact C.trans (C.step count (reads look)) rest
      · cases same run
        exact fun keeps => by dsimp only; rw [keeps]; exact C.refl _
  unfold scalar.complete_local_successors at run
  obtain ⟨⟨o, give⟩, look, run1⟩ := bound run
  clear run
  have table : ∀ o, (give o).generators_by_flow = index.generators_by_flow := by
    unfold stage_index.HostStageIndex.local_successors_of at look
    cases views : index.stage_views with
    | none =>
      rw [views] at look
      obtain ⟨_, _, look⟩ := bound look
      cases same look; exact fun _ => rfl
    | some views' =>
      rw [views] at look
      obtain ⟨o', _, look⟩ := bound look
      cases o' with
      | none => obtain ⟨_, _, look⟩ := bound look; cases same look; exact fun _ => rfl
      | some _ =>
        obtain ⟨_, _, look⟩ := bound look
        obtain ⟨_, _, look⟩ := bound look
        cases same look; exact fun _ => rfl
  cases o with
  | none => cases same run1; exact ⟨rfl, C.refl _, table _⟩
  | some p =>
  obtain ⟨successors, releasable⟩ := p
  simp only [uncurry] at run1
  obtain ⟨⟨causes1, releasable1, l'⟩, all, run2⟩ := bound run1
  cases same run2
  exact ⟨rfl, loop gens.items successors _ stages.items causes releasable 0#usize _ all fun _ => rfl, table _⟩

/-- **What `complete_pair` leaves**, at a host with or without stage records: the state of the
    call, but for the stage records of this host, which are related by `R`, and the index, which
    keeps the table that finds the senders. -/
theorem complete_counted {R} (C : Counting R) {x y : Rust} {node : image.NodeDescriptor} {ack : image.PacketDescriptor}
    {number origin bytes : U64} {causes causes' : scalar.PendingCauses} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.complete_pair x node ack number origin bytes causes =
      ok (.Ok (), y, causes')) :
    ∃ s i stages index hs, (states x.hosts)[node.state_slot.val]? = some s ∧
      (indices x.hosts)[node.state_slot.val]? = some i ∧ y = { x with hosts := hs } ∧
      R s.stages.val stages.val ∧ index.generators_by_flow = i.index.generators_by_flow ∧
      states hs = (states x.hosts).set node.state_slot.val { s with stages := stages } ∧
      indices hs = (indices x.hosts).set node.state_slot.val { i with index := index } ∧
      tabled hs = tabled x.hosts := by
  unfold scalar.host.TransitionState.complete_pair at run
  obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
  unfold scalar.TransitionState.host_parts_mut at borrow
  obtain ⟨r0, slot, borrow⟩ := bound borrow
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at borrow
  obtain ⟨⟨o, entry⟩, read, borrow⟩ := bound borrow
  cases o with
  | none => cases same borrow; simp at run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at borrow
  cases same borrow
  simp only [uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  have plain : ∃ s' i' stages index hs, (states x.hosts)[node.state_slot.val]? = some s' ∧
      (indices x.hosts)[node.state_slot.val]? = some i' ∧ { x with hosts := entry (some (s, i)) } = { x with hosts := hs } ∧
      R s'.stages.val stages.val ∧ index.generators_by_flow = i'.index.generators_by_flow ∧
      states hs = (states x.hosts).set node.state_slot.val { s' with stages := stages } ∧
      indices hs = (indices x.hosts).set node.state_slot.val { i' with index := index } ∧
      tabled hs = tabled x.hosts :=
    ⟨s, i, s.stages, i.index, _, at' ▸ E.state, at' ▸ E.index, rfl, C.refl _, rfl, at' ▸ E.stored _ _, at' ▸ E.indexed _ _, E.formed _ _⟩
  cases o1 with
  | none => cases same run; exact plain
  | some position =>
    obtain ⟨o, look, run⟩ := bound run
    split at run
    · cases same run; exact plain
    obtain ⟨r1, _, run⟩ := bound run
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok delay =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨gens, stages, index, causes1⟩, all, run⟩ := bound run
    simp only [uncurry] at run
    cases same run
    obtain ⟨rfl, counts, table⟩ := completes C all
    exact ⟨s, i, ⟨stages.items⟩, index, _, at' ▸ E.state, at' ▸ E.index, rfl, counts, table,
      at' ▸ E.stored _ _, at' ▸ E.indexed _ _, E.formed _ _⟩

end DispatchProof.HostArm
