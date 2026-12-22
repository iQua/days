import Proof.Dispatch.Turn

/-! # Whose tick a pacing timer is

`TransitionState::tick_owner` reads the first sender of the timer's flow on this host and
decides whose tick it is: a compute stage, a DCQCN source or a rate source. `Owned` is
that decision, as a function of the host. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- **The owner of a tick**: the kind of source, and its position on the host. -/
def Kept.owned (k : Kept) (flow : event.FlowId) (found : Option (scalar.TickSource × Usize)) : Prop :=
  ∃ i owners, k.index = some i ∧ stage_index.HostStageIndex.generators_of i.index flow = ok (owners, i.index) ∧
    match found with
    | none => owners.val = []
    | some (source, position) => (∃ f, owners.val[0]? = some (f, position)) ∧
        scalar.tick_source owners (alloc.vec.Vec.deref k.state.generators) (alloc.vec.Vec.deref k.state.stages) = ok source

theorem Kept.owned_once {k : Kept} {flow : event.FlowId} {found found' : Option (scalar.TickSource × Usize)}
    (one : k.owned flow found) (two : k.owned flow found') : found = found' := by
  obtain ⟨i, owners, index, read, one⟩ := one
  obtain ⟨i', owners', index', read', two⟩ := two
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl := (Prod.mk.inj (same (read.symm.trans read'))).1
  rcases found with _ | ⟨source, position⟩ <;> rcases found' with _ | ⟨source', position'⟩
  · rfl
  · obtain ⟨⟨_, at'⟩, _⟩ := two; simp only at one; rw [one] at at'; cases at'
  · obtain ⟨⟨_, at'⟩, _⟩ := one; simp only at two; rw [two] at at'; cases at'
  · obtain ⟨⟨_, at1⟩, kind1⟩ := one
    obtain ⟨⟨_, at2⟩, kind2⟩ := two
    obtain rfl := same (kind1.symm.trans kind2)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (at1.symm.trans at2))
    rfl

private theorem indexed {T : Type} {s : Slice T} {i : Usize} {v : T} (read : Slice.index_usize s i = ok v) :
    s.val[i.val]? = some v := by
  unfold Slice.index_usize at read
  change (match s.val[i.val]? with | none => _ | some x => _) = _ at read
  split at read
  · simp at read
  · rename_i at'; cases same read; exact at'

private theorem reads {T : Type} {s : Slice T} {i : Usize} {v : T} (at' : s.val[i.val]? = some v) :
    Slice.index_usize s i = ok v := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with | none => _ | some x => _) = _
  rw [at']

/-- **The owner is the sender that the search of the flow finds.** -/
theorem owner_first {i : stage_index.HostStageIndex} {flow f : event.FlowId} {owners : Slice (event.FlowId × Usize)}
    {position : Usize} (run : stage_index.HostStageIndex.generators_of i flow = ok (owners, i))
    (head : owners.val[0]? = some (f, position)) :
    stage_index.HostStageIndex.first_generator i flow = ok (some position, i) := by
  suffices stage_index.KeyedList.first_position i.generators_by_flow flow = ok (some position) by
    unfold stage_index.HostStageIndex.first_generator
    rw [this]
    simp only [bind_ok, stage_index.StageScanProbe.note]
  unfold stage_index.HostStageIndex.generators_of at run
  obtain ⟨s, view, run⟩ := bound run
  obtain ⟨entries, cut, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨rfl, _⟩ := Prod.mk.inj (same run)
  unfold stage_index.entries_of at cut
  obtain ⟨start, search, cut⟩ := bound cut
  obtain ⟨last, walk, cut⟩ := bound cut
  have cut : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, last⟩ s = ok entries := cut
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at cut
  dsimp only at cut
  split at cut
  case isFalse => simp at cut
  rename_i order
  cases same cut
  have order : start.val ≤ last.val ∧ last.val ≤ s.val.length := by simpa using order
  -- The slice is not empty, so its first entry was compared with the flow.
  have some' : start.val < last.val ∧ s.val[start.val]? = some (f, position) := by
    simp only [List.slice, Slice.from_val] at head
    rw [List.getElem?_take] at head
    split at head
    · rename_i less
      rw [List.getElem?_drop, Nat.add_zero] at head
      exact ⟨by omega, head⟩
    · cases head
  have equal : f = flow := by
    rw [stage_index.entries_of_loop] at walk
    split at walk
    · obtain ⟨⟨f', _⟩, read, walk⟩ := bound walk
      obtain ⟨b, test, walk⟩ := bound walk
      have := (indexed read).symm.trans some'.2
      cases Option.some.inj this
      cases b with
      | true =>
        have := same test
        simpa [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] using test
      | false =>
        cases same walk; exact absurd some'.1 (Nat.lt_irrefl _)
    · cases same walk; exact absurd some'.1 (Nat.lt_irrefl _)
  have found : stage_index.position_at s start flow = ok (some position) := by
    unfold stage_index.position_at
    have inside : start < Slice.len s := by
      have := (List.getElem?_eq_some_iff.mp some'.2).1
      simpa using this
    dsimp only
    rw [ite_eq_left inside, reads some'.2]
    simp [equal, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]
  unfold stage_index.KeyedList.first_position
  cases table : i.generators_by_flow with
  | One entry =>
    rw [table] at view
    cases same view
    have zero : start = 0#usize := by
      have := (List.getElem?_eq_some_iff.mp some'.2).1
      have size : (Array.to_slice entry).val.length = 1 := by simp
      apply UScalar.eq_of_val_eq
      simp only [size] at this
      simpa using this
    subst zero
    simpa only [lift, bind_ok] using found
  | Many entries =>
    rw [table] at view
    cases same view
    simp only [search, bind_ok]
    exact found

/-- A host without stages has no compute tick. -/
theorem steady {owners : Slice (event.FlowId × Usize)} {generators : Slice image.FlowGeneratorState}
    {stages : Slice (Option image.CollectiveStage)} {source : scalar.TickSource} (unstaged : ∀ o ∈ stages.val, o = none)
    (run : scalar.tick_source owners generators stages = ok source) : source ≠ .Compute := by
  have calm : ∀ (n : Nat) {i : Usize} {dcqcn : Bool} {res}, owners.val.length - i.val = n →
      scalar.tick_source_loop owners generators stages false dcqcn i = ok res → res.1 = false := by
    intro n
    induction n with
    | zero =>
      intro i dcqcn res left run
      rw [scalar.tick_source_loop] at run
      split at run
      · rename_i less; have : i.val < owners.val.length := by simpa using less
        omega
      · cases same run; rfl
    | succ n ih =>
      intro i dcqcn res left run
      rw [scalar.tick_source_loop] at run
      split at run
      · obtain ⟨⟨_, position⟩, _, run⟩ := bound run
        obtain ⟨c, compute, run⟩ := bound run
        obtain ⟨d, _, run⟩ := bound run
        obtain ⟨i2, next, run⟩ := bound run
        have no : c = false := by
          simp only [Bool.false_eq_true, ite_false] at compute
          obtain ⟨o, read, compute⟩ := bound compute
          have : o = none := by
            unfold stage_index.stage_at at read
            dsimp only at read
            split at read
            · exact unstaged o (List.mem_of_getElem? (indexed read))
            · exact (same read).symm
          subst this
          exact (same compute).symm
        subst no
        have step : i2.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [next] at this; simpa using this.2.1
        exact ih (by omega) run
      · cases same run; rfl
  unfold scalar.tick_source at run
  obtain ⟨⟨c, d⟩, loop, run⟩ := bound run
  obtain rfl : c = false := calm _ rfl loop
  cases d <;> simp at run <;> rw [← run] <;> simp

/-- **The shipped search** of the owner leaves the state as it was. -/
theorem tick_owned {sentBits : SentBits} {x y : Rust} {node : image.NodeDescriptor} {flow : event.FlowId}
    {found : Option (scalar.TickSource × Usize)} {t : scalar.HostTables} {h : image.HostState}
    (whole : x.local_node = none) (table : x.hosts = .Table t) (stateAt : t.states.val[node.state_slot.val]? = some h)
    (run : scalar.TransitionState.tick_owner x node flow = ok (.Ok found, y)) :
    y = x ∧ (rowOf sentBits x node.state_slot.val h).rest.owned flow found := by
  unfold scalar.TransitionState.tick_owner at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  unfold scalar.HostStore.entry_mut at read
  rw [table] at read
  dsimp only at read
  split at read
  case isFalse => cases same read; simp at run
  split at read
  case isFalse => cases same read; simp at run
  obtain ⟨⟨s, putHost⟩, host, read⟩ := bound read
  obtain ⟨⟨i, putIndex⟩, index, read⟩ := bound read
  cases same read
  obtain ⟨hostAt, hostPut⟩ := SwitchArm.taken host
  obtain ⟨indexAt, indexPut⟩ := SwitchArm.taken index
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [at'] at hostAt hostPut indexAt indexPut
  obtain rfl := Option.some.inj (hostAt.symm.trans stateAt)
  have back : ({ x with hosts := .Table { states := putHost s, indices := putIndex i } } : Rust) = x := by
    have one : putHost s = t.states := by
      apply alloc.vec.Vec.ext
      rw [hostPut]
      obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp hostAt
      conv_lhs => rw [← eq, List.set_getElem_self]
    have two : putIndex i = t.indices := by
      apply alloc.vec.Vec.ext
      rw [indexPut]
      obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp indexAt
      rw [← eq, List.set_getElem_self]
    rw [one, two, ← table]
  have indexed' : (rowOf sentBits x node.state_slot.val s).rest.index = some i := by
    change (indices x.hosts)[node.state_slot.val]? = _
    rw [table]; exact indexAt
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨owners, i'⟩, search, run⟩ := bound run
  have still : i' = i.index := by
    unfold stage_index.HostStageIndex.generators_of at search
    obtain ⟨_, _, search⟩ := bound search
    obtain ⟨_, _, search⟩ := bound search
    obtain ⟨_, _, search⟩ := bound search
    obtain ⟨_, note, search⟩ := bound search
    cases same note
    exact (Prod.mk.inj (same search)).2.symm
  subst still
  obtain ⟨b, empty, run⟩ := bound run
  have empty : b = owners.val.isEmpty := by
    rw [← same empty]; cases h : owners.val <;> simp [h]
  split at run
  · rename_i on
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (same run)
    cases eq
    exact ⟨back, i, owners, indexed', search, by rw [on] at empty; simpa using empty.symm⟩
  · obtain ⟨source, kind, run⟩ := bound run
    obtain ⟨⟨f, position⟩, first, run⟩ := bound run
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (same run)
    cases eq
    exact ⟨back, i, owners, indexed', search, ⟨f, by simpa using indexed first⟩, kind⟩

end DispatchProof.HostArm
