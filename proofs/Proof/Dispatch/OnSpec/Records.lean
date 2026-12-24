import Proof.Dispatch.RoceFeedback

/-! # Whether a host has a selective record for a flow

The records of a host change in a run, but not their flows. The engine searches them by flow only, so its answer to this
question is the same in each state of the run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DispatchProof.Completion HostArm Protocols

/-- The loop of the search in the records of the senders. -/
abbrev positionLoop := @scalar.flow_position_loop _ roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow

/-- Two tables with the same flows have a record of the same flow at each place. -/
theorem read_alike {s t : Slice roce_selective.RoceSelectiveSenderState} (same : t.val.map (·.flow) = s.val.map (·.flow)) {i : Usize}
    (inside : i.val < s.length) : ∃ x y, Slice.index_usize s i = ok x ∧ Slice.index_usize t i = ok y ∧ y.flow = x.flow := by
  have there : i.val < t.length := by
    have := congrArg List.length same
    simp only [List.length_map] at this
    exact Nat.lt_of_lt_of_eq inside this.symm
  obtain ⟨x, read, at'⟩ := success (Slice.index_usize_spec s i inside)
  obtain ⟨y, read', at''⟩ := success (Slice.index_usize_spec t i there)
  refine ⟨x, y, read, read', ?_⟩
  have := congrArg (·[i.val]?) same
  simp only [List.getElem?_map] at this
  rw [show t.val[i.val]? = some y from at'' ▸ List.getElem?_eq_getElem there, show s.val[i.val]? = some x from at' ▸ List.getElem?_eq_getElem inside] at this
  exact Option.some.inj this

/-- The search reads only the flows of the records. -/
theorem searched_alike {s t : Slice roce_selective.RoceSelectiveSenderState} {flow : event.FlowId}
    (same : t.val.map (·.flow) = s.val.map (·.flow)) (n : Nat) : ∀ (low high : Usize), high.val - low.val ≤ n → high.val ≤ s.length →
      ∃ r, positionLoop s flow low high = ok r ∧ positionLoop t flow low high = ok r := by
  unfold positionLoop
  induction n with
  | zero =>
    intro low high far _
    rw [scalar.flow_position_loop, scalar.flow_position_loop.eq_def _ t, ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    exact ⟨_, rfl, rfl⟩
  | succ n ih =>
    intro low high far room
    rw [scalar.flow_position_loop, scalar.flow_position_loop.eq_def _ t]
    split
    · rename_i less
      obtain ⟨i, e1, v1⟩ := success (Usize.sub_spec (x := high) (y := low) (by scalar_tac))
      obtain ⟨half, e2, v2⟩ := success (Usize.div_spec i (y := 2#usize) (by simp))
      obtain ⟨middle, e3, v3⟩ := success (Usize.add_spec (x := low) (y := half) (by scalar_tac))
      obtain ⟨x, y, e4, e5, eq⟩ := read_alike same (i := middle) (by scalar_tac)
      simp only [e1, e2, e3, e4, e5, bind_ok, roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, eq]
      split
      · obtain ⟨next, e6, v6⟩ := success (Usize.add_spec (x := middle) (y := 1#usize) (by scalar_tac))
        simp only [e6, bind_ok]
        exact ih next high (by scalar_tac) room
      · exact ih low middle (by scalar_tac) (by scalar_tac)
    · exact ⟨_, rfl, rfl⟩

/-- **Whether a host has a record for a flow** depends only on the fixed part of its records. -/
theorem bare_same {sel sel' : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    (same : recorded sel' = recorded sel) (bare : Bare sel flow) : Bare sel' flow := by
  cases sel with
  | none => cases sel' with
    | none => exact ⟨_, rfl⟩
    | some _ => cases same
  | some s =>
  cases sel' with
  | none => cases same
  | some t =>
  have flows : t.senders.val.map (·.flow) = s.senders.val.map (·.flow) := congrArg Prod.fst (Option.some.inj same)
  have size : Slice.len t.senders = Slice.len s.senders := by
    have := congrArg List.length flows
    simp only [List.length_map] at this
    exact UScalar.eq_of_val_eq (by simpa using this)
  obtain ⟨⟨f, low⟩, l1, l2⟩ := searched_alike (flow := flow) flows _ 0#usize (Slice.len s.senders) (Nat.le_refl _) (by simp)
  obtain ⟨back, bare⟩ := bare
  unfold positionLoop at l1 l2
  unfold Bare scalar.selective.find_sender_mut scalar.flow_position at *
  dsimp only at bare ⊢
  rw [size]
  simp only [l1, l2, bind_ok, uncurry] at bare ⊢
  by_cases inside : low < Slice.len s.senders
  · obtain ⟨x, y, e4, e5, eq⟩ := read_alike flows (i := low) (by simpa [UScalar.lt_equiv] using inside)
    simp only [ite_eq_left inside, e4, e5, bind_ok, roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, eq,
      event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] at bare ⊢
    split at bare
    · rename_i hit
      simp only [bind_ok] at bare
      obtain ⟨_, _, bare⟩ := bound bare
      simp [uncurry] at bare
    · rename_i miss
      simp only [ite_eq_right miss, bind_ok]
      exact ⟨_, rfl⟩
  · simp only [ite_eq_right inside, bind_ok]
    exact ⟨_, rfl⟩
end DispatchProof.OnSpec
