import Proof.Dispatch.AnswerCase
import Proof.Dispatch.Edges
import Proof.Words

/-! # Flows without a selective record

A host with selective RoCE has a table of records, one for each selective sender. The handlers search it for the flow of a
packet. The search always ends, and for a flow without a record it finds nothing. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- The host has no selective record for the flow. -/
def Bare (selective : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Prop :=
  ∃ back, scalar.selective.find_sender_mut selective flow = ok (none, back)

/-- The search in a table of records always ends. -/
private theorem searched {items : Slice roce_selective.RoceSelectiveSenderState} {flow : event.FlowId} : ∀ (n : Nat) (low high : Usize),
    high.val - low.val ≤ n → high.val ≤ items.val.length → scalar.flow_position_loop
      roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow low high ⦃ res => res.1 = flow ⦄ := by
  intro n
  induction n with
  | zero =>
    intro low high far _
    rw [scalar.flow_position_loop]
    rw [ite_eq_right (by scalar_tac)]
    simp
  | succ n ih =>
    intro low high far room
    rw [scalar.flow_position_loop]
    split
    · step as ⟨i, hi⟩
      step as ⟨half, hh⟩
      step as ⟨middle, hm⟩
      step as ⟨t, ht⟩
      simp only [roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, bind_ok]
      split
      · step as ⟨next, hn⟩
        exact ih next high (by scalar_tac) room
      · exact ih low middle (by scalar_tac) (by scalar_tac)
    · simp

/-- The engine's own search in a table of records always ends. -/
theorem search_ends (state : roce_selective.HostSelectiveRoceState) (flow : event.FlowId) :
    ∃ o, scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow
      state.senders flow = ok o := by
  obtain ⟨⟨f, low⟩, loop, _⟩ := Protocols.success (searched (items := state.senders) (flow := flow) _ 0#usize
    (Slice.len state.senders) (Nat.le_refl _) (by simp))
  unfold scalar.flow_position
  dsimp only
  rw [loop, bind_ok]
  simp only [uncurry]
  split
  · rename_i inside
    obtain ⟨t, read, _⟩ := Protocols.success (Slice.index_usize_spec state.senders low (by simpa [UScalar.lt_equiv] using inside))
    rw [read, bind_ok]
    simp only [roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, bind_ok,
      event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]
    split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- So the search for a record of the flow always ends. -/
theorem record_search_ends (sel : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) :
    ∃ found, scalar.selective.find_sender sel flow = ok found := by
  cases sel with
  | none => exact ⟨_, rfl⟩
  | some state =>
    obtain ⟨o, search⟩ := search_ends state flow
    simp only [scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok]
    unfold roce_selective.HostSelectiveRoceState.senders at search
    rw [search, bind_ok]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some position =>
      obtain ⟨t, at', _⟩ := position_flow search
      dsimp only
      unfold Slice.index_usize
      rw [show state.senders[position]? = some t from at', bind_ok]
      exact ⟨_, rfl⟩

/-- **A flow without a record**, for the engine's own search. -/
theorem unrecorded_bare {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    (none' : Edges.Unrecorded sel flow) : Bare sel flow := by
  cases sel with
  | none => exact ⟨_, rfl⟩
  | some state =>
    obtain ⟨put, parts, _⟩ := SelectiveProof.sender_parts_refines state flow
    simp only [Bare, scalar.selective.find_sender_mut, parts, bind_ok, uncurry]
    obtain ⟨o, search⟩ := search_ends state flow
    unfold roce_selective.HostSelectiveRoceState.senders at search
    rw [search, bind_ok]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some position =>
      obtain ⟨t, at', named⟩ := position_flow search
      exact absurd (same named ▸ List.mem_map_of_mem (List.mem_of_getElem? at')) (none' _ rfl)

end DispatchProof.HostArm
