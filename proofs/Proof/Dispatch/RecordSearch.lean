import Proof.Dispatch.Armed
import Proof.Dispatch.Unrecorded

/-! # The selective record of a flow

The validator searches the record of a flow with `selective::find_sender`, and the engine with `selective::find_sender_mut`. Both find the
same record (`mut_found`, `found_of_mut`), and `recordFor` names it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- What the validator finds, the engine finds as well. -/
theorem mut_found {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {found}
    (look : scalar.selective.find_sender sel flow = ok found) :
    ∃ back, scalar.selective.find_sender_mut sel flow = ok (found, back) := by
  cases sel with
  | none => cases same look; exact ⟨_, rfl⟩
  | some state =>
    unfold scalar.selective.find_sender at look
    unfold scalar.selective.find_sender_mut
    dsimp only at look ⊢
    obtain ⟨o, search, look⟩ := bound look
    rw [search, bind_ok]
    cases o with
    | none => cases same look; exact ⟨_, rfl⟩
    | some i =>
      obtain ⟨t, read, look⟩ := bound look
      cases same look
      unfold Slice.index_usize at read
      unfold Slice.index_mut_usize Slice.index_usize
      dsimp only at read ⊢
      split at read
      · simp at read
      · rename_i at'
        cases same read
        exact ⟨fun o => some { state with senders := state.senders.set i (o.getD t) }, by
          simp only [bind_tc_ok]
          rw [bind_ok]
          refine congrArg ok (congrArg (Prod.mk _) (funext fun o => ?_))
          cases o <;> rfl⟩

/-- What the engine finds, the validator finds as well. -/
theorem found_of_mut {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {found back}
    (look : scalar.selective.find_sender_mut sel flow = ok (found, back)) : scalar.selective.find_sender sel flow = ok found := by
  obtain ⟨o, one⟩ := record_search_ends sel flow
  obtain ⟨_, two⟩ := mut_found one
  cases same (look.symm.trans two)
  exact one

/-- **`recordFor` is what the validator finds.** -/
theorem recordFor_of {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {found}
    (look : scalar.selective.find_sender sel flow = ok found) : recordFor sel flow = found := by
  obtain ⟨_, look⟩ := mut_found look
  cases found with
  | none => exact recordFor_none look
  | some _ => exact recordFor_some look

end DispatchProof.HostArm
