import Proof.Dispatch.Completion
import Proof.Selective.Lookup

/-! # The two parts of a selective lookup

A lookup by the engine returns the same recovery row as the validator, paired with
the controller of this flow. A host can have flows with and without controllers. -/

namespace RustTime.roce_selective.HostSelectiveRoceState

abbrev senders (h : HostSelectiveRoceState) := (SelectiveProof.rowsOf h).senders
abbrev receivers (h : HostSelectiveRoceState) := (SelectiveProof.rowsOf h).receivers

end RustTime.roce_selective.HostSelectiveRoceState

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective Completion
open SelectiveProof (deref_refines rowsOf sender_parts_refines)

variable {sel : Option HostSelectiveRoceState} {flow : event.FlowId}

def controlFor (pairs : Option HostSelectiveRoceState) (f : event.FlowId) : Option nscc.NsccSender :=
  pairs.bind fun h => SelectiveProof.controlOf h f

def receivedFor (pairs : Option HostSelectiveRoceState) (f : event.FlowId) : Option U64 :=
  pairs.bind fun h => SelectiveProof.receivedOf h f

/-- The recovery row that the validator finds. -/
def recordFor (pairs : Option HostSelectiveRoceState) (f : event.FlowId) : Option RoceSelectiveSenderState :=
  match (scalar.selective.find_sender pairs f).match with
  | .ok row => row
  | _ => none

theorem recordFor_of {found} (look : scalar.selective.find_sender sel flow = ok found) :
    recordFor sel flow = found := by rw [recordFor, look]; rfl

theorem recordFor_rows {h k : HostSelectiveRoceState} (rows : h.senders = k.senders) :
    recordFor (some h) flow = recordFor (some k) flow := by
  simp only [recordFor, scalar.selective.find_sender, deref_refines, bind_ok]
  rw [show (rowsOf h).senders = (rowsOf k).senders from rows]

/-- Whatever the validator finds, the engine also finds, with this flow's controller. -/
theorem mut_found {found} (look : scalar.selective.find_sender sel flow = ok found) :
    ∃ back, scalar.selective.find_sender_mut sel flow =
      ok (found.map (fun s => (s, controlFor sel flow)), back) := by
  cases sel with
  | none => cases same look; exact ⟨_, rfl⟩
  | some h =>
    obtain ⟨put, parts, _⟩ := sender_parts_refines h flow
    simp only [scalar.selective.find_sender, deref_refines, bind_ok] at look
    simp only [scalar.selective.find_sender_mut, parts, bind_ok, uncurry]
    obtain ⟨o, search, look⟩ := bound look
    rw [search, bind_ok]
    cases o with
    | none => cases same look; exact ⟨_, rfl⟩
    | some i =>
      obtain ⟨t, read, look⟩ := bound look
      cases same look
      simp only [Slice.index_mut_usize, read, bind_tc_ok, bind_ok, uncurry]
      exact ⟨_, rfl⟩

/-- A successful mutable search gives the shared result on its first projection. -/
theorem found_of_mut {found back} (look : scalar.selective.find_sender_mut sel flow = ok (found, back)) :
    scalar.selective.find_sender sel flow = ok (found.map Prod.fst) := by
  cases found with
  | some pair =>
    obtain ⟨s, c⟩ := pair
    obtain ⟨_, _, _, _, _, reads, _⟩ := SelectiveProof.find_sender_spec look
    exact reads
  | none =>
    cases sel with
    | none => rfl
    | some h =>
      obtain ⟨put, parts, _⟩ := sender_parts_refines h flow
      simp only [scalar.selective.find_sender_mut, parts, bind_ok, uncurry] at look
      obtain ⟨o, search, look⟩ := bound look
      cases o with
      | none => simp only [scalar.selective.find_sender, deref_refines, bind_ok, search, Option.map_none]
      | some i => obtain ⟨_, _, look⟩ := bound look; cases same look

theorem recordFor_some {s c back}
    (look : scalar.selective.find_sender_mut sel flow = ok (some (s, c), back)) :
    recordFor sel flow = some s := recordFor_of (found_of_mut look)

theorem controlFor_some {s c back}
    (look : scalar.selective.find_sender_mut sel flow = ok (some (s, c), back)) :
    controlFor sel flow = c := by
  obtain ⟨_, _, rfl, _, rfl, _⟩ := SelectiveProof.find_sender_spec look
  rfl

theorem recordFor_none {back}
    (look : scalar.selective.find_sender_mut sel flow = ok (none, back)) : recordFor sel flow = none :=
  recordFor_of (found_of_mut look)

/-- Looking up a missing row and returning the borrow leaves both tables intact. -/
theorem absent_unchanged {back} (look : scalar.selective.find_sender_mut sel flow = ok (none, back)) :
    back none = sel := by
  cases sel with
  | none => cases same look; rfl
  | some h =>
    obtain ⟨put, parts, keep, _⟩ := sender_parts_refines h flow
    simp only [scalar.selective.find_sender_mut, parts, bind_ok, uncurry] at look
    obtain ⟨o, _, look⟩ := bound look
    cases o with
    | none => cases same look; exact congrArg some keep
    | some i => obtain ⟨_, _, look⟩ := bound look; cases same look

end DispatchProof.HostArm
