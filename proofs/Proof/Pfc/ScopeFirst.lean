import Proof.Pfc.ScopeCounts
import Proof.Pfc.ScopePaths

/-! Raw resident descriptors determine the active reverse suffix. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

abbrev Position (P : Type) := core.ops.function.Fn P PayloadId Usize

def starts (pos : PayloadId → Usize) (packets : List PacketDescriptor) : List Nat :=
  packets.filterMap fun d => match d.kind with
    | .Feedback => some (pos d.id).val
    | _ => none

variable {I P : Type} {read : Iter I PacketDescriptor} {location : Position P}
  {ctx : P} {it : I} {packets : List PacketDescriptor} {pos : PayloadId → Usize}

private theorem minimum_from (scan : Enumerates read it packets)
    (get : ∀ d ∈ packets, location.call ctx d.id = ok (pos d.id)) (current : Usize) :
    ∃ j, first_loop read location it ctx current = ok j ∧
      ∀ i, j.val ≤ i ↔ current.val ≤ i ∨ ∃ k ∈ starts pos packets, k ≤ i := by
  induction packets generalizing it current with
  | nil =>
    obtain ⟨_, endOfGroup⟩ := scan
    rw [first_loop.eq_def]
    exact ⟨current, by simp [endOfGroup], by simp [starts]⟩
  | cons d ds ih =>
    obtain ⟨rest, head, more⟩ := scan
    have tail := ih more (fun e h => get e (.tail _ h))
    rw [first_loop.eq_def]
    simp only [head, bind_ok, uncurry]
    cases tag : d.kind with
    | Feedback =>
      simp only [get d (.head _), bind_ok, UScalar.lt_equiv]
      split
      · rename_i before
        obtain ⟨j, run, h⟩ := tail (pos d.id)
        refine ⟨j, run, fun i => ?_⟩
        rw [h]
        simp only [starts, List.filterMap_cons, tag, List.mem_cons, or_and_right, exists_or,
          exists_eq_left]
        exact ⟨Or.inr, fun h => h.elim (fun hi => .inl (by omega)) id⟩
      · rename_i after
        obtain ⟨j, run, h⟩ := tail current
        refine ⟨j, run, fun i => ?_⟩
        rw [h]
        simp only [starts, List.filterMap_cons, tag, List.mem_cons, or_and_right, exists_or,
          exists_eq_left]
        exact ⟨fun h => h.imp_right Or.inr, fun h =>
          h.elim Or.inl (fun h => h.imp_left (fun hi => by omega))⟩
    | _ =>
      obtain ⟨j, run, h⟩ := tail current
      exact ⟨j, run, by simpa [starts, tag] using h⟩

/-- Taking the minimum considers exactly the still selectable hops
of resident generic feedback. No sentinel can stand for a real hop. -/
theorem first_refines (scan : Enumerates read it packets)
    (get : ∀ d ∈ packets, location.call ctx d.id = ok (pos d.id)) :
    ∃ j, first read location it ctx = ok j ∧
      ∀ i < Usize.max, j.val ≤ i ↔ ∃ k ∈ starts pos packets, k ≤ i := by
  obtain ⟨j, run, h⟩ := minimum_from scan get core.num.Usize.MAX
  refine ⟨j, run, fun i small => ?_⟩
  rw [h, or_iff_right]
  exact Nat.not_le.mpr small

end PfcControl.Scope
