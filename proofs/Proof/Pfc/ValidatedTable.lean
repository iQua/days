import Proof.Pfc.AdmissionClass
import Proof.Pfc.InFlightRefinement
import Proof.Pfc.Validated
import Proof.Time.Batch

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.control

/-- Decompose successful execution of extracted statements. -/
theorem bound {α β : Type} {x : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind x k = ok y) : ∃ a, x = ok a ∧ k a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa only [bind_ok] using h⟩
  | vis | div => simp at h

theorem read {α : Type} {xs : Slice α} {i : Usize} {a : α}
    (h : xs.index_usize i = ok a) : xs.val[i.val]? = some a := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at h
  cases hf : xs.val[i.val]? <;> simp [hf] at h ⊢
  exact h

theorem at_index {α : Type} {xs : Slice α} {i : Usize} {a : α}
    (h : xs.val[i.val]? = some a) : xs.index_usize i = ok a := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, h]

theorem narrow (p : Usize) (h : p.val < 8) : (UScalar.cast .U8 p).val = p.val := by
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change p.val < 256; omega)

theorem lane_width (l : U32) : (UScalar.cast .Usize l).val = l.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

theorem widen_link (i : LinkId) (h : i.val ≤ Usize.max) :
    (UScalar.cast .Usize i).val = i.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

theorem increment (i : Usize) (h : i.val < Usize.max) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))

abbrev Key := NodeId × LinkId × U8
abbrev Monitors (M : Type) := core.ops.function.FnMut M Unit (Option (NodeId × PfcIngressState))
abbrev Last (L : Type) := core.ops.function.Fn L (U32 × U8) (Option U64)
abbrev Arrival (A : Type) :=
  core.ops.function.Fn A Event (FlowDescriptor × PacketDescriptor × Option LinkId)

/-- Ordinary iterator contract on the validated tables. -/
def Enumerates {M α : Type} (next : core.ops.function.FnMut M Unit (Option α)) :
    M → List α → Prop
  | it, [] => ∃ done, next.call_mut it () = ok (none, done)
  | it, x :: xs => ∃ rest, next.call_mut it () = ok (some x, rest) ∧ Enumerates next rest xs

/-- The two scratch maps in `validate/control.rs`. Their operations are
ordinary insertion, emptiness, a mutable lookup with writeback, minimum
removal and lookup. The proof of acceptance needs no particular order of
removal, only that a removal decreases the remaining number of entries. -/
structure Tables {T : Type} (ops : Timeline T) where
  slot : T → Key → Option Window
  busy : T → NodeId → Option U64
  size : T → Nat
  insert : ∀ s k w t, ops.insert s k w = ok t →
    busy t = busy s ∧ ∀ j, slot t j = if j = k then some w else slot s j
  empty : ∀ s, ops.empty s = ok true → ∀ k, slot s k = none
  get : ∀ s k old back, ops.get s k = ok (old, back) →
    old = slot s k ∧ ∀ value, value.isSome = old.isSome →
      busy (back value) = busy s ∧
      ∀ j, slot (back value) j = if j = k then value else slot s j
  popEmpty : ∀ s t, ops.pop s = ok (none, t) → ∀ k, slot s k = none
  pop : ∀ s k w t, ops.pop s = ok (some (k, w), t) →
    slot s k = some w ∧ size t < size s ∧ busy t = busy s ∧
    ∀ j, j ≠ k → slot t j = slot s j
  complete : ∀ s n time t, ops.complete s n time = ok t →
    slot t = slot s ∧ ∀ owner, busy t owner = if owner = n then some time else busy s owner
  completion : ∀ s n time, ops.completion s n = ok time → time = busy s n

end PfcControl.Validated
