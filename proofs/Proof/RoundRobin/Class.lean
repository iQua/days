import Proof.RoundRobin.Words

/-! Class projection and the exact eligible descriptor at a class head. -/

namespace RoundProof

open Aeneas Aeneas.Std Result LeanGuard.Days.Semantics
open RustTime.scalar RustTime.image

theorem class_mod (flow : U64) (n : Usize) (positive : 0 < n.val) :
    ∃ c, scheduler_class flow n = ok (some c) ∧ c.val = flow.val % n.val := by
  have nw : (UScalar.cast .U64 n).val ≠ 0 := by rw [widen]; omega
  obtain ⟨k, op, hv⟩ := Protocols.success (U64.rem_spec flow nw)
  rw [widen] at hv
  have small : k.val < n.val := hv ▸ Nat.mod_lt flow.val positive
  refine ⟨UScalar.cast .Usize k, ?_, (narrow small).trans hv⟩
  simp only [scheduler_class, UScalar.eq_equiv, show (0#usize).val = 0 by simp,
    Nat.ne_of_gt positive, ↓reduceIte, lift, bind_ok, op]

theorem scheduler_class_refines (flow : U64) (n : Usize) :
    ∃ c, scheduler_class flow n = ok c ∧ c.map (·.val) = RoundSpec.classOf flow.val n.val := by
  by_cases zero : n.val = 0
  · exact ⟨none, by simp [scheduler_class, UScalar.eq_equiv, zero], by simp [RoundSpec.classOf, zero]⟩
  obtain ⟨i, run, eq⟩ := class_mod flow n (Nat.pos_of_ne_zero zero)
  exact ⟨some i, run, by simp [eq, RoundSpec.classOf, zero]⟩

def Found (xs : Slice PacketDescriptor) (o : Option Usize) (h : Option Packet) : Prop :=
  match o with
  | none => h = none
  | some i => ∃ x, xs.val[i.val]? = some x ∧ h = some (packet x)

private theorem scan (xs : Slice PacketDescriptor) (n c : Usize) (lt : c.val < n.val)
    (i : Usize) (bound : i.val ≤ xs.val.length) :
    ∃ o, round_robin.head_loop xs n c i = ok o ∧ Found xs o
      (((xs.val.drop i.val).map packet).find? (fun p => packetClass p n.val == c.val)) := by
  rw [round_robin.head_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    exact ⟨none, rfl, by simp [Found, show i.val = xs.val.length by omega]⟩
  case isTrue =>
    rename_i more
    obtain ⟨next, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change next.val = i.val + 1 at step
    obtain ⟨o, call, result⟩ := scan xs n c lt next (by omega)
    obtain ⟨k, cls, mod⟩ := class_mod xs.val[i.val].flow n (by omega)
    rw [List.drop_eq_getElem_cons more, List.map_cons, List.find?_cons]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem more,
      bind_ok, cls, UScalar.eq_equiv, add, call]
    have eq : packetClass (packet xs.val[i.val]) n.val = k.val := mod.symm
    by_cases hit : k.val = c.val
    · refine ⟨some i, by simp [hit], ?_⟩
      simp [Found, eq, hit, more]
    · refine ⟨o, by simp [hit], ?_⟩
      simpa only [eq, beq_eq_false_iff_ne.mpr hit, ← step] using result
termination_by xs.val.length - i.val
decreasing_by omega

theorem head_refines (xs : Slice PacketDescriptor) (n c : Usize) (lt : c.val < n.val) :
    ∃ o, round_robin.head xs n c = ok o ∧ Found xs o (modelHeads xs n c.val) := by
  obtain ⟨o, run, found⟩ := scan xs n c lt 0#usize (by simp)
  exact ⟨o, run, by simpa [modelHeads, first_eligible _ _ lt] using found⟩

theorem head_width (xs : Slice PacketDescriptor) (n : Usize) (i : Nat) (p : Packet)
    (lt : i < n.val) (h : modelHeads xs n i = some p) : p.sizeBytes < 2^64 := by
  obtain ⟨c, rfl⟩ := class_word n i lt
  obtain ⟨o, _, found⟩ := head_refines xs n c lt
  rw [h] at found
  cases o with
  | none => contradiction
  | some j =>
    obtain ⟨x, _, eq⟩ := found
    rw [Option.some.inj eq]
    exact BitVec.isLt x.size_bytes.bv

end RoundProof
