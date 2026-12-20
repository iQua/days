import Proof.RoundRobin.Words

/-! Shared admission check of a nonempty service opportunity. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime.scalar
open Aeneas.Std.alloc.vec (Vec)

private theorem positive (xs : Slice U64) (i : Usize) (bound : i.val ≤ xs.val.length) :
    ∃ b, round_robin.valid_loop xs i = ok b ∧
      (b = true ↔ ∀ x ∈ xs.val.drop i.val, 0 < x.val) := by
  rw [round_robin.valid_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse => exact ⟨true, rfl, by simp [show i.val = xs.val.length by omega]⟩
  case isTrue =>
    rename_i more
    obtain ⟨j, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at step
    obtain ⟨b, run, eq⟩ := positive xs j (by omega)
    rw [List.drop_eq_getElem_cons more]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem more, bind_ok,
      UScalar.eq_equiv, show (0#u64).val = 0 by rfl, add, run]
    by_cases zero : xs.val[i.val].val = 0
    · exact ⟨false, by simp [zero], by rw [List.forall_mem_cons]; simp [zero]⟩
    · have pos := Nat.pos_of_ne_zero zero
      exact ⟨b, by simp [zero], by simpa [pos, ← step] using eq⟩
termination_by xs.val.length - i.val
decreasing_by omega

theorem guard_refines (q d : Vec U64) (u : U64) :
    ∃ b, round_robin.valid q.deref d.len u = ok b ∧
      (b = true ↔ Drr.WellFormed (values q) (values d) u.val) := by
  obtain ⟨b, run, iff⟩ := positive q.deref 0#usize (by simp)
  have h : b = true ↔ ∀ x ∈ values q, 0 < x := by
    simpa [values, Vec.deref] using iff
  have len : q.deref.len = q.len := by
    apply UScalar.eq_of_val_eq
    simp [Vec.deref]
  simp only [round_robin.valid, len, lift, bind_ok, ge_iff_le, UScalar.le_equiv, widen,
    bne_iff_ne, ne_eq, UScalar.eq_equiv, run, Drr.WellFormed, length_eq]
  split
  · rename_i past
    exact ⟨false, rfl, ⟨by intro impossible; contradiction, fun wf => (Nat.not_lt_of_ge past wf.1).elim⟩⟩
  · rename_i lt
    split
    · rename_i ne
      exact ⟨false, rfl, ⟨by intro impossible; contradiction, fun wf => (ne wf.2.1).elim⟩⟩
    · rename_i eq
      exact ⟨b, rfl, ⟨fun hb => ⟨Nat.lt_of_not_le lt, of_not_not eq, h.mp hb⟩,
        fun wf => h.mpr wf.2.2⟩⟩

theorem guard_pass {q d : Vec U64} {u : U64}
    (wf : Drr.WellFormed (values q) (values d) u.val) :
    round_robin.valid q.deref d.len u = ok true := by
  obtain ⟨b, run, eq⟩ := guard_refines q d u
  rwa [eq.mpr wf] at run

theorem guard_reject {q d : Vec U64} {u : U64}
    (bad : ¬ Drr.WellFormed (values q) (values d) u.val) :
    round_robin.valid q.deref d.len u = ok false := by
  obtain ⟨b, run, eq⟩ := guard_refines q d u
  cases b
  · exact run
  · exact (bad (eq.mp rfl)).elim

end RoundProof
