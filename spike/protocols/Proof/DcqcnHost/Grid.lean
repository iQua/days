import Proof.DcqcnHost.Words

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

/-- Advance the grid using ceiling division. The quotient is bounded by the
    elapsed time, so the widened product plus the anchor fits even at MAX. -/
theorem first_decrease_refines (s : DcqcnController) (t : U64)
    (hi : 0 < s.config.decrease_interval_ns.val) :
    ∃ d, s.first_decrease_at_or_after t = ok d ∧
      d.val = firstDecreaseAtOrAfter (cfg s.config) (state s) t.val := by
  unfold cfg state firstDecreaseAtOrAfter DcqcnController.first_decrease_at_or_after
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  simp only [ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv, max_val]
  by_cases h : t.val ≤ s.next_decrease_ns.val
  · exact ⟨_, by rw [ite_eq_left h], by rw [ite_eq_left (Or.inl h)]⟩
  have hmax : s.next_decrease_ns.val ≠ maxU64 := by have := u64_le t; omega
  rw [ite_eq_right h, ite_eq_right hmax, ite_eq_right (not_or.mpr ⟨h, hmax⟩)]
  let widen := core.convert.num.FromU128U64.from
  have widen_val (x : U64) : (widen x).val = x.val :=
    core.convert.num.FromU128U64.from_val_eq x
  let i := widen s.config.decrease_interval_ns
  have hi' : 0 < i.val := by rw [show i.val = _ from widen_val _]; exact hi
  obtain ⟨delta, hsub, hdelta, _⟩ := success (U64.sub_spec (x := t)
    (y := s.next_decrease_ns) (by omega))
  obtain ⟨q, hdiv, hq⟩ := success (core.num.U128.div_ceil.spec (widen delta) i hi'.ne')
  have hqmax : q.val ≤ maxU64 := by
    rw [hq, widen_val, ceilDiv_le_iff_le_mul hi']
    exact (u64_le delta).trans (Nat.le_mul_of_pos_left _ hi')
  have hbound := wide_bound hqmax (show i.val ≤ maxU64 by
    rw [show i.val = _ from widen_val _]; exact u64_le _) (u64_le s.next_decrease_ns)
  obtain ⟨prod, hmul, hprod⟩ := success (U128.mul_spec (x := q) (y := i) (by omega))
  obtain ⟨sum, hadd, hsum⟩ := success (U128.add_spec (x := widen s.next_decrease_ns)
    (y := prod) (by rw [widen_val, hprod, Nat.add_comm]; exact hbound))
  obtain ⟨r, hconv, hsat⟩ := try_from_saturates sum
  refine ⟨core.result.Result.unwrap_or r core.num.U64.MAX, ?_, ?_⟩
  · simp +zetaDelta only [lift, bind_ok, hsub, hdiv, hmul, hadd, hconv]
  · rw [hsat, hsum, hprod, hq, Nat.ceilDiv_eq_add_pred_div, widen_val, widen_val, hdelta]
    simp only [i, widen_val]

end DcqcnHostProof
