import Proof.Dcqcn.Transitions
import Proof.Dcqcn.Validity

/-! A tick that freezes the controller first advances it to the tick's bound, then settles it at
the same bound. Together they are `settle` from the controller before the tick, and the
diagnostic counts add up in `u64`. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime.dcqcn LeanGuard.Days.Dcqcn

theorem materialize_skip (c : Config) (s : State) (b : Nat) (a : Counts)
    (h : b ≤ min (increaseDue s) (decreaseDue s)) : materialize c s b a = (s, a) := by
  rw [materialize]; simp [h]

/-- At most the bound, `materialize` leaves no rate instant before the bound. -/
theorem materialize_stop (c : Config) (s : State) (b : Nat) (a : Counts)
    (hc : 0 < c.increaseIntervalNs) (hb : b ≤ maxU64) :
    b ≤ min (increaseDue (materialize c s b a).1) (decreaseDue (materialize c s b a).1) := by
  fun_induction materialize with
  | case1 s a hstop => simp only; omega
  | case2 s a _ _ ih => exact ih
  | case3 s a _ _ _ ih => exact ih

/-- The freeze of the controller before a tick is the tick's advance followed by a freeze at
the same bound, with the counts added. -/
theorem settle_split (c : Config) (s : State) (b : Nat) (hc : validConfig c = true)
    (hs : validState c s = true) (hb : b ≤ maxU64) :
    settle c s b = ((settle c (materialize c s b).1 b).1,
      (materialize c s b).2.add (settle c (materialize c s b).1 b).2) := by
  have hi : 0 < c.increaseIntervalNs := by
    simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at hc; omega
  have ⟨_, harm⟩ := materialize_valid b {} hc hs
  have hstop := materialize_stop c s b {} hi hb
  by_cases h : s.armed = true
  case neg =>
    have hf : s.armed = false := Bool.eq_false_iff.mpr h
    have hp : s = pristine c := by
      simp only [validState, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hf,
        Bool.false_eq_true, false_or] at hs
      exact hs.2
    have hm : materialize c s b = (s, {}) := by
      apply materialize_skip
      rw [hp]; simp [increaseDue, decreaseDue, pristine, maxU64] at hb ⊢; omega
    simp [settle, hf, hm, Counts.add]
  have hmarm : (materialize c s b).1.armed = true := harm.trans h
  have hm2 : materialize c (materialize c s b).1 b = ((materialize c s b).1, {}) :=
    materialize_skip _ _ _ _ hstop
  conv_lhs => unfold settle
  conv_rhs => unfold settle
  simp only [h, hmarm, Bool.not_true, Bool.false_eq_true, ite_false, hm2]
  generalize materialize c s b = m
  obtain ⟨m, k⟩ := m
  dsimp only
  generalize (if b = 0 then (m, 0) else alphaThrough c m (b - 1)) = t
  obtain ⟨t, n⟩ := t
  simp [Counts.add]

end DcqcnProof
