import Proof.Dcqcn.Materialize

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.dcqcn LeanGuard.Days.Dcqcn

theorem applied_rate_change_refines (a : DcqcnAdvance) :
    a.applied_rate_change = ok (decide (0 < (counts a).increaseFires + (counts a).decreaseCuts)) := by
  simp only [show 0 < (counts a).increaseFires + (counts a).decreaseCuts ↔
    (counts a).increaseFires ≠ 0 ∨ (counts a).decreaseCuts ≠ 0 by omega]
  simp [DcqcnAdvance.applied_rate_change, counts, UScalar.eq_equiv]
  split <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

def due (s : DcqcnController) : Nat :=
  min (increaseDue (state s)) (decreaseDue (state s))

/-- No invariant or bound on alpha is required to skip a controller. -/
theorem skipped_iff (s : DcqcnController) (frozen : Bool) (b : U64) :
    scalar.dcqcn_materialize s frozen b = ok (none, s) ↔ frozen ∨ b.val ≤ due s := by
  obtain ⟨d, hd, dv⟩ := due_ns_refines s
  change d.val = due s at dv
  cases frozen with
  | true => simp [scalar.dcqcn_materialize]
  | false =>
    simp only [scalar.dcqcn_materialize, Bool.false_eq_true, ite_false, hd, bind_ok, ge_iff_le,
      UScalar.le_equiv, dv, false_or]
    split
    · rename_i h
      exact iff_of_true rfl h
    · rename_i h
      refine iff_of_false ?_ h
      cases s.materialize b <;> simp
      rename_i pair
      cases pair
      simp

/-- A nonempty interval of pending rate instants cannot return a change
    record with zero fires and zero cuts. -/
private theorem progress (c : Config) (s : State) (b : Nat) (a : Counts)
    (limit : b ≤ maxU64) (inc : 0 < c.increaseIntervalNs) :
    let z := (materialize c s b a).2
    a.increaseFires + a.decreaseCuts ≤ z.increaseFires + z.decreaseCuts ∧
    (min (increaseDue s) (decreaseDue s) < b → 0 < z.increaseFires + z.decreaseCuts) := by
  fun_induction materialize with
  | case1 => simp only; omega
  | case2 s a _ _ ih => simp only at ih ⊢; omega
  | case3 s a _ _ ticked ih => simp only at ih ⊢; omega

theorem materialize_host (s : DcqcnController) (frozen : Bool) (b : U64)
    (valid : frozen = false → due s < b.val →
      validConfig (cfg s.config) = true ∧ s.alpha_q63.val ≤ alphaOne) :
    if frozen ∨ b.val ≤ due s then scalar.dcqcn_materialize s frozen b = ok (none, s)
    else ∃ a t, scalar.dcqcn_materialize s frozen b = ok (some (s, a), t) ∧
      t.config = s.config ∧ (state t, counts a) = materialize (cfg s.config) (state s) b.val ∧
      a.applied_rate_change = ok true ∧ t.alpha_q63.val ≤ alphaOne ∧ b.val ≤ due t := by
  split
  · exact (skipped_iff s frozen b).mpr (by assumption)
  · rename_i active
    have h := not_or.mp active
    have unfrozen := Bool.eq_false_iff.mpr h.1
    obtain ⟨hv, ha⟩ := valid unfrozen (Nat.lt_of_not_ge h.2)
    obtain ⟨a, t, run, fixed, eq, alpha, _, stop⟩ := materialize_spec s b hv ha
    refine ⟨a, t, ?_, fixed, eq, ?_, alpha, stop⟩
    · obtain ⟨d, hd, dv⟩ := due_ns_refines s
      change d.val = due s at dv
      simp only [scalar.dcqcn_materialize, unfrozen, Bool.false_eq_true, ite_false, hd,
        bind_ok, ge_iff_le, UScalar.le_equiv, dv, h.2, run]
      rfl
    · rw [applied_rate_change_refines, ok.injEq, decide_eq_true_eq]
      have positive := (progress (cfg s.config) (state s) b.val {} (u64_le b)
        (config_bounds hv).2.2.2.1).2 (Nat.lt_of_not_ge h.2)
      rw [← eq] at positive
      exact positive

end DcqcnProof
