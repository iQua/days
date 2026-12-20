import Proof.Dcqcn.Freeze

/-! The controller side of a DCQCN pacing tick at the Rust level: the advance through
`scalar::dcqcn_materialize` and the freeze through `settle` at the same bound, with the counts
added in `u64`. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.dcqcn LeanGuard.Days.Dcqcn

theorem counts_zero : counts zeroAdvance = {} := rfl

/-- The tick's advance: the controller and counts of `materialize` at the bound, whether or not
an instant was due, with room to add the freeze's alpha ticks. -/
theorem advance_spec (c : DcqcnController) (b : U64)
    (hv : validConfig (cfg c.config) = true) (ha : c.alpha_q63.val ≤ alphaOne) :
    ∃ o c1 a1, scalar.dcqcn_materialize c false b = ok (o, c1) ∧
      (o = none ∧ a1 = zeroAdvance ∨ o = some (c, a1)) ∧
      c1.config = c.config ∧ (state c1, counts a1) = materialize (cfg c.config) (state c) b.val ∧
      c1.alpha_q63.val ≤ alphaOne ∧ a1.alpha_ticks.val ≤ c1.next_alpha_ns.val ∧
      b.val ≤ min (increaseDue (state c1)) (decreaseDue (state c1)) := by
  obtain ⟨d, hd, dv⟩ := due_ns_refines c
  by_cases hb : b.val ≤ min (increaseDue (state c)) (decreaseDue (state c))
  · refine ⟨none, c, zeroAdvance, ?_, Or.inl ⟨rfl, rfl⟩, rfl, ?_, ha, Nat.zero_le _, hb⟩
    · simp only [scalar.dcqcn_materialize, Bool.false_eq_true, ite_false, hd, bind_ok, ge_iff_le,
        UScalar.le_equiv, dv, hb, ite_true]
    · rw [counts_zero, materialize_skip _ _ _ _ hb]
  · obtain ⟨a, t, hm, hc, he, hα, ht, hstop⟩ := materialize_spec c b hv ha
    refine ⟨some (c, a), t, a, ?_, Or.inr rfl, hc, he, hα, ht, hstop⟩
    simp only [scalar.dcqcn_materialize, Bool.false_eq_true, ite_false, hd, bind_ok, ge_iff_le,
      UScalar.le_equiv, dv, hb, ite_false, hm]
    rfl

/-- The freeze after the advance: `settle` at the same bound from the advanced controller, whose
counts, added to the advance's, fit in `u64`. -/
theorem freeze_spec (c1 : DcqcnController) (a1 : DcqcnAdvance) (b : U64)
    (hv : validConfig (cfg c1.config) = true) (ha : c1.alpha_q63.val ≤ alphaOne)
    (hcount : a1.alpha_ticks.val ≤ c1.next_alpha_ns.val)
    (hstop : b.val ≤ min (increaseDue (state c1)) (decreaseDue (state c1))) :
    ∃ a2 c2, c1.settle b = ok (a2, c2) ∧ c2.config = c1.config ∧
      (state c2, counts a2) = settle (cfg c1.config) (state c1) b.val ∧
      c2.alpha_q63.val ≤ alphaOne ∧
      a1.alpha_ticks.val + a2.alpha_ticks.val ≤ U64.max ∧ a2.increase_fires.val = 0 ∧
      a2.decrease_cuts.val = 0 := by
  obtain ⟨a2, c2, hs, hc, hα, he⟩ := settle_refines c1 b hv ha
  refine ⟨a2, c2, hs, hc, he, hα, ?_⟩
  have hi : 0 < (cfg c1.config).alphaIntervalNs := (config_bounds hv).2.1
  have hb := u64_le b
  have hk : counts a2 = (settle (cfg c1.config) (state c1) b.val).2 := by rw [← he]
  have hn64 : c1.next_alpha_ns.val ≤ U64.max := by have := U64.le_max c1.next_alpha_ns; rw [U64.max_eq]; exact this
  have hsk := materialize_skip (cfg c1.config) (state c1) b.val {} hstop
  cases harm : c1.armed
  · have h' : (state c1).armed = false := harm
    simp only [settle, h', Bool.not_false, ite_true] at hk
    have h1 := congrArg Counts.alphaTicks hk
    have h2 := congrArg Counts.increaseFires hk
    have h3 := congrArg Counts.decreaseCuts hk
    simp only [counts] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    rw [h1]; exact hcount.trans hn64
  · have h' : (state c1).armed = true := harm
    simp only [settle, h', Bool.not_true, Bool.false_eq_true, ite_false, hsk] at hk
    have h1 := congrArg Counts.alphaTicks hk
    have h2 := congrArg Counts.increaseFires hk
    have h3 := congrArg Counts.decreaseCuts hk
    simp only [counts] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    rw [h1]
    have hn := u64_le c1.next_alpha_ns
    split
    · simp only [Nat.add_zero]; exact hcount.trans hn64
    · rename_i hb0
      unfold alphaThrough
      split
      · simp only [Nat.add_zero, zero_add]; exact hcount.trans hn64
      · rename_i hlate
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hlate
        change (state c1).nextAlphaNs ≤ b.val - 1 ∧ ¬ (state c1).nextAlphaNs = maxU64 at hlate
        have hq := Nat.div_le_self (b.val - 1 - (state c1).nextAlphaNs) (cfg c1.config).alphaIntervalNs
        change c1.next_alpha_ns.val ≤ b.val - 1 ∧ _ at hlate
        simp only [state] at hq ⊢
        rw [U64.max_eq]
        simp only [maxU64] at hb
        have : (b.val - 1 - c1.next_alpha_ns.val) / (cfg c1.config).alphaIntervalNs + 1 ≤
            b.val - c1.next_alpha_ns.val := by omega
        omega

end DcqcnProof
