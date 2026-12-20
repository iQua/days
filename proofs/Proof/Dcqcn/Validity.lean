import Proof.Dcqcn.AlphaMath

/-! Validity of the controller state is preserved, ported from the protocol campaign
(`proof/protocols` at `97493f6f`, `spike/protocols/Proof/DcqcnHost/Validity.lean`). -/

namespace DcqcnProof

open LeanGuard.Days.Dcqcn

/-- The constructor establishes the full replay invariant. -/
theorem pristine_valid {c : Config} (hc : validConfig c = true) :
    validState c (pristine c) = true := by
  simp [validConfig] at hc
  unfold pristine
  simp [validState]
  unfold rateFloor
  exact ⟨by omega, rfl⟩

private theorem increase_valid {c : Config} {s : State} (b : Nat)
    (hs : validState c s = true) (h : s.armed = true) :
    validState c (increaseFire c s b) = true := by
  -- Both rates stay above the even floor, even though the two halves
  -- are individually truncated.
  simp [validState, increaseFire, h, later] at hs ⊢
  unfold rateFloor at hs ⊢
  (repeat' split) <;> omega

private theorem decrease_valid {c : Config} {s : State} (b : Nat)
    (hc : validConfig c = true) (hs : validState c s = true) (h : s.armed = true) :
    validState c (decreaseCheck c s b) = true := by
  have cut : s.currentRateBps * (2 ^ 64 - s.alphaQ63) / 2 ^ 64 ≤ s.currentRateBps := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2 ^ 64)]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  simp [validConfig] at hc
  simp [validState, decreaseCheck, h, later] at hs ⊢
  unfold rateFloor at hs ⊢
  simp only [Nat.reducePow] at cut
  split <;> omega

private theorem alpha_valid {c : Config} {s : State} (b : Nat)
    (hc : validConfig c = true) (hs : validState c s = true) (h : s.armed = true) :
    validState c (alphaThrough c s b).1 = true ∧ (alphaThrough c s b).1.armed = true := by
  have hg : c.gQ63 ≤ alphaOne := by simp [validConfig] at hc; omega
  have ha : s.alphaQ63 ≤ alphaOne := by simp [validState] at hs; omega
  unfold alphaThrough
  split
  · exact ⟨hs, h⟩
  · refine ⟨?_, h⟩
    have bound (n : Nat) := decay_le c n _ hg (alpha_step_le c s.alphaQ63 s.alphaPending hg ha)
    simp [validState, h, bound] at hs ⊢
    omega

theorem materialize_valid {c : Config} {s : State} (b : Nat) (a : Counts)
    (hc : validConfig c = true) (hs : validState c s = true) :
    validState c (materialize c s b a).1 = true ∧ (materialize c s b a).1.armed = s.armed := by
  have active (s : State) (hv : validState c s = true)
      (h : ¬ (b ≤ min (increaseDue s) (decreaseDue s) ∨
        maxU64 ≤ min (increaseDue s) (decreaseDue s) ∨ c.increaseIntervalNs = 0)) :
      s.armed = true := by
    simp only [validState, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
    exact hv.2.resolve_right (fun e => h (Or.inr (Or.inl
      (by simp [e, increaseDue, decreaseDue, pristine]))))
  fun_induction materialize with
  | case1 => exact ⟨hs, rfl⟩
  | case2 s a hstop _ ih =>
    exact ih (increase_valid _ hs (active s hs hstop))
  | case3 s a hstop _ ticked ih =>
    have h := active s hs hstop
    have ⟨hα, harm⟩ := alpha_valid (decreaseDue s) hc hs h
    obtain ⟨hv, he⟩ := ih (decrease_valid _ hc hα harm)
    exact ⟨hv, he.trans (harm.trans h.symm)⟩

/-- Each reference successor passes the same image-state checks. This is
    separate from the word-level result, whose only state premise is alpha. -/
theorem successors_valid {c : Config} {s : State} (b : Nat)
    (hc : validConfig c = true) (hs : validState c s = true) :
    validState c (materialize c s b).1 = true ∧
    validState c (onFeedback c s b).1 = true ∧ validState c (settle c s b).1 = true := by
  have ⟨hm, hma⟩ := materialize_valid b {} hc hs
  refine ⟨hm, ?_⟩
  by_cases h : s.armed = true
  case neg =>
    have hn := Bool.eq_false_iff.mpr h
    simp [onFeedback, settle, hn, hs]
    simp [validState, hn] at hs ⊢
    unfold later
    omega
  have harm := hma.trans h
  have hlast :
      let m := (materialize c s b).1
      let t := (if b = 0 then (m, 0) else alphaThrough c m (b - 1)).1
      validState c t = true ∧ t.armed = true := by
    dsimp only
    split
    · exact ⟨hm, harm⟩
    · exact alpha_valid _ hc hm harm
  simp only [onFeedback, settle, h, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize materialize c s b = pair at hlast ⊢
  obtain ⟨m, a⟩ := pair
  dsimp only at hlast ⊢
  generalize (if b = 0 then (m, 0) else alphaThrough c m (b - 1)) = ticked at hlast ⊢
  obtain ⟨t, n⟩ := ticked
  obtain ⟨ht, ha⟩ := hlast
  change t.armed = true at ha
  change validState c t = true at ht
  simp [validState, ha] at ht
  cases t.decreasePending <;> simp [validState, ha] <;>
    simp only [firstDecreaseAtOrAfter] <;> split <;> omega

end DcqcnProof
