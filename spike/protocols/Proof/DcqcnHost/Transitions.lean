import Proof.DcqcnHost.Grid
import Proof.DcqcnHost.Materialize

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

/-- The identical fragment of both generated entry points following the
    rate loop. Its equality to each occurrence is checked definitionally. -/
private def tickBefore (s : DcqcnController) (a : DcqcnAdvance) (b : U64) :
    Result (DcqcnController × DcqcnAdvance) :=
  match U64.checked_sub b 1#u64 with
  | none => ok (s, a)
  | some last => do
    let (n, t) ← s.alpha_through last
    let i ← a.alpha_ticks + n
    ok (t, { a with alpha_ticks := i })

private theorem tick_before_refines (s : DcqcnController) (a : DcqcnAdvance) (b : U64)
    (hv : validConfig (cfg s.config) = true) (ha : s.alpha_q63.val ≤ alphaOne)
    (hcount : a.alpha_ticks.val ≤ s.next_alpha_ns.val) :
    ∃ t z n, tickBefore s a b = ok (t, z) ∧ t.config = s.config ∧
      (state t, n) = (if b.val = 0 then (state s, 0)
        else alphaThrough (cfg s.config) (state s) (b.val - 1)) ∧
      counts z = { counts a with alphaTicks := (counts a).alphaTicks + n } ∧
      t.alpha_q63.val ≤ alphaOne := by
  by_cases hz : b.val = 0
  · have hb : b = 0#u64 := UScalar.eq_imp _ _ hz
    rw [ite_eq_left hz, hb]
    exact ⟨s, a, 0, rfl, rfl, rfl, rfl, ha⟩
  rw [ite_eq_right hz]
  obtain ⟨hg, hi, _⟩ := config_bounds hv
  obtain ⟨last, he, hl, _⟩ := success (U64.sub_spec (x := b) (y := 1#u64)
    (by change 1 ≤ b.val; omega))
  change last.val = b.val - 1 at hl
  have hlast : last.val < maxU64 := by have := u64_le b; omega
  obtain ⟨n, t, ht, hc, hs, hα, hnext⟩ := alpha_through_refines s last hlast hi hg ha
  obtain ⟨i, hadd, hval⟩ := add64 (x := a.alpha_ticks) (y := n)
    ((Nat.add_le_add_right hcount n.val).trans (hnext.trans (u64_le _)))
  refine ⟨t, { a with alpha_ticks := i }, n.val, ?_, hc, hl ▸ hs, ?_, hα⟩
  · have hcsub : U64.checked_sub b 1#u64 = some last := by
      rw [U64.checked_sub, core.num.checked_sub_UScalar, he]
      rfl
    simp [tickBefore, hcsub, ht, hadd]
  · simp only [counts, hval]

theorem on_feedback_refines (s : DcqcnController) (b : U64)
    (hv : validConfig (cfg s.config) = true) (ha : s.alpha_q63.val ≤ alphaOne) :
    Refines s (s.on_feedback b) (onFeedback (cfg s.config) (state s) b.val) := by
  unfold Refines DcqcnController.on_feedback onFeedback
  by_cases h : s.armed = true
  case neg =>
    have h' : (state s).armed = false := Bool.eq_false_iff.mpr h
    simp only [h, h', Bool.not_false, ite_true, alpha_one_eq, lift, bind_ok, default_eq]
    refine ⟨_, _, rfl, rfl, Nat.le_refl _, ?_⟩
    simp only [state, cfg, sat_val]; rfl
  have h' : (state s).armed = true := h
  simp only [h, h', Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
  obtain ⟨a, m, hm, hc, he, hα, ht, _⟩ := materialize_spec s b hv ha
  obtain ⟨t, z, n, hz, htc, hs, hvz, htα⟩ := tick_before_refines m a b (hc ▸ hv) hα ht
  rw [hc] at hs
  simp [hm, lift, ← he, ← hs]
  change ∃ a' : DcqcnAdvance, ∃ r : DcqcnController,
    Aeneas.Std.bind (tickBefore m a b) _ = ok (a', r) ∧ _
  rw [hz, bind_ok]
  have hcfg := htc.trans hc
  by_cases hd : t.decrease_pending = true
  · have hd' : (state t).decreasePending = true := hd
    rw [ite_eq_left hd']
    refine ⟨z, { t with alpha_pending := true }, ?_, hcfg, htα, rfl, hvz⟩
    simp [hd]
  have hd' : (state t).decreasePending ≠ true := hd
  have hi := (config_bounds hv).2.2.1
  let p := { t with alpha_pending := true, decrease_pending := true }
  have hpc : p.config = s.config := hcfg
  obtain ⟨d, hgrid, hdv⟩ := first_decrease_refines p b (hpc ▸ hi)
  rw [hpc] at hdv
  rw [ite_eq_right hd']
  refine ⟨z, { p with next_decrease_ns := d }, ?_, hcfg, htα, ?_, hvz⟩
  · simp +zetaDelta [hd, hgrid]
  · simp only [state, hdv]; rfl

theorem settle_refines (s : DcqcnController) (b : U64)
    (hv : validConfig (cfg s.config) = true) (ha : s.alpha_q63.val ≤ alphaOne) :
    Refines s (s.settle b) (settle (cfg s.config) (state s) b.val) := by
  unfold Refines DcqcnController.settle settle
  by_cases h : s.armed = true
  case neg =>
    have h' : (state s).armed = false := Bool.eq_false_iff.mpr h
    simp only [h, h', Bool.not_false, ite_true, default_eq, bind_ok]
    exact ⟨zeroAdvance, s, rfl, rfl, ha, rfl⟩
  have h' : (state s).armed = true := h
  simp only [h, h', Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
  obtain ⟨a, m, hm, hc, he, hα, ht, _⟩ := materialize_spec s b hv ha
  obtain ⟨t, z, n, hz, htc, hs, hvz, htα⟩ := tick_before_refines m a b (hc ▸ hv) hα ht
  rw [hc] at hs
  simp [hm, lift, ← he, ← hs]
  change ∃ a' : DcqcnAdvance, ∃ r : DcqcnController,
    Aeneas.Std.bind (tickBefore m a b) _ = ok (a', r) ∧ _
  rw [hz, bind_ok]
  have hcfg := htc.trans hc
  have hi := (config_bounds hv).2.2.1
  obtain ⟨d, hgrid, hdv⟩ := first_decrease_refines t b (hcfg ▸ hi)
  rw [hcfg] at hdv
  refine ⟨z, { t with next_decrease_ns := d }, ?_, hcfg, htα, ?_, hvz⟩
  · simp [hgrid]
  · simp only [state, hdv]

end DcqcnHostProof
