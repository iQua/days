import Proof.DcqcnHost.Alpha
import Proof.DcqcnHost.Rates

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

theorem config_bounds {c : DcqcnControllerConfig} (h : validConfig (cfg c) = true) :
    c.g_q63.val ≤ alphaOne ∧ 0 < c.alpha_interval_ns.val ∧
    0 < c.decrease_interval_ns.val ∧ 0 < c.increase_interval_ns.val ∧
    c.fast_recovery_steps.val < 2 ^ 32 - 1 := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [cfg] at h
  grind only

private def inc (s : DcqcnController) : U64 :=
  if s.increase_armed then s.next_increase_ns else core.num.U64.MAX

private def dec (s : DcqcnController) : U64 :=
  if s.decrease_pending then s.next_decrease_ns else core.num.U64.MAX

private theorem inc_val (s : DcqcnController) : (inc s).val = increaseDue (state s) := by
  unfold state
  simp only [inc, increaseDue, apply_ite UScalar.val, max_val]

private theorem dec_val (s : DcqcnController) : (dec s).val = decreaseDue (state s) := by
  unfold state
  simp only [dec, decreaseDue, apply_ite UScalar.val, max_val]

/-- The pre-check in Scalar computes exactly the reference's next rate instant. -/
theorem due_ns_refines (s : DcqcnController) :
    ∃ t, s.due_ns = ok t ∧ t.val = min (increaseDue (state s)) (decreaseDue (state s)) := by
  refine ⟨if inc s < dec s then inc s else dec s, ?_, ?_⟩
  · simp only [DcqcnController.due_ns, inc, dec, ← apply_ite ok, bind_ok]
    split <;> rfl
  · simp only [apply_ite UScalar.val, UScalar.lt_equiv, inc_val, dec_val]
    split <;> omega

/-- Aeneas flattens `&mut self` into the fields of the returned tuple. -/
private def pack (s : DcqcnController) (a : DcqcnAdvance) :=
  (s.config, s.alpha_q63, s.current_rate_bps, s.target_rate_bps, s.next_alpha_ns,
   s.next_decrease_ns, s.next_increase_ns, s.stage, s.armed, s.alpha_pending,
   s.decrease_pending, s.increase_armed, a)

/-- Factor the two copies of the body in the generated unfolding equation.
    Recursive calls still target the generated partial fixpoint. -/
private theorem loop_step (s : DcqcnController) (b : U64) (a : DcqcnAdvance) :
    s.materialize_loop b a =
    (if b.val ≤ min (increaseDue (state s)) (decreaseDue (state s)) then ok (pack s a)
    else if increaseDue (state s) ≤ decreaseDue (state s) then do
      let t ← s.increase_fire (inc s)
      let i ← a.increase_fires + 1#u64
      t.materialize_loop b { a with increase_fires := i }
    else do
      let (n, t) ← s.alpha_through (dec s)
      let j ← a.alpha_ticks + n
      let r ← t.decrease_check (dec s)
      let k ← a.decrease_cuts + 1#u64
      r.materialize_loop b { a with alpha_ticks := j, decrease_cuts := k }) := by
  rw [DcqcnController.materialize_loop.eq_1, ← inc_val, ← dec_val]
  cases hi : s.increase_armed <;>
    simp only [hi, Bool.false_eq_true, ite_false, ite_true, inc, dec, ← apply_ite ok, lift,
      bind_ok, ge_iff_le, UScalar.le_equiv, core.cmp.impls.OrdU64.min_val, pack]

/-- A tie allows an increase at the instant of the pending cut. Consequently
    increases can already be one ahead of that instant, never two. The cut
    resets the increase timer strictly beyond it. -/
private structure Budget (s : State) (a : Counts) : Prop where
  alpha : s.alphaQ63 ≤ alphaOne
  ticks : a.alphaTicks ≤ s.nextAlphaNs
  inc : a.increaseFires ≤ increaseDue s
  tie : a.increaseFires ≤ decreaseDue s + 1
  cuts : s.decreasePending → a.decreaseCuts = 0

private def rank (b : Nat) (s : State) : Nat :=
  (if s.decreasePending then b + 1 else 0) + (b - increaseDue s)

private theorem increase_progress {s : State} {a : Counts} {b : Nat} {c : Config}
    (h : Budget s a) (hi : 0 < c.increaseIntervalNs)
    (hb : b ≤ maxU64) (hfire : increaseDue s < b) (hle : increaseDue s ≤ decreaseDue s) :
    let r := increaseFire c s (increaseDue s)
    Budget r { a with increaseFires := a.increaseFires + 1 } ∧ rank b r < rank b s := by
  have harm : s.increaseArmed = true := by
    unfold increaseDue at hfire
    split at hfire <;> first | assumption | omega
  have hnext : increaseDue s < increaseDue (increaseFire c s (increaseDue s)) := by
    simp only [increaseDue, increaseFire, harm, ite_true, later] at hfire ⊢
    omega
  have hcount := h.inc
  exact ⟨⟨h.alpha, h.ticks, Nat.succ_le_of_lt (hcount.trans_lt hnext),
    Nat.succ_le_succ (hcount.trans hle), h.cuts⟩,
    Nat.add_lt_add_left (by omega) _⟩

private theorem decrease_progress {s t : State} {a : Counts} {b n : Nat} {c : Config}
    (h : Budget s a) (hi : 0 < c.increaseIntervalNs) (hb : b ≤ maxU64)
    (hfire : decreaseDue s < b) (ha : t.alphaQ63 ≤ alphaOne)
    (ht : s.nextAlphaNs + n ≤ t.nextAlphaNs) :
    let r := decreaseCheck c t (decreaseDue s)
    Budget r { a with alphaTicks := a.alphaTicks + n, decreaseCuts := a.decreaseCuts + 1 } ∧
      rank b r < rank b s := by
  have hp : s.decreasePending = true := by
    unfold decreaseDue at hfire
    split at hfire <;> first | assumption | omega
  have hnext : decreaseDue s < increaseDue (decreaseCheck c t (decreaseDue s)) := by
    simp only [decreaseCheck, increaseDue, ite_true, later]
    omega
  refine ⟨⟨ha, (Nat.add_le_add_right h.ticks n).trans ht, h.tie.trans hnext,
    ?_, by simp [decreaseCheck]⟩, ?_⟩
  · change a.increaseFires ≤ maxU64 + 1
    exact h.tie.trans (Nat.succ_le_succ (hfire.le.trans hb))
  · simp only [rank, hp, decreaseCheck, Bool.false_eq_true, ite_true, ite_false]
    omega

theorem add64 {x y : U64} (h : x.val + y.val ≤ maxU64) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  success (U64.add_spec (by rw [U64.max_eq]; exact h))

/-- The proof runs in lockstep with the reference recursion. A decrease can
    occur once, and on an increase the next increase instant strictly grows.
    The rank itself is unbounded Nat arithmetic, not a Rust fuel parameter. -/
private theorem loop_refines (s : DcqcnController) (a : DcqcnAdvance) (b : U64)
    (hv : validConfig (cfg s.config) = true) (h : Budget (state s) (counts a)) :
    ∃ t z, s.materialize_loop b a = ok (pack t z) ∧ t.config = s.config ∧
      (state t, counts z) = materialize (cfg s.config) (state s) b.val (counts a) ∧
      Budget (state t) (counts z) ∧ b.val ≤ min (increaseDue (state t)) (decreaseDue (state t)) := by
  obtain ⟨hg, ha, _, hi, hf⟩ := config_bounds hv
  have hb := u64_le b
  rw [loop_step, materialize.eq_1]
  by_cases hstop : b.val ≤ min (increaseDue (state s)) (decreaseDue (state s))
  · rw [ite_eq_left hstop, dite_eq_left (Or.inl hstop)]
    exact ⟨s, a, rfl, rfl, rfl, h, hstop⟩
  have hgo : ¬ (b.val ≤ min (increaseDue (state s)) (decreaseDue (state s)) ∨
      maxU64 ≤ min (increaseDue (state s)) (decreaseDue (state s)) ∨
      (cfg s.config).increaseIntervalNs = 0) := by
    have : 0 < (cfg s.config).increaseIntervalNs := hi
    omega
  rw [ite_eq_right hstop, dite_eq_right hgo]
  by_cases hinc : increaseDue (state s) ≤ decreaseDue (state s)
  · rw [ite_eq_left hinc, dite_eq_left hinc]
    have hfire : increaseDue (state s) < b.val := by omega
    obtain ⟨r, hr, hc, hs⟩ := increase_fire_refines s (inc s) hf
    rw [inc_val] at hs
    have hcount : a.increase_fires.val < maxU64 := h.inc.trans_lt (hfire.trans_le hb)
    obtain ⟨i, hsum, hval⟩ := add64 (x := a.increase_fires) (y := 1#u64) hcount
    let a' := { a with increase_fires := i }
    have he : counts a' = { counts a with increaseFires := (counts a).increaseFires + 1 } := by
      simp only [a', counts, hval]; rfl
    have ⟨hinv, hrank⟩ := increase_progress (c := cfg s.config) h hi hb hfire hinc
    rw [← hs, ← he] at hinv
    obtain ⟨t, z, hloop, hcfg, href, hrest⟩ := loop_refines r a' b (hc ▸ hv) hinv
    refine ⟨t, z, ?_, hcfg.trans hc, ?_, hrest⟩
    · simp only [hr, bind_ok, hsum]; exact hloop
    · rw [href, hc, hs, he]
  · rw [ite_eq_right hinc, dite_eq_right hinc]
    have hfire : decreaseDue (state s) < b.val := by omega
    have htime : (dec s).val < maxU64 := by rw [dec_val]; omega
    obtain ⟨n, p, hp, hpc, hps, hpa, hpt⟩ :=
      alpha_through_refines s (dec s) htime ha hg h.alpha
    rw [dec_val] at hps
    obtain ⟨j, hj, hjv⟩ := add64 (x := a.alpha_ticks) (y := n)
      ((Nat.add_le_add_right h.ticks n.val).trans (hpt.trans (u64_le _)))
    obtain ⟨r, hr, hc, hs⟩ := decrease_check_refines p (dec s) hpa
    rw [dec_val, hpc] at hs
    have hpending : (state s).decreasePending = true := by
      unfold decreaseDue at hfire
      split at hfire <;> first | assumption | omega
    obtain ⟨k, hk, hkv⟩ := add64 (x := a.decrease_cuts) (y := 1#u64) (by
      have hz : a.decrease_cuts.val = 0 := h.cuts hpending
      rw [hz]; decide)
    let a' := { a with alpha_ticks := j, decrease_cuts := k }
    have he : counts a' = { counts a with
        alphaTicks := (counts a).alphaTicks + n.val
        decreaseCuts := (counts a).decreaseCuts + 1 } := by
      simp only [a', counts, hjv, hkv]; rfl
    have ⟨hinv, hrank⟩ := decrease_progress (t := state p) (c := cfg s.config)
      (n := n.val) h hi hb hfire hpa hpt
    rw [← hs, ← he] at hinv
    have hrc := hc.trans hpc
    obtain ⟨t, z, hloop, hcfg, href, hrest⟩ := loop_refines r a' b (hrc ▸ hv) hinv
    refine ⟨t, z, ?_, hcfg.trans hrc, ?_, hrest⟩
    · simp [hp, hj, hr, hk]
      exact hloop
    · rw [href, hrc, hs, he, ← hps]
termination_by rank b.val (state s)
decreasing_by
  · rw [hs, inc_val]; exact hrank
  · rw [hs, hpc, dec_val]; exact hrank

def zeroAdvance : DcqcnAdvance := ⟨0#u64, 0#u64, 0#u64⟩

theorem default_eq : DcqcnAdvance.Insts.CoreDefaultDefault.default = ok zeroAdvance := rfl

/-- The caller can still apply all pending alpha ticks after the rate loop.
    The next-alpha bound ensures that adding these ticks to the returned
    diagnostic count will not overflow. -/
theorem materialize_spec (s : DcqcnController) (b : U64)
    (hv : validConfig (cfg s.config) = true) (ha : s.alpha_q63.val ≤ alphaOne) :
    ∃ a t, s.materialize b = ok (a, t) ∧ t.config = s.config ∧
      (state t, counts a) = materialize (cfg s.config) (state s) b.val ∧
      t.alpha_q63.val ≤ alphaOne ∧ a.alpha_ticks.val ≤ t.next_alpha_ns.val ∧
      b.val ≤ min (increaseDue (state t)) (decreaseDue (state t)) := by
  have hinit : Budget (state s) (counts zeroAdvance) :=
    ⟨ha, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ => rfl⟩
  obtain ⟨t, a, hloop, hc, he, h, hstop⟩ := loop_refines s zeroAdvance b hv hinit
  refine ⟨a, t, ?_, hc, he, h.alpha, h.ticks, hstop⟩
  simp [DcqcnController.materialize, default_eq, hloop, pack]

theorem materialize_refines (s : DcqcnController) (b : U64)
    (hv : validConfig (cfg s.config) = true) (ha : s.alpha_q63.val ≤ alphaOne) :
    Refines s (s.materialize b) (materialize (cfg s.config) (state s) b.val) := by
  obtain ⟨a, t, hr, hc, he, hα, _⟩ := materialize_spec s b hv ha
  exact ⟨a, t, hr, hc, hα, he⟩

/-- Scalar can skip the call for an unfrozen controller at or before its
    next rate instant, even if alpha ticks are due. -/
theorem skip_materialize (s : DcqcnController) (b : U64) :
    ∃ d, s.due_ns = ok d ∧ (b ≤ d → s.materialize b = ok (zeroAdvance, s)) := by
  obtain ⟨d, hd, he⟩ := due_ns_refines s
  refine ⟨d, hd, fun h => ?_⟩
  have hstop := ((UScalar.le_equiv b d).mp h).trans he.le
  simp [DcqcnController.materialize, default_eq, loop_step s, hstop, pack]

end DcqcnHostProof
