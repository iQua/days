import Proof.Dcqcn.TimerSpec
import Proof.Dcqcn.Freeze

/-! The specification that applies the timers late (`LeanGuard.Days.Dcqcn`) gives the states of the
machine whose three timers fire one by one (`DcqcnTimers`), and so does the shipped controller. -/

namespace DcqcnProof

open LeanGuard.Days.Dcqcn DcqcnTimers

private theorem positive {c : Config} (hc : validConfig c = true) :
    0 < c.alphaIntervalNs ∧ 0 < c.decreaseIntervalNs ∧ 0 < c.increaseIntervalNs := by
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at hc; omega

/-! ## `materialize` one instant at a time -/

private theorem mat_counts (c : Config) (s : State) (b : Nat) (k k' : Counts) :
    (materialize c s b k).1 = (materialize c s b k').1 := by
  fun_induction materialize c s b k generalizing k' with
  | case1 s k h => conv_rhs => rw [materialize, dite_eq_left h]
  | case2 s k h h' ih =>
    conv_rhs => rw [materialize, dite_eq_right h, dite_eq_left h']
    exact ih _
  | case3 s k h h' t ih =>
    conv_rhs => rw [materialize, dite_eq_right h, dite_eq_right h']
    exact ih _

private abbrev mat (c : Config) (b : Nat) (s : State) : State := (materialize c s b).1

private theorem mat_stop {c : Config} {b : Nat} {s : State}
    (h : b ≤ min (increaseDue s) (decreaseDue s)) : mat c b s = s := by
  rw [mat, materialize_skip c s b {} h]

private theorem mat_inc {c : Config} {b : Nat} {s : State} (hi : 0 < c.increaseIntervalNs)
    (hb : b ≤ maxU64) (h : increaseDue s < b) (h' : increaseDue s ≤ decreaseDue s) :
    mat c b s = mat c b (increaseFire c s (increaseDue s)) := by
  rw [mat, materialize, dite_eq_right (by omega), dite_eq_left h']; exact mat_counts ..

private theorem mat_cut {c : Config} {b : Nat} {s : State} (hi : 0 < c.increaseIntervalNs)
    (hb : b ≤ maxU64) (h : decreaseDue s < b) (h' : decreaseDue s < increaseDue s) :
    mat c b s = mat c b (decreaseCheck c (alphaThrough c s (decreaseDue s)).1 (decreaseDue s)) := by
  rw [mat, materialize, dite_eq_right (by omega), dite_eq_right (by omega)]; exact mat_counts ..

/-- Induction over the instants that `materialize` applies before `b`. -/
private theorem mat_ind {c : Config} {b : Nat} (hi : 0 < c.increaseIntervalNs) (hb : b ≤ maxU64)
    {motive : State → Prop}
    (stop : ∀ s, b ≤ min (increaseDue s) (decreaseDue s) → motive s)
    (inc : ∀ s, increaseDue s < b → increaseDue s ≤ decreaseDue s →
      motive (increaseFire c s (increaseDue s)) → motive s)
    (cut : ∀ s, decreaseDue s < b → decreaseDue s < increaseDue s →
      motive (decreaseCheck c (alphaThrough c s (decreaseDue s)).1 (decreaseDue s)) → motive s)
    (s : State) : motive s := by
  refine materialize.induct c b (fun s _ => motive s) (fun s _ h => stop s (by omega))
    (fun s _ h h' ih => inc s (by omega) h' ih) (fun s _ h h' ih => cut s (by omega) (by omega) ih)
    s {}

/-- Item 3: `materialize` to one bound and then to a later one is `materialize` to the later one,
with the same counts. -/
theorem materialize_twice (c : Config) (s : State) (b b' : Nat) (k : Counts) (h : b ≤ b') :
    materialize c (materialize c s b k).1 b' (materialize c s b k).2 = materialize c s b' k := by
  fun_induction materialize c s b k with
  | case1 => rfl
  | case2 s k hgo h' ih =>
    rw [ih]; conv_rhs => rw [materialize, dite_eq_right (by omega), dite_eq_left h']
  | case3 s k hgo h' t ih =>
    rw [ih]; conv_rhs => rw [materialize, dite_eq_right (by omega), dite_eq_right h']

/-! ## The alpha ticks and the decrease grid, one firing at a time -/

private theorem decay_zero (c : Config) (n : Nat) : decay c n 0 = 0 := by cases n <;> simp [decay]

private theorem alpha_none {c : Config} {s : State} {t : Nat}
    (h : t < s.nextAlphaNs ∨ s.nextAlphaNs = maxU64) : alphaThrough c s t = (s, 0) := by
  unfold alphaThrough; rw [ite_eq_left (by simpa using h)]

private theorem alpha_tick {c : Config} {s : State} {t : Nat} (hi : 0 < c.alphaIntervalNs)
    (h : s.nextAlphaNs ≤ t) (ht : t < maxU64) :
    (alphaThrough c (fire c s .alpha) t).1 = (alphaThrough c s t).1 := by
  have hs : ¬ (decide (t < s.nextAlphaNs) || decide (s.nextAlphaNs = maxU64)) = true := by
    simp; omega
  by_cases h' : t < s.nextAlphaNs + c.alphaIntervalNs
  · rw [alpha_none (by simp only [fire, later]; omega)]
    have hq : (t - s.nextAlphaNs) / c.alphaIntervalNs = 0 := Nat.div_eq_of_lt (by omega)
    simp only [alphaThrough, ite_eq_right hs, hq, fire, later, decay, Nat.zero_add, Nat.one_mul,
      Nat.sub_self]
  · have hn : later s.nextAlphaNs c.alphaIntervalNs = s.nextAlphaNs + c.alphaIntervalNs := by
      simp only [later]; omega
    have hq : (t - s.nextAlphaNs) / c.alphaIntervalNs =
        (t - (s.nextAlphaNs + c.alphaIntervalNs)) / c.alphaIntervalNs + 1 := by
      rw [← Nat.add_div_right _ hi]; congr 1; omega
    have hf : ¬ (decide (t < s.nextAlphaNs + c.alphaIntervalNs) ||
        decide (s.nextAlphaNs + c.alphaIntervalNs = maxU64)) = true := by simp; omega
    simp only [alphaThrough, ite_eq_right hs, fire, hn, ite_eq_right hf, hq, Nat.add_sub_cancel]
    generalize (t - (s.nextAlphaNs + c.alphaIntervalNs)) / c.alphaIntervalNs = q
    congr 1
    · generalize alphaStep c s.alphaQ63 s.alphaPending = a
      by_cases ha : a = 0
      · simp [ha, decay_zero, alphaStep]
      · conv_rhs => rw [decay, ite_eq_right ha]
    · congr 1; ring

private theorem grid_tick {c : Config} {s : State} {t : Nat} (hi : 0 < c.decreaseIntervalNs)
    (h : s.nextDecreaseNs < t) (ht : t ≤ maxU64) :
    firstDecreaseAtOrAfter c { s with nextDecreaseNs := later s.nextDecreaseNs c.decreaseIntervalNs } t =
      firstDecreaseAtOrAfter c s t := by
  have hs : ¬ (decide (t ≤ s.nextDecreaseNs) || decide (s.nextDecreaseNs = maxU64)) = true := by
    simp; omega
  simp only [firstDecreaseAtOrAfter, ite_eq_right hs]
  by_cases h' : t ≤ s.nextDecreaseNs + c.decreaseIntervalNs
  · have hq : (t - s.nextDecreaseNs + c.decreaseIntervalNs - 1) / c.decreaseIntervalNs = 1 := by
      rw [Nat.div_eq_iff hi]; omega
    rw [ite_eq_left (by simp [later]; omega), hq, later, Nat.one_mul]
  · have hn : later s.nextDecreaseNs c.decreaseIntervalNs =
        s.nextDecreaseNs + c.decreaseIntervalNs := by simp only [later]; omega
    have hq : (t - s.nextDecreaseNs + c.decreaseIntervalNs - 1) / c.decreaseIntervalNs =
        (t - (s.nextDecreaseNs + c.decreaseIntervalNs) + c.decreaseIntervalNs - 1) /
          c.decreaseIntervalNs + 1 := by
      rw [← Nat.add_div_right _ hi]; congr 1; omega
    rw [hn, ite_eq_right (by simp; omega), hq]
    congr 1; ring

/-! ## `settle` does not change when one timer fires -/

/-- What `settle` does after `materialize`: the alpha ticks and the decrease grid. -/
private def catchUp (c : Config) (b : Nat) (s : State) : State :=
  { (if b = 0 then (s, 0) else alphaThrough c s (b - 1)).1 with
    nextDecreaseNs := firstDecreaseAtOrAfter c s b }

private theorem alpha_grid (c : Config) (s : State) (t : Nat) :
    (alphaThrough c s t).1.nextDecreaseNs = s.nextDecreaseNs := by
  unfold alphaThrough; split <;> rfl

private theorem catchUp_eq (c : Config) (b : Nat) (s : State) :
    { (if b = 0 then (s, 0) else alphaThrough c s (b - 1)).1 with
      nextDecreaseNs := firstDecreaseAtOrAfter c
        (if b = 0 then (s, 0) else alphaThrough c s (b - 1)).1 b } = catchUp c b s := by
  unfold catchUp firstDecreaseAtOrAfter
  split <;> simp only [alpha_grid]

private theorem settle_eq {c : Config} {s : State} (b : Nat) (h : s.armed = true) :
    (settle c s b).1 = catchUp c b (mat c b s) := by
  rw [← catchUp_eq]
  simp only [settle, h, Bool.not_true, Bool.false_eq_true, ite_false]

private theorem settle_alpha {c : Config} {b : Nat} (ha : 0 < c.alphaIntervalNs)
    (hi : 0 < c.increaseIntervalNs) (hb : b ≤ maxU64) (s : State) :
    s.nextAlphaNs < b → s.nextAlphaNs ≤ decreaseDue s →
      catchUp c b (mat c b (fire c s .alpha)) = catchUp c b (mat c b s) := by
  induction s using mat_ind (c := c) hi hb with
  | stop s h =>
    intro hn _
    rw [mat_stop h, mat_stop (s := fire c s .alpha) h]
    have ht := alpha_tick (c := c) (s := s) (t := b - 1) ha (by omega) (by omega)
    unfold catchUp
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ht]
    rfl
  | inc s h h' ih =>
    intro hn hd
    rw [mat_inc hi hb h h', mat_inc (s := fire c s .alpha) hi hb h h']
    exact ih hn hd
  | cut s h h' ih =>
    intro hn hd
    rw [mat_cut hi hb h h', mat_cut (s := fire c s .alpha) hi hb h h']
    have ht := alpha_tick (c := c) (s := s) (t := decreaseDue s) ha hd (by omega)
    change catchUp c b (mat c b (decreaseCheck c
      (alphaThrough c (fire c s .alpha) (decreaseDue s)).1 (decreaseDue s))) = _
    rw [ht]

private theorem mat_idle {c : Config} {b : Nat} (hi : 0 < c.increaseIntervalNs) (hb : b ≤ maxU64)
    (x : Nat) (s : State) : s.decreasePending = false →
      mat c b { s with nextDecreaseNs := x } = { mat c b s with nextDecreaseNs := x } := by
  induction s using mat_ind (c := c) hi hb with
  | stop s h =>
    intro hp
    have hd (y : Nat) : decreaseDue { s with nextDecreaseNs := y } = maxU64 := by
      simp [decreaseDue, hp]
    rw [mat_stop h, mat_stop]
    rw [hd]; change b ≤ min (increaseDue s) maxU64; omega
  | inc s h h' ih =>
    intro hp
    rw [mat_inc hi hb h h', mat_inc (s := { s with nextDecreaseNs := x }) hi hb h
      (by simp only [decreaseDue, hp, Bool.false_eq_true, ite_false]
          change increaseDue s ≤ maxU64; omega)]
    exact ih hp
  | cut s h h' ih =>
    intro hp
    simp [decreaseDue, hp] at h; omega

private theorem catchUp_idle {c : Config} {b : Nat} {s : State} (hg : 0 < c.decreaseIntervalNs)
    (h : s.nextDecreaseNs < b) (hb : b ≤ maxU64) :
    catchUp c b { s with nextDecreaseNs := later s.nextDecreaseNs c.decreaseIntervalNs } =
      catchUp c b s := by
  unfold catchUp
  rw [grid_tick hg h hb]
  split
  · rfl
  · unfold alphaThrough; dsimp only; split <;> rfl

private theorem settle_fire {c : Config} {s : State} {b : Nat} (hc : validConfig c = true)
    (h : s.armed = true) (hb : b ≤ maxU64) (hd : dueAt s (first s) < b) :
    (fire c s (first s)).armed = true ∧
      (settle c (fire c s (first s)) b).1 = (settle c s b).1 := by
  obtain ⟨ha, hg, hi⟩ := positive hc
  revert hd
  unfold first
  split
  next h₁ =>
    intro hd
    simp only [dueAt, h, ite_true] at h₁ hd
    refine ⟨h, ?_⟩
    rw [settle_eq b h, settle_eq b (show (fire c s .alpha).armed = true from h)]
    refine settle_alpha ha hi hb s hd ?_
    unfold decreaseDue; split <;> omega
  next h₁ =>
  split
  next h₂ =>
    intro hd
    have harm : s.increaseArmed = true := by
      cases hx : s.increaseArmed
      · simp [dueAt, hx] at hd; omega
      · rfl
    have hinc : s.nextIncreaseNs = increaseDue s := by simp [increaseDue, harm]
    simp only [dueAt, h, harm, ite_true] at h₁ h₂ hd
    refine ⟨h, ?_⟩
    rw [settle_eq b h, settle_eq b (show (fire c s .increase).armed = true from h),
      mat_inc hi hb (s := s) (by omega) (by unfold decreaseDue; split <;> omega), ← hinc]
    rfl
  next h₂ =>
    intro hd
    simp only [dueAt, h, ite_true] at h₁ h₂ hd
    change ¬ increaseDue s ≤ _ at h₂
    change ¬ _ ≤ min (increaseDue s) _ at h₁
    cases hp : s.decreasePending
    · have hf : fire c s .decrease =
          { s with nextDecreaseNs := later s.nextDecreaseNs c.decreaseIntervalNs } := by
        simp only [fire, hp, Bool.false_eq_true, ite_false]
      have hn : (mat c b s).nextDecreaseNs = s.nextDecreaseNs := by
        have := congrArg State.nextDecreaseNs (mat_idle (c := c) hi hb s.nextDecreaseNs s hp)
        exact this
      rw [hf]
      refine ⟨h, ?_⟩
      rw [settle_eq b h, settle_eq (s := { s with nextDecreaseNs := later s.nextDecreaseNs c.decreaseIntervalNs }) b h,
        mat_idle hi hb _ s hp, ← hn]
      exact catchUp_idle hg (by omega) hb
    · have hdec : decreaseDue s = s.nextDecreaseNs := by simp [decreaseDue, hp]
      simp only [fire, hp, ite_true]
      refine ⟨h, ?_⟩
      rw [settle_eq b h, settle_eq b (by exact h), mat_cut hi hb (s := s) (by omega) (by omega),
        hdec, alpha_none (by omega)]

private theorem settle_stop {c : Config} {s : State} {b : Nat} (h : s.armed = true)
    (hb : b ≤ maxU64) (hd : b ≤ dueAt s (first s)) : (settle c s b).1 = s := by
  have hall : b ≤ s.nextAlphaNs ∧ b ≤ increaseDue s ∧ b ≤ s.nextDecreaseNs := by
    have h₁ : dueAt s .alpha = s.nextAlphaNs := by simp [dueAt, h]
    have h₂ : dueAt s .increase = increaseDue s := rfl
    have h₃ : dueAt s .decrease = s.nextDecreaseNs := by simp [dueAt, h]
    unfold first at hd
    split at hd
    · omega
    split at hd <;> omega
  rw [settle_eq b h, mat_stop (by unfold decreaseDue; split <;> omega)]
  have hg : firstDecreaseAtOrAfter c s b = s.nextDecreaseNs := by
    unfold firstDecreaseAtOrAfter; rw [ite_eq_left (by simp [hall])]
  unfold catchUp
  rw [hg]
  split
  · rfl
  · rw [alpha_none (by omega)]

/-! ## The machine -/

private theorem unarmed {c : Config} {s : State} (hs : validState c s = true)
    (h : ¬ s.armed = true) : s = pristine c := by
  simp only [validState, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  exact hs.2.resolve_left h

/-- From every valid state and at every bound, the machine whose timers fire one by one has
exactly the state that `settle` gives: rates, alpha, stage, flags and the times of the timers. -/
theorem run_eq_settle {c : Config} {s : State} {b : Nat} (hc : validConfig c = true)
    (hs : validState c s = true) (hb : b ≤ maxU64) : run c s b = (settle c s b).1 := by
  by_cases h : s.armed = true
  · clear hs
    fun_induction run c s b with
    | case1 s hgo ih =>
      obtain ⟨h', he⟩ := settle_fire hc h hb (by omega)
      rw [ih h', he]
    | case2 s hstop =>
      have := positive hc
      exact (settle_stop h hb (by omega)).symm
  · have hp := unarmed hs h
    rw [run, dite_eq_right]
    · simp [settle, h]
    · rw [hp]; simp [first, dueAt, pristine]

/-- No timer is left before the bound. -/
theorem run_stop {c : Config} {s : State} {b : Nat} (hc : validConfig c = true)
    (hb : b ≤ maxU64) (t : Timer) : b ≤ dueAt (run c s b) t := by
  fun_induction run c s b with
  | case1 s hgo ih => exact ih
  | case2 s hstop =>
    have := positive hc
    have hd : b ≤ dueAt s (first s) := by omega
    revert hd
    unfold first
    split
    · cases t <;> omega
    split <;> cases t <;> omega

private theorem run_id {c : Config} {s : State} {b : Nat} (h : ∀ t, b ≤ dueAt s t) :
    run c s b = s := by
  rw [run, dite_eq_right]; have := h (first s); omega

/-- The machine may pause at any earlier bound. -/
theorem run_twice (c : Config) (s : State) (b b' : Nat) (h : b ≤ b') :
    run c (run c s b) b' = run c s b' := by
  fun_induction run c s b with
  | case1 s hgo ih =>
    rw [ih]; conv_rhs => rw [run, dite_eq_left (by omega)]
  | case2 => rfl

/-! ## Rates, feedback and cuts -/

private theorem settle_rates {c : Config} {s : State} {b : Nat} (hs : validState c s = true)
    (hb : b ≤ maxU64) : rates (settle c s b).1 = rates (materialize c s b).1 := by
  by_cases h : s.armed = true
  · rw [settle_eq b h]
    unfold catchUp
    split
    · rfl
    · unfold alphaThrough; split <;> rfl
  · have hp := unarmed hs h
    rw [materialize_skip c s b {} (by rw [hp]; simpa [increaseDue, decreaseDue, pristine] using hb)]
    simp [settle, h]

/-- The late feedback gives exactly the machine's state after the same feedback. -/
theorem feedback_eq {c : Config} {s : State} {t : Nat} (hc : validConfig c = true)
    (hs : validState c s = true) (ht : t ≤ maxU64) :
    (onFeedback c s t).1 = feedback c (run c s t) t := by
  rw [run_eq_settle hc hs ht]
  by_cases h : s.armed = true
  case neg => simp [onFeedback, settle, feedback, h]
  obtain ⟨-, -, hi⟩ := positive hc
  have hstop := materialize_stop c s t {} hi ht
  have harm : (settle c s t).1.armed = true := by
    rw [settle_eq t h]
    have := (materialize_valid t {} hc hs).2.trans h
    unfold catchUp
    split
    · exact this
    · unfold alphaThrough; split <;> exact this
  rw [feedback, ite_eq_left harm]
  simp only [onFeedback, settle, h, Bool.not_true, Bool.false_eq_true, ite_false]
  generalize hm : materialize c s t = m at hstop ⊢
  have hn : (if t = 0 then (m.1, 0) else alphaThrough c m.1 (t - 1)).1.decreasePending = true →
      t ≤ (if t = 0 then (m.1, 0) else alphaThrough c m.1 (t - 1)).1.nextDecreaseNs := by
    have hd : m.1.decreasePending = true → t ≤ m.1.nextDecreaseNs := by
      intro hp; simp only [decreaseDue, hp, ite_true] at hstop; omega
    unfold alphaThrough
    split <;> [exact hd; (split <;> exact hd)]
  generalize (if t = 0 then (m.1, 0) else alphaThrough c m.1 (t - 1)) = x at hn ⊢
  split
  next hp =>
    have hg : firstDecreaseAtOrAfter c x.1 t = x.1.nextDecreaseNs := by
      unfold firstDecreaseAtOrAfter; rw [ite_eq_left (by simp [hn hp])]
    have hp' : x.1.decreasePending = true := hp
    rw [hg]
    obtain ⟨⟨⟩, n⟩ := x
    simp_all
  next => rfl

/-- After any bound no alpha tick is left at or before it. -/
private theorem alpha_next {c : Config} {s : State} (t : Nat) (hi : 0 < c.alphaIntervalNs) :
    t < (alphaThrough c s t).1.nextAlphaNs ∨ (alphaThrough c s t).1.nextAlphaNs = maxU64 := by
  unfold alphaThrough
  split
  next h => simpa using h
  next h =>
    have := Nat.lt_mul_div_succ (t - s.nextAlphaNs) hi
    rw [Nat.mul_comm] at this
    dsimp only
    omega

/-- Directly after a cut both have the same state in every field. Alpha is not touched by the
cut, so both cuts read the same alpha. -/
theorem cut_eq {c : Config} {s : State} (hc : validConfig c = true)
    (hs : validState c s = true) (hp : s.decreasePending = true) (hd : s.nextDecreaseNs < maxU64) :
    (materialize c s (s.nextDecreaseNs + 1)).1 = run c s (s.nextDecreaseNs + 1) ∧
      (materialize c s (s.nextDecreaseNs + 1)).1.decreasePending = false := by
  obtain ⟨ha, hg, hi⟩ := positive hc
  have h : s.armed = true := by
    by_contra h; rw [unarmed hs h] at hp; cases hp
  rw [run_eq_settle hc hs (by omega), settle_eq _ h]
  generalize hb : s.nextDecreaseNs + 1 = b
  have hb' : b ≤ maxU64 := by omega
  clear hs h hd
  change mat c b s = catchUp c b (mat c b s) ∧ (mat c b s).decreasePending = false
  induction s using mat_ind (c := c) hi hb' with
  | stop s h =>
    simp only [decreaseDue, hp, ite_true] at h; omega
  | inc s h h' ih =>
    rw [mat_inc hi hb' h h']; exact ih hp hb
  | cut s h h' ih =>
    have hd : decreaseDue s = b - 1 := by simp only [decreaseDue, hp, ite_true]; omega
    rw [mat_cut hi hb' h h', hd]
    have hn := alpha_next (c := c) (s := s) (b - 1) ha
    generalize (alphaThrough c s (b - 1)).1 = t at hn ⊢
    rw [mat_stop (by simp [increaseDue, decreaseDue, decreaseCheck, later]; omega)]
    refine ⟨?_, rfl⟩
    have hf : firstDecreaseAtOrAfter c (decreaseCheck c t (b - 1)) b =
        (decreaseCheck c t (b - 1)).nextDecreaseNs := by
      unfold firstDecreaseAtOrAfter
      rw [ite_eq_left (by simp [decreaseCheck, later]; omega)]
    unfold catchUp
    rw [hf, ite_eq_right (by omega), alpha_none (s := decreaseCheck c t (b - 1)) hn]

/-! ## Any sequence of feedbacks and advances -/

/-- The late state `l` is the machine's state `e`, except for what is due before `now`. -/
private structure Follows (c : Config) (l e : State) (now : Nat) : Prop where
  valid : validState c l = true
  run : run c l now = e
  rates : rates l = rates e
  grid : l.decreasePending = true → now ≤ l.nextDecreaseNs

private theorem follows_step {c : Config} {l e : State} {now : Nat} (hc : validConfig c = true)
    (h : Follows c l e now) (x : Call Nat) (hx : now ≤ x.time) (hm : x.time ≤ maxU64) :
    Follows c (lateStep c l x) (step c e x) x.time := by
  obtain ⟨hs, hr, -, -⟩ := h
  have hi := (positive hc).2.2
  cases x with
  | feedback t =>
    change now ≤ t at hx; change t ≤ maxU64 at hm
    have he : step c e (.feedback t) = lateStep c l (.feedback t) := by
      simp only [step, lateStep, feedback_eq hc hs hm, ← hr, run_twice c l now t hx]
    have hd : ∀ k, t ≤ dueAt (lateStep c l (.feedback t)) k := by
      intro k
      have hk := run_stop (c := c) (s := l) hc hm k
      simp only [lateStep, feedback_eq hc hs hm]
      generalize run c l t = r at hk ⊢
      unfold feedback
      split
      · cases k <;> exact hk
      · cases k
        · simp [dueAt, later]; omega
        · exact hk
        · simp [dueAt, later]; omega
    refine ⟨(successors_valid t hc hs).2.1, by rw [he]; exact run_id hd, by rw [he], fun _ => ?_⟩
    have harm : (lateStep c l (.feedback t)).armed = true := by
      simp only [lateStep, feedback_eq hc hs hm]; unfold feedback; split <;> [assumption; rfl]
    have := hd .decrease
    rwa [dueAt, ite_eq_left harm] at this
  | advance b =>
    change now ≤ b at hx; change b ≤ maxU64 at hm
    have hv := (successors_valid b hc hs).1
    have he : step c e (.advance b) = run c l b := by
      simp only [step, ← hr, run_twice c l now b hx]
    rw [he]
    refine ⟨hv, ?_, ?_, fun hp => ?_⟩
    · change run c (materialize c l b).1 b = _
      rw [run_eq_settle hc hv hm, run_eq_settle hc hs hm, settle_split c l b hc hs hm]
    · rw [run_eq_settle hc hs hm, settle_rates hs hm]; rfl
    · have := materialize_stop c l b {} hi hm
      change (materialize c l b).1.decreasePending = true at hp
      simp only [decreaseDue, hp, ite_true] at this
      change b ≤ (materialize c l b).1.nextDecreaseNs
      omega

private theorem follows_agree {c : Config} {l e : State} {now b : Nat} (hc : validConfig c = true)
    (h : Follows c l e now) (hx : now ≤ b) (hb : b ≤ maxU64) : Agree c l e b := by
  obtain ⟨hs, hr, hn, hg⟩ := h
  have he : ∀ b', now ≤ b' → run c e b' = run c l b' := fun b' h' => by
    rw [← hr, run_twice c l now b' h']
  refine ⟨hn, ?_, ?_, fun hp hd => ?_⟩
  · rw [he b hx, run_eq_settle hc hs hb, settle_rates hs hb]
  · rw [he b hx, run_eq_settle hc hs hb]
  · rw [he _ ((hg hp).trans (Nat.le_succ _))]
    exact cut_eq hc hs hp hd

/-- From every valid state, after every sequence of feedbacks and advances with times that do not
decrease, the specification that applies the timers late agrees with the machine whose three
timers fire one by one, at every later bound. -/
theorem late_timers {c : Config} {s : State} (hc : validConfig c = true)
    (hs : validState c s = true) (calls : List (Call Nat))
    (sorted : (calls.map Call.time).Pairwise (· ≤ ·)) {bound : Nat} (hb : bound ≤ maxU64)
    (before : ∀ x ∈ calls, x.time ≤ bound) :
    Agree c (calls.foldl (lateStep c) s) (calls.foldl (step c) s) bound := by
  have all : ∀ (calls : List (Call Nat)) (l e : State) (now : Nat), Follows c l e now →
      now ≤ bound → (calls.map Call.time).Pairwise (· ≤ ·) → (∀ x ∈ calls, now ≤ x.time) →
      (∀ x ∈ calls, x.time ≤ bound) →
      Agree c (calls.foldl (lateStep c) l) (calls.foldl (step c) e) bound := by
    intro calls
    induction calls with
    | nil => intro l e now h hn _ _ _; exact follows_agree hc h hn hb
    | cons x xs ih =>
      intro l e now h _ hp hl hu
      simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hp
      have hx := hu x List.mem_cons_self
      exact ih _ _ _ (follows_step hc h x (hl x List.mem_cons_self) (hx.trans hb)) hx hp.2 hp.1
        (fun y hy => hu y (List.mem_cons_of_mem _ hy))
  exact all calls s s 0 ⟨hs, run_id fun _ => Nat.zero_le _, rfl, fun _ => Nat.zero_le _⟩
    (Nat.zero_le _) sorted (fun _ _ => Nat.zero_le _) before

/-! ## The shipped controller -/

open Aeneas Aeneas.Std Result RustTime.dcqcn

/-- The shipped controller at one call: `on_feedback` or `materialize`. -/
def shippedStep (s : DcqcnController) : Call U64 → Result DcqcnController
  | .feedback t => do let (_, r) ← s.on_feedback t; ok r
  | .advance b => do let (_, r) ← s.materialize b; ok r

private theorem alpha_bound {c : DcqcnController}
    (hs : validState (cfg c.config) (state c) = true) : c.alpha_q63.val ≤ alphaOne := by
  have h : (state c).alphaQ63 ≤ alphaOne := by simp [validState] at hs; omega
  exact h

private theorem shipped_late (calls : List (Call U64)) (s : DcqcnController)
    (hc : validConfig (cfg s.config) = true) (hs : validState (cfg s.config) (state s) = true) :
    ∃ l, calls.foldlM shippedStep s = ok l ∧ l.config = s.config ∧
      state l = (calls.map (Call.map (·.val))).foldl (lateStep (cfg s.config)) (state s) ∧
      validState (cfg s.config) (state l) = true := by
  induction calls generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl, hs⟩
  | cons x xs ih =>
    have ha : s.alpha_q63.val ≤ alphaOne := alpha_bound hs
    have one : ∃ r, shippedStep s x = ok r ∧ r.config = s.config ∧
        state r = lateStep (cfg s.config) (state s) (x.map (·.val)) ∧
        validState (cfg s.config) (state r) = true := by
      cases x with
      | feedback t =>
        obtain ⟨a, r, hr, hcfg, -, he⟩ := on_feedback_refines s t hc ha
        have he' : state r = (onFeedback (cfg s.config) (state s) t.val).1 := by rw [← he]
        exact ⟨r, by simp [shippedStep, hr], hcfg, he', he' ▸ (successors_valid _ hc hs).2.1⟩
      | advance b =>
        obtain ⟨a, r, hr, hcfg, -, he⟩ := materialize_refines s b hc ha
        have he' : state r = (materialize (cfg s.config) (state s) b.val).1 := by rw [← he]
        exact ⟨r, by simp [shippedStep, hr], hcfg, he', he' ▸ (successors_valid _ hc hs).1⟩
    obtain ⟨r, hr, hcfg, he, hv⟩ := one
    obtain ⟨l, hl, hlc, hle, hlv⟩ := ih r (hcfg ▸ hc) (hcfg ▸ hv)
    rw [hcfg] at hlc hle hlv
    refine ⟨l, ?_, hlc, ?_, hlv⟩
    · rw [List.foldlM_cons, hr]; simpa using hl
    · rw [hle, he]; rfl

/-- From the shipped Rust to the machine with three timers. A controller in a valid state (the
validator accepts no other: `controller_state_ok`, `sender_admitted`) receives any sequence of feedbacks
and advances with times that do not decrease. Every call returns, the state is valid again, and it
agrees with the machine at every later bound; `settle` returns the machine's state in every field. -/
theorem shipped_timers (s : DcqcnController) (calls : List (Call U64)) (bound : U64)
    (hc : validConfig (cfg s.config) = true) (hs : validState (cfg s.config) (state s) = true)
    (sorted : (calls.map (·.time.val)).Pairwise (· ≤ ·))
    (before : ∀ x ∈ calls, x.time.val ≤ bound.val) :
    let c := cfg s.config
    let e := (calls.map (Call.map (·.val))).foldl (step c) (state s)
    ∃ l, calls.foldlM shippedStep s = ok l ∧ l.config = s.config ∧
      validState c (state l) = true ∧ Agree c (state l) e bound.val ∧
      ∃ a t, l.settle bound = ok (a, t) ∧ state t = run c e bound.val := by
  intro c e
  obtain ⟨l, hl, hcfg, he, hv⟩ := shipped_late calls s hc hs
  have htime (x : Call U64) : (x.map (·.val)).time = x.time.val := by cases x <;> rfl
  have hagree : Agree c (state l) e bound.val := by
    rw [he]
    refine late_timers hc hs _ ?_ (u64_le bound) ?_
    · have hm : calls.map (Call.time ∘ Call.map (·.val)) = calls.map (·.time.val) :=
        List.map_congr_left fun x _ => htime x
      rw [List.map_map, hm]; exact sorted
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [htime]; exact before y hy
  refine ⟨l, hl, hcfg, hv, hagree, ?_⟩
  have ha : l.alpha_q63.val ≤ alphaOne := alpha_bound (hcfg ▸ hv)
  obtain ⟨a, t, ht, -, -, hst⟩ := settle_refines l bound (hcfg ▸ hc) ha
  refine ⟨a, t, ht, ?_⟩
  rw [hcfg] at hst
  rw [← hagree.settled, ← hst]

end DcqcnProof
