import Proof.Spray.Spec

/-!
# Independent specification laws for `SpraySpec` (R26, UE 1.0.2 §§3.5.12.2, 3.5.12.7, 3.6.16.1–4)

Establishes the core mathematical laws directly on the independently committed
specification `SpraySpec`:
1. Seeded affine permutation bijectivity and per-epoch uniqueness (`permute_epoch_nodup`).
2. Feedback-aware selection laws: penalized EVs are skipped while unsaturated,
   saturation bypasses penalties and advances cursor by 1, and unsaturated selection
   terminates in at most `E` probes (`selectFeedback_skips_penalized`,
   `selectFeedback_saturated_fallback`, `findEligibleAux_terminates`).
3. Time-ordered FIFO equivalence to the abstract `blockedUntil` map and `blockedCount`.
4. Path legality (`ecmpRank_lt_candidateCount`, `choiceToRank_lt_candidateCount`) and
   channel coverage for both the data and its reply.
-/

namespace SprayProof

open SpraySpec

/-! ## 1. Seeded affine permutation bijectivity & epoch uniqueness -/

theorem permuteInEpoch_lt {d b i : Nat} {desc : Bool} (hd : 1 ≤ d) :
    permuteInEpoch d b desc i < d := by
  unfold permuteInEpoch
  split
  · omega
  · exact Nat.mod_lt _ (by omega)

theorem permute_lt {seed key d j : Nat} (hd : 1 ≤ d) :
    permute seed key d j < d := by
  unfold permute
  split
  · omega
  · exact permuteInEpoch_lt hd

/-- Equivalent modular arithmetic form used by the Rust bounded branchless implementation. -/
theorem permuteInEpoch_branch_eq {d b i : Nat} {desc : Bool}
    (hd : 1 ≤ d) (hb : b < d) (hi : i < d) :
    permuteInEpoch d b desc i =
      if d ≤ 1 then 0
      else if !desc then
        if b < d - i then b + i else b - (d - i)
      else
        if i ≤ b then b - i else d - (i - b) := by
  unfold permuteInEpoch epochStride
  by_cases hd1 : d ≤ 1
  · simp [hd1]
  · simp only [hd1, ↓reduceIte, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hb]
    cases desc
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.one_mul]
      by_cases hlt : b < d - i
      · simp only [hlt, ↓reduceIte]
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      · simp only [hlt, ↓reduceIte]
        have hsum : i + b = d + (b - (d - i)) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      by_cases hle : i ≤ b
      · simp only [hle, ↓reduceIte]
        have hmul : (d - 1) * i + b = i * d + (b - i) := by
          have : (d - 1) * i + i = d * i := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_comm i d]
          omega
        rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hle, ↓reduceIte]
        have hmul : (d - 1) * i + b = (i - 1) * d + (d - (i - b)) := by
          have h1 : (d - 1) * i + i = d * i := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          have h2 : (i - 1) * d + d = d * i := by
            rw [Nat.mul_comm (i - 1) d, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem permuteInEpoch_inj {d b i₁ i₂ : Nat} {desc : Bool}
    (hd : 1 ≤ d) (hi₁ : i₁ < d) (hi₂ : i₂ < d)
    (heq : permuteInEpoch d b desc i₁ = permuteInEpoch d b desc i₂) :
    i₁ = i₂ := by
  have hb : b % d < d := Nat.mod_lt b (by omega)
  have h1 : permuteInEpoch d b desc i₁ = permuteInEpoch d (b % d) desc i₁ := by
    unfold permuteInEpoch; simp
  have h2 : permuteInEpoch d b desc i₂ = permuteInEpoch d (b % d) desc i₂ := by
    unfold permuteInEpoch; simp
  rw [h1, h2, permuteInEpoch_branch_eq hd hb hi₁, permuteInEpoch_branch_eq hd hb hi₂] at heq
  by_cases hd1 : d ≤ 1
  · omega
  · simp only [hd1, ↓reduceIte] at heq
    cases desc
    · simp only [Bool.not_false, ↓reduceIte] at heq
      split at heq <;> split at heq <;> omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      split at heq <;> split at heq <;> omega

theorem permuteInEpoch_surj {d b y : Nat} {desc : Bool}
    (hd : 1 ≤ d) (hy : y < d) :
    ∃ i, i < d ∧ permuteInEpoch d b desc i = y := by
  have hb : b % d < d := Nat.mod_lt b (by omega)
  by_cases hd1 : d ≤ 1
  · exact ⟨0, by omega, by unfold permuteInEpoch; simp [hd1]; omega⟩
  · cases desc
    · let i := if b % d ≤ y then y - b % d else d + y - b % d
      refine ⟨i, by dsimp [i]; split <;> omega, ?_⟩
      have hi : i < d := by dsimp [i]; split <;> omega
      have hmod : permuteInEpoch d b false i = permuteInEpoch d (b % d) false i := by
        unfold permuteInEpoch; simp
      rw [hmod, permuteInEpoch_branch_eq hd hb hi]
      simp only [hd1, ↓reduceIte, Bool.not_false]
      dsimp [i]
      split <;> split <;> omega
    · let i := if y ≤ b % d then b % d - y else d + b % d - y
      refine ⟨i, by dsimp [i]; split <;> omega, ?_⟩
      have hi : i < d := by dsimp [i]; split <;> omega
      have hmod : permuteInEpoch d b true i = permuteInEpoch d (b % d) true i := by
        unfold permuteInEpoch; simp
      rw [hmod, permuteInEpoch_branch_eq hd hb hi]
      simp only [hd1, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      dsimp [i]
      split <;> split <;> omega

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have heq := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (heq ▸ hb)

/-- Every candidate in `0 .. d - 1` appears at most once (and hence exactly once) in every
epoch `[epoch * d, (epoch + 1) * d)` of `permute`. -/
theorem permute_epoch_nodup {seed key d epoch : Nat} (hd : 1 ≤ d) :
    ((List.range d).map (fun i => permute seed key d (epoch * d + i))).Nodup := by
  apply nodup_map_of_inj_on List.nodup_range
  intro i₁ hi₁ i₂ hi₂ heq
  rw [List.mem_range] at hi₁ hi₂
  by_cases hd1 : d ≤ 1
  · omega
  · unfold permute at heq
    simp only [hd1, ↓reduceIte] at heq
    have hdiv1 : (epoch * d + i₁) / d = epoch := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₁, Nat.add_zero]
    have hdiv2 : (epoch * d + i₂) / d = epoch := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi₂, Nat.add_zero]
    have hmod1 : (epoch * d + i₁) % d = i₁ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi₁]
    have hmod2 : (epoch * d + i₂) % d = i₂ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi₂]
    rw [hdiv1, hdiv2, hmod1, hmod2] at heq
    exact permuteInEpoch_inj hd hi₁ hi₂ heq

/-- Every candidate `y < d` is hit during epoch `epoch` of `permute`. -/
theorem permute_epoch_surj {seed key d epoch y : Nat} (hd : 1 ≤ d) (hy : y < d) :
    ∃ i, i < d ∧ permute seed key d (epoch * d + i) = y := by
  by_cases hd1 : d ≤ 1
  · exact ⟨0, by omega, by unfold permute; simp [hd1]; omega⟩
  · let p := epochParams seed key d epoch
    obtain ⟨i, hi, hval⟩ := permuteInEpoch_surj (b := p.1) (desc := p.2) hd hy
    refine ⟨i, hi, ?_⟩
    unfold permute
    simp only [hd1, ↓reduceIte]
    have hdiv : (epoch * d + i) / d = epoch := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
    have hmod : (epoch * d + i) % d = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    rw [hdiv, hmod]
    exact hval

/-! ## 2. Feedback-aware selection laws (UE §3.6.16.4) -/

theorem blockedCount_le (E now : Nat) (f : Nat → Nat) :
    blockedCount E now f ≤ E := by
  unfold blockedCount activePenalized
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem not_saturated_lt {E saturatedPct count : Nat}
    (_hE : 1 ≤ E) (hPct : saturatedPct ≤ 100)
    (hns : isSaturated E saturatedPct count = false) :
    count < E := by
  unfold isSaturated at hns
  simp only [decide_eq_false_iff_not] at hns
  have : E * saturatedPct ≤ E * 100 := Nat.mul_le_mul_left E hPct
  omega

theorem exists_eligible_of_lt_E {E now : Nat} {f : Nat → Nat}
    (hlt : blockedCount E now f < E) :
    ∃ ev, ev < E ∧ f ev ≤ now := by
  unfold blockedCount activePenalized at hlt
  induction E with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.length_append] at hlt
    by_cases hn : f n ≤ now
    · exact ⟨n, Nat.lt_succ_self n, hn⟩
    · have hgt : decide (f n > now) = true := by simp; omega
      simp only [hgt, ↓reduceIte, List.length_cons, List.length_nil] at hlt
      obtain ⟨ev, hev, hfev⟩ := ih (by omega)
      exact ⟨ev, Nat.lt_succ_of_lt hev, hfev⟩

private theorem findEligibleAux_spec {E b : Nat} {desc : Bool} {startI now : Nat}
    {f : Nat → Nat} {fuel step : Nat} {ev s : Nat}
    (hE : 1 ≤ E)
    (hres : findEligibleAux E b desc startI now f fuel step = some (ev, s)) :
    step ≤ s ∧ s < step + fuel ∧
    ev = permuteInEpoch E b desc ((startI + s) % E) ∧
    ev < E ∧ f ev ≤ now ∧
    (∀ k, step ≤ k → k < s → f (permuteInEpoch E b desc ((startI + k) % E)) > now) := by
  induction fuel generalizing step with
  | zero => simp [findEligibleAux] at hres
  | succ n ih =>
    unfold findEligibleAux at hres
    dsimp only at hres
    split at hres
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      refine ⟨Nat.le_refl _, by omega, rfl, permuteInEpoch_lt hE, hle, ?_⟩
      intro k hk1 hk2; omega
    · rename_i hgt
      obtain ⟨hs1, hs2, hev, hlt, hf, hskip⟩ := ih hres
      refine ⟨by omega, by omega, hev, hlt, hf, ?_⟩
      intro k hk1 hk2
      by_cases hk : k = step
      · subst hk; omega
      · exact hskip k (by omega) hk2

private theorem findEligibleAux_some_of_mem {E b : Nat} {desc : Bool} {startI now : Nat}
    {f : Nat → Nat} {fuel step k : Nat}
    (hk1 : step ≤ k) (hk2 : k < step + fuel)
    (hf : f (permuteInEpoch E b desc ((startI + k) % E)) ≤ now) :
    (findEligibleAux E b desc startI now f fuel step).isSome = true := by
  induction fuel generalizing step with
  | zero => omega
  | succ n ih =>
    unfold findEligibleAux
    dsimp only
    split
    · rfl
    · rename_i hgt
      by_cases heq : k = step
      · subst heq; omega
      · exact ih (by omega) (by omega)

/-- When `blockedCount < E`, `findEligibleAux` always terminates within `E` probes with an
eligible (unpenalized) EV, skipping only penalized EVs. -/
theorem findEligibleAux_terminates {E b : Nat} {desc : Bool} {startI now : Nat}
    {f : Nat → Nat} (hE : 1 ≤ E) (hlt : blockedCount E now f < E) :
    ∃ ev step,
      findEligibleAux E b desc startI now f E 0 = some (ev, step) ∧
      step < E ∧ ev < E ∧ f ev ≤ now ∧
      (∀ k, k < step → f (permuteInEpoch E b desc ((startI + k) % E)) > now) := by
  obtain ⟨ev0, hev0, hf0⟩ := exists_eligible_of_lt_E hlt
  obtain ⟨idx, hidx, hperm⟩ := permuteInEpoch_surj (b := b) (desc := desc) hE hev0
  let s0 := startI % E
  have hs0 : s0 < E := Nat.mod_lt startI (by omega)
  let k := if s0 ≤ idx then idx - s0 else E + idx - s0
  have hk : k < E := by dsimp [k]; split <;> omega
  have hmod : (startI + k) % E = idx := by
    have : (startI + k) % E = (s0 + k) % E := by
      simp only [s0, Nat.add_mod, Nat.mod_mod]
    rw [this]
    dsimp [k]
    split
    · rw [Nat.add_sub_of_le (by assumption), Nat.mod_eq_of_lt hidx]
    · have : s0 + (E + idx - s0) = E + idx := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hidx]
  have hfk : f (permuteInEpoch E b desc ((startI + k) % E)) ≤ now := by
    rw [hmod, hperm]; exact hf0
  have hisSome := findEligibleAux_some_of_mem (step := 0) (fuel := E) (Nat.zero_le k) (by omega) hfk
  cases hres : findEligibleAux E b desc startI now f E 0 with
  | none => simp [hres] at hisSome
  | some p =>
    obtain ⟨_, hs2, _, hev_lt, hfev, hskip⟩ := findEligibleAux_spec hE hres
    exact ⟨p.1, p.2, rfl, by omega, hev_lt, hfev, fun j hj => hskip j (Nat.zero_le _) hj⟩

/-- In `feedback` mode, whenever the flow is not saturated, `selectFeedback` never picks an
unexpired penalized EV, skips only penalized EVs, and consumes skipped cursor positions. -/
theorem selectFeedback_skips_penalized {seed key E saturatedPct now : Nat}
    {st st' : FeedbackState} {ev : Nat}
    (hunsat : isSaturated E saturatedPct (blockedCount E now (expirePenalties now st.blockedUntil)) = false)
    (hsel : selectFeedback seed key E saturatedPct now st = some (ev, st')) :
    ev < E ∧ st.blockedUntil ev ≤ now ∧
    st'.sendOrdinal = st.sendOrdinal + 1 ∧
    ∃ step, step < E ∧ st'.cursor = st.cursor + step + 1 := by
  unfold selectFeedback at hsel
  split at hsel
  · simp at hsel
  · rename_i hbad
    have hE : 1 ≤ E := by
      have : E ≠ 0 := by intro h; simp [h] at hbad
      omega
    simp only [hunsat, Bool.false_eq_true, ↓reduceIte] at hsel
    cases hfind : findEligibleAux E (epochParams seed key E (st.cursor / E)).1
        (epochParams seed key E (st.cursor / E)).2 (st.cursor % E) now
        (expirePenalties now st.blockedUntil) E 0 with
    | none => simp [hfind] at hsel
    | some p =>
      simp only [hfind] at hsel
      split at hsel
      · simp at hsel
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, hs2, _, hev_lt, hexp_le, _⟩ := findEligibleAux_spec hE hfind
        have hbl : st.blockedUntil p.1 ≤ now := by
          unfold expirePenalties at hexp_le
          split at hexp_le
          · assumption
          · omega
        exact ⟨hev_lt, hbl, rfl, p.2, by omega, rfl⟩

/-- In `feedback` mode, whenever `isSaturated` holds, `selectFeedback` ignores penalties for
that selection, returns `permute seed key E st.cursor`, and advances `cursor` by 1. -/
theorem selectFeedback_saturated_fallback {seed key E saturatedPct now : Nat}
    {st st' : FeedbackState} {ev : Nat}
    (hsat : isSaturated E saturatedPct (blockedCount E now (expirePenalties now st.blockedUntil)) = true)
    (hsel : selectFeedback seed key E saturatedPct now st = some (ev, st')) :
    ev = permute seed key E st.cursor ∧
    st'.cursor = st.cursor + 1 ∧
    st'.sendOrdinal = st.sendOrdinal + 1 := by
  unfold selectFeedback at hsel
  split at hsel
  · simp at hsel
  · rename_i hbad
    simp only [hsat, ↓reduceIte] at hsel
    split at hsel
    · simp at hsel
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      refine ⟨?_, rfl, rfl⟩
      unfold permute
      by_cases hE1 : E ≤ 1
      · unfold permuteInEpoch; simp [hE1]
      · simp [hE1]

/-! ## 3. Abstract time-ordered FIFO equivalence -/

private theorem mem_of_mem_dropWhile {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.dropWhile p) : x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h

private theorem fifoLookup_cons (e : FifoEntry) (q : List FifoEntry) (ev : Nat) :
    fifoLookup (e :: q) ev = if e.ev = ev then e.untilNs else fifoLookup q ev := by
  unfold fifoLookup
  by_cases h : e.ev = ev
  · simp [h]
  · simp [h]

private theorem fifoLookup_eq_zero_of_not_mem {q : List FifoEntry} {ev : Nat}
    (h : ev ∉ q.map (·.ev)) : fifoLookup q ev = 0 := by
  induction q with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [fifoLookup_cons]
    simp only [Ne.symm h.1, ↓reduceIte]
    exact ih h.2

private theorem fifoLookup_mem {q : List FifoEntry} {e : FifoEntry}
    (hnodup : (q.map (·.ev)).Nodup) (hmem : e ∈ q) :
    fifoLookup q e.ev = e.untilNs := by
  induction q with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [fifoLookup_cons]; simp
    · have hne : a.ev ≠ e.ev := by
        intro heq
        exact hnodup.1 (heq ▸ List.mem_map.mpr ⟨e, hrest, rfl⟩)
      rw [fifoLookup_cons]
      simp only [hne, ↓reduceIte]
      exact ih hnodup.2 hrest

theorem fifoExpire_valid {E now : Nat} {q : List FifoEntry} (hv : fifoValid E q) :
    fifoValid E (fifoExpire now q) := by
  unfold fifoValid fifoExpire at *
  obtain ⟨hb, hnd, hpw⟩ := hv
  induction q with
  | nil => simp
  | cons e rest ih =>
    simp only [List.dropWhile_cons]
    split
    · exact ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (List.nodup_cons.mp hnd).2 (List.pairwise_cons.mp hpw).2
    · exact ⟨hb, hnd, hpw⟩

theorem fifoExpire_gt {E now : Nat} {q : List FifoEntry} (hv : fifoValid E q) :
    ∀ e ∈ fifoExpire now q, e.untilNs > now := by
  have hpw := hv.2.2
  clear hv
  unfold fifoExpire
  induction q with
  | nil => simp
  | cons a rest ih =>
    simp only [List.dropWhile_cons]
    split
    · exact ih (List.pairwise_cons.mp hpw).2
    · rename_i hgt
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · simp at hgt; exact hgt
      · have hle := (List.pairwise_cons.mp hpw).1 e.untilNs (List.mem_map.mpr ⟨e, hrest, rfl⟩)
        dsimp only at hle
        simp at hgt; omega

theorem fifoExpire_lookup {E now ev : Nat} {q : List FifoEntry} (hv : fifoValid E q) :
    fifoLookup (fifoExpire now q) ev = expirePenalties now (fifoLookup q) ev := by
  obtain ⟨hb, hnd, hpw⟩ := hv
  unfold fifoExpire expirePenalties
  induction q with
  | nil => simp [fifoLookup]
  | cons a rest ih =>
    simp only [List.dropWhile_cons]
    split
    · rename_i hle
      simp only [decide_eq_true_eq] at hle
      rw [fifoLookup_cons]
      by_cases heq : a.ev = ev
      · subst heq
        have hnot : a.ev ∉ rest.map (·.ev) := (List.nodup_cons.mp hnd).1
        have hnot2 : a.ev ∉ (rest.dropWhile (fun e => decide (e.untilNs ≤ now))).map (·.ev) := by
          intro hm
          obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
          exact hnot (List.mem_map.mpr ⟨x, mem_of_mem_dropWhile hx, hxe⟩)
        rw [fifoLookup_eq_zero_of_not_mem hnot2]
        simp [hle]
      · simp only [heq, ↓reduceIte]
        exact ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
          (List.nodup_cons.mp hnd).2 (List.pairwise_cons.mp hpw).2
    · rename_i hgt
      simp only [decide_eq_true_eq, Nat.not_le] at hgt
      by_cases hmem : ∃ e ∈ a :: rest, e.ev = ev
      · obtain ⟨e, he, hxe⟩ := hmem
        subst hxe
        rw [fifoLookup_mem hnd he]
        have hge : e.untilNs > now := by
          rcases List.mem_cons.mp he with rfl | hrest
          · exact hgt
          · have hle := (List.pairwise_cons.mp hpw).1 e.untilNs (List.mem_map.mpr ⟨e, hrest, rfl⟩)
            dsimp only at hle
            omega
        have hnotle : ¬ e.untilNs ≤ now := by omega
        simp [hnotle]
      · have hnot : ev ∉ (a :: rest).map (·.ev) := by
          intro hm
          obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
          exact hmem ⟨e, he, hxe⟩
        rw [fifoLookup_eq_zero_of_not_mem hnot]
        simp

/-- Every entry in an expired valid FIFO corresponds bijectively to `activePenalized`, so
`q.length = blockedCount E now (fifoLookup q)`. -/
theorem fifo_length_eq_blockedCount {E now : Nat} {q : List FifoEntry}
    (hv : fifoValid E q) (hgt : ∀ e ∈ q, e.untilNs > now) :
    q.length = blockedCount E now (fifoLookup q) := by
  unfold blockedCount activePenalized
  have hnd_act : ((List.range E).filter (fun ev => decide (fifoLookup q ev > now))).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  have hnd_q : (q.map (·.ev)).Nodup := hv.2.1
  have hsub1 : ∀ x ∈ q.map (·.ev),
      x ∈ (List.range E).filter (fun ev => decide (fifoLookup q ev > now)) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq, fifoLookup_mem hnd_q he]
    exact ⟨(hv.1 e he).1, hgt e he⟩
  have hsub2 : ∀ x ∈ (List.range E).filter (fun ev => decide (fifoLookup q ev > now)),
      x ∈ q.map (·.ev) := by
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    exact Classical.byContradiction fun hnot => by
      have h0 := fifoLookup_eq_zero_of_not_mem hnot
      omega
  have hlen1 : (q.map (·.ev)).length ≤
      ((List.range E).filter (fun ev => decide (fifoLookup q ev > now))).length :=
    nodup_len_le hnd_q hsub1
  have hlen2 : ((List.range E).filter (fun ev => decide (fifoLookup q ev > now))).length ≤
      (q.map (·.ev)).length :=
    nodup_len_le hnd_act hsub2
  simp only [List.length_map] at hlen1 hlen2
  omega
where
  nodup_len_le {α : Type} [DecidableEq α]
      {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
      l₁.length ≤ l₂.length := by
    induction l₁ generalizing l₂ with
    | nil => simp
    | cons a rest ih =>
      simp only [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
      have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hle := ih hnd.2 hsub'
      have hlen : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]
        have : 0 < l₂.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega

theorem fifoPenalize_valid {E now holdNs ev : Nat} {q : List FifoEntry}
    (hv : fifoValid E q) (hev : ev < E) (hh : 1 ≤ holdNs)
    (hmono : ∀ e ∈ q, e.untilNs ≤ now + holdNs) :
    fifoValid E (fifoPenalize now holdNs ev q) := by
  unfold fifoPenalize
  have hv1 := fifoExpire_valid (now := now) hv
  let q1 := fifoExpire now q
  have hmono1 : ∀ e ∈ q1, e.untilNs ≤ now + holdNs := fun e he =>
    hmono e (mem_of_mem_dropWhile he)
  let old := fifoLookup q1 ev
  have hold_le : old ≤ now + holdNs := by
    by_cases hm : ∃ e ∈ q1, e.ev = ev
    · obtain ⟨e, he, hxe⟩ := hm
      subst hxe
      have hlk := fifoLookup_mem hv1.2.1 he
      change fifoLookup q1 e.ev ≤ now + holdNs
      rw [hlk]
      exact hmono1 e he
    · have hnot : ev ∉ q1.map (·.ev) := by
        intro h; obtain ⟨e, he, hxe⟩ := List.mem_map.mp h; exact hm ⟨e, he, hxe⟩
      have h0 := fifoLookup_eq_zero_of_not_mem hnot
      simp [old, h0]
  let q2 := q1.filter (fun e => e.ev != ev)
  change fifoValid E (q2 ++ [{ ev := ev, untilNs := max old (now + holdNs) }])
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hv1.1 e (List.mem_filter.mp h1).1
    · simp only [List.mem_singleton] at h2
      subst h2
      have hmax : now + holdNs ≤ max old (now + holdNs) := Nat.le_max_right _ _
      exact ⟨hev, Nat.lt_of_lt_of_le (by omega) hmax⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hv1.2.1
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have hne := (List.mem_filter.mp he).2
      simp only [bne_iff_ne, ne_eq] at hne
      exact hne
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · exact List.Pairwise.sublist (List.Sublist.map _ (List.filter_sublist)) hv1.2.2
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have hle := hmono1 e (List.mem_filter.mp he).1
      have hmax : now + holdNs ≤ max old (now + holdNs) := Nat.le_max_right _ _
      omega

theorem fifoPenalize_lookup {E now holdNs ev x : Nat} {q : List FifoEntry}
    (hv : fifoValid E q) :
    fifoLookup (fifoPenalize now holdNs ev q) x =
      if x = ev then max (expirePenalties now (fifoLookup q) x) (now + holdNs)
      else expirePenalties now (fifoLookup q) x := by
  unfold fifoPenalize
  have hv1 := fifoExpire_valid (now := now) hv
  let q1 := fifoExpire now q
  let q2 := q1.filter (fun e => e.ev != ev)
  let tail : List FifoEntry := [{ ev := ev, untilNs := max (fifoLookup q1 ev) (now + holdNs) }]
  change fifoLookup (q2 ++ tail) x = _
  have hnd2 : (q2.map (·.ev)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hv1.2.1
  have hnot_ev : ev ∉ q2.map (·.ev) := by
    intro hm
    obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
    have hne := (List.mem_filter.mp he).2
    simp [hxe] at hne
  have hnd_all : ((q2 ++ tail).map (·.ev)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd2, by simp [tail], ?_⟩
    intro a ha b hb
    simp only [tail, List.map_singleton, List.mem_singleton] at hb; subst hb
    intro heq; subst heq; exact hnot_ev ha
  rw [← fifoExpire_lookup (ev := x) hv]
  by_cases hx : x = ev
  · subst hx
    simp only [↓reduceIte]
    exact fifoLookup_mem hnd_all (List.mem_append_right _ (List.mem_singleton_self _))
  · simp only [hx, ↓reduceIte]
    by_cases hm : ∃ e ∈ q1, e.ev = x
    · obtain ⟨e, he, hxe⟩ := hm
      subst hxe
      have he2 : e ∈ q2 := List.mem_filter.mpr ⟨he, by simp [hx]⟩
      rw [fifoLookup_mem hnd_all (List.mem_append_left _ he2), fifoLookup_mem hv1.2.1 he]
    · have hnot1 : x ∉ q1.map (·.ev) := by
        intro h; obtain ⟨e, he, hxe⟩ := List.mem_map.mp h; exact hm ⟨e, he, hxe⟩
      have hnot_all : x ∉ (q2 ++ tail).map (·.ev) := by
        intro h
        rw [List.map_append, List.mem_append] at h
        rcases h with h1 | h2
        · obtain ⟨e, he, hxe⟩ := List.mem_map.mp h1
          exact hnot1 (List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, hxe⟩)
        · simp only [tail, List.map_singleton, List.mem_singleton] at h2
          exact hx h2
      rw [fifoLookup_eq_zero_of_not_mem hnot_all, fifoLookup_eq_zero_of_not_mem hnot1]

/-! ## 4. Structured fabric paths & union-channel completeness -/

theorem candidateCount_pos {f : Fabric} {srcSw dstSw : Nat}
    (hf : f.valid) (hs : f.isLeaf srcSw = true) (hd : f.isLeaf dstSw = true) :
    1 ≤ f.candidateCount srcSw dstSw := by
  cases f with
  | fatTree t =>
    simp only [Fabric.valid, Fabric.isLeaf, decide_eq_true_eq] at hf hs hd
    unfold Fabric.candidateCount
    have hw : 1 ≤ t.width := by unfold FatTreeSpec.Tree.width; omega
    simp only [hs, hd, and_self, ↓reduceIte]
    split
    · omega
    · split
      · exact hw
      · exact Nat.mul_pos hw hw
  | rail asws psws =>
    simp only [Fabric.valid, Fabric.isLeaf, decide_eq_true_eq] at hf hs hd
    unfold Fabric.candidateCount
    simp only [hs, hd, and_self, ↓reduceIte]
    split <;> omega

theorem ecmpRank_lt_candidateCount {f : Fabric} {seed key srcSw dstSw ev r : Nat}
    (h : f.ecmpRank seed key srcSw dstSw ev = some r) :
    r < f.candidateCount srcSw dstSw := by
  cases f with
  | fatTree t =>
    unfold Fabric.ecmpRank at h
    unfold Fabric.candidateCount
    dsimp only at h ⊢
    split at h
    · rename_i hleaves
      simp only [hleaves.1, hleaves.2, and_self, ↓reduceIte]
      split at h
      · rename_i heq
        simp only [heq, ↓reduceIte, Option.some.injEq] at h ⊢; omega
      · rename_i hne
        simp only [hne, ↓reduceIte]
        split at h
        · rename_i hpod
          simp only [hpod, ↓reduceIte]
          split at h
          · simp at h
          · rename_i hw0
            simp only [Option.some.injEq] at h
            subst h
            exact Nat.mod_lt _ (by omega)
        · rename_i hpod
          simp only [hpod, ↓reduceIte]
          split at h
          · simp at h
          · rename_i hw0
            simp only [Option.some.injEq] at h
            subst h
            have hg : hashWords seed tagHop [key, ev, srcSw, 0] % t.width < t.width :=
              Nat.mod_lt _ (by omega)
            have hc : hashWords seed tagHop [key, ev, t.agg (t.pod srcSw) (hashWords seed tagHop [key, ev, srcSw, 0] % t.width), 1] % t.width < t.width :=
              Nat.mod_lt _ (by omega)
            have hmul : (hashWords seed tagHop [key, ev, srcSw, 0] % t.width + 1) * t.width ≤ t.width * t.width :=
              Nat.mul_le_mul_right t.width (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
    · simp at h
  | rail asws psws =>
    unfold Fabric.ecmpRank at h
    unfold Fabric.candidateCount
    dsimp only at h ⊢
    split at h
    · rename_i hleaves
      simp only [hleaves.1, hleaves.2, and_self, ↓reduceIte]
      split at h
      · rename_i heq
        simp only [heq, ↓reduceIte, Option.some.injEq] at h ⊢; omega
      · rename_i hne
        simp only [hne, ↓reduceIte]
        split at h
        · simp at h
        · rename_i hp0
          simp only [Option.some.injEq] at h
          subst h
          exact Nat.mod_lt _ (by omega)
    · simp at h

theorem choiceToRank_lt_candidateCount {f : Fabric} {mode : SprayMode}
    {seed key srcSw dstSw choice r : Nat}
    (h : f.choiceToRank mode seed key srcSw dstSw choice = some r) :
    r < f.candidateCount srcSw dstSw := by
  cases mode
  · unfold Fabric.choiceToRank at h; dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; assumption
    · simp at h
  · unfold Fabric.choiceToRank at h; dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; assumption
    · simp at h
  · exact ecmpRank_lt_candidateCount h
  · exact ecmpRank_lt_candidateCount h

theorem switchPath_mem_allSwitchPaths {f : Fabric} {srcSw dstSw rank : Nat} {sp : List Nat}
    (hr : rank < f.candidateCount srcSw dstSw)
    (hsp : f.switchPath srcSw dstSw rank = some sp) :
    sp ∈ f.allSwitchPaths srcSw dstSw := by
  unfold Fabric.allSwitchPaths
  exact List.mem_filterMap.mpr ⟨rank, List.mem_range.mpr hr, hsp⟩

/-- Every channel hop of any candidate path rank belongs to `forwardUnionChannels`. -/
theorem routeLinks_mem_forwardUnionChannels {f : Fabric} {srcHost dstHost srcSw dstSw rank : Nat}
    {ls : List (RailSpec.Node × RailSpec.Node)} {ch : (RailSpec.Node × RailSpec.Node) × TargetLp}
    (hr : rank < f.candidateCount srcSw dstSw)
    (hl : f.routeLinks srcHost dstHost srcSw dstSw rank = some ls)
    (hch : ch ∈ routeChannels dstHost ls) :
    ch ∈ f.forwardUnionChannels srcHost dstHost srcSw dstSw := by
  unfold Fabric.routeLinks at hl
  cases hsp : f.switchPath srcSw dstSw rank with
  | none => simp [hsp] at hl
  | some sp =>
    simp only [hsp, Option.map_some, Option.some.injEq] at hl
    subst hl
    unfold Fabric.forwardUnionChannels
    exact List.mem_flatMap.mpr ⟨sp, switchPath_mem_allSwitchPaths hr hsp, hch⟩

/-- Every channel hop of any sprayed packet's decoded path belongs to `flowUnionChannels`. -/
theorem packetLinks_covered_by_flowUnionChannels {f : Fabric} {mode : SprayMode}
    {seed key srcHost dstHost srcSw dstSw choice : Nat} {hasFeedback : Bool}
    {ls : List (RailSpec.Node × RailSpec.Node)} {ch : (RailSpec.Node × RailSpec.Node) × TargetLp}
    (hpl : f.packetLinks mode seed key srcHost dstHost srcSw dstSw choice = some ls)
    (hch : ch ∈ routeChannels dstHost ls) :
    ch ∈ f.flowUnionChannels srcHost dstHost srcSw dstSw hasFeedback := by
  unfold Fabric.packetLinks at hpl
  cases hr : f.choiceToRank mode seed key srcSw dstSw choice with
  | none => simp [hr] at hpl
  | some rank =>
    simp only [hr, Option.bind_some] at hpl
    have hlt := choiceToRank_lt_candidateCount hr
    have hfwd := routeLinks_mem_forwardUnionChannels hlt hpl hch
    unfold Fabric.flowUnionChannels
    split
    · exact List.mem_append_left _ hfwd
    · exact hfwd

/-- Reversing the endpoints after choosing a rank reverses precisely that trip. -/
theorem switchPath_reverse (f : Fabric) (src dst rank : Nat) :
    f.switchPath dst src rank = (f.switchPath src dst rank).map List.reverse := by
  cases f with
  | fatTree t =>
    by_cases valid : src < t.leaves ∧ dst < t.leaves
    · by_cases same : src = dst
      · subst dst
        by_cases zero : rank = 0 <;> simp [Fabric.switchPath, valid.1, zero]
      by_cases pod : t.pod src = t.pod dst
      · by_cases small : rank < t.width <;>
          simp [Fabric.switchPath, valid.1, valid.2, same, Ne.symm same, pod, small]
      · by_cases small : rank < t.width * t.width <;>
          simp [Fabric.switchPath, valid.1, valid.2, same, Ne.symm same, pod, Ne.symm pod, small]
    · simp [Fabric.switchPath, valid, mt And.symm valid]
  | rail leaves spines =>
    by_cases valid : src < leaves ∧ dst < leaves
    · by_cases same : src = dst
      · subst dst
        by_cases zero : rank = 0 <;> simp [Fabric.switchPath, valid.1, zero]
      · by_cases small : rank < spines <;>
          simp [Fabric.switchPath, valid.1, valid.2, same, Ne.symm same, small]
    · simp [Fabric.switchPath, valid, mt And.symm valid]

/-- The rank still comes from the original hosts, even with a directional hash. -/
theorem feedbackLinks_of_rank {f : Fabric} {mode : SprayMode}
    {seed key srcSw dstSw choice rank : Nat} (srcHost dstHost : Nat)
    (hr : f.choiceToRank mode seed key srcSw dstSw choice = some rank) :
    f.feedbackLinks mode seed key srcHost dstHost srcSw dstSw choice =
      f.routeLinks dstHost srcHost dstSw srcSw rank := by
  unfold Fabric.feedbackLinks Fabric.feedbackSwitchPath Fabric.routeLinks
  rw [hr, Option.bind_some, switchPath_reverse f srcSw dstSw rank]

/-- Every possible ACK or NACK hop belongs to the channels of a flow with replies. -/
theorem feedbackLinks_covered_by_flowUnionChannels {f : Fabric} {mode : SprayMode}
    {seed key srcHost dstHost srcSw dstSw choice : Nat}
    {ls : List (RailSpec.Node × RailSpec.Node)} {ch : (RailSpec.Node × RailSpec.Node) × TargetLp}
    (hl : f.feedbackLinks mode seed key srcHost dstHost srcSw dstSw choice = some ls)
    (hch : ch ∈ routeChannels srcHost ls) :
    ch ∈ f.flowUnionChannels srcHost dstHost srcSw dstSw true := by
  apply List.mem_append_right
  unfold Fabric.feedbackLinks Fabric.feedbackSwitchPath at hl
  cases hr : f.choiceToRank mode seed key srcSw dstSw choice with
  | none => simp [hr] at hl
  | some rank =>
    cases hp : f.switchPath srcSw dstSw rank with
    | none => simp [hr, hp] at hl
    | some path =>
      simp only [hr, Option.bind_some, hp, Option.map_some, Option.some.injEq] at hl
      subst hl
      exact List.mem_flatMap.mpr
        ⟨path, switchPath_mem_allSwitchPaths (choiceToRank_lt_candidateCount hr) hp, hch⟩

end SprayProof
