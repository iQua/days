import Proof.Bbr.Signals

/-!
# The cycle of ProbeBW
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {r : bbr.Sample} {rs : Sample}

theorem probe_inflight_longterm_upward_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs)
    (newly : rs.newlyAcked = p) (finite : b.inflight_longterm.val ≠ BbrSpec.inf) :
    bbr.Bbr.probe_inflight_longterm_upward b f r ⦃ q => Stands q f l (s.probeInflightLongtermUpward rs) ⦄ := by
  have acked := w.acked
  have slope := w.slope
  have least := w.least
  have budget := w.budget
  have delivered := w.delivered
  have rounds := w.slopeRounds
  have longterm := w.longterm.resolve_left finite
  have newly : r.newly_acked.val = p := by rw [← sm.newlyAcked]; exact newly
  have e1 : s.model.inflightLongterm = b.inflight_longterm.val := by rw [st.model]; rfl
  have e2 : s.model.bwProbeUpAcked = b.bw_probe_up_acked.val := by rw [st.model]; rfl
  have e3 : s.model.probeUpAckedPerInc = b.probe_up_acked_per_inc.val := by rw [st.model]; rfl
  have e4 : s.model.roundStart = b.round_start := by rw [st.model]; rfl
  have same : s.probeInflightLongtermUpward rs = if !s.isCwndLimited ∨ f.cwnd.val < b.inflight_longterm.val then s
      else
        let s1 : Sender := { s with
          model.bwProbeUpAcked := b.bw_probe_up_acked.val + r.newly_acked.val -
            (b.bw_probe_up_acked.val + r.newly_acked.val) / b.probe_up_acked_per_inc.val * b.probe_up_acked_per_inc.val
          model.inflightLongterm := b.inflight_longterm.val +
            (b.bw_probe_up_acked.val + r.newly_acked.val) / b.probe_up_acked_per_inc.val * f.smss.val }
        if b.round_start then s1.raiseSlope else s1 := by
    unfold BbrSpec.Sender.probeInflightLongtermUpward
    rw [← e1, ← e2, ← e3, ← e4, ← st.cwnd, ← st.smss, ← sm.newlyAcked]
  rw [same]
  unfold bbr.Bbr.probe_inflight_longterm_upward
  rw [is_cwnd_limited_eq st, bind_ok]
  cases s.isCwndLimited <;>
    simp only [Bool.not_true, Bool.not_false, true_or, false_or, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> try assumption
  simp only [lt_word]
  split
  · rw [WP.spec_ok]; assumption
  step as ⟨i, hi⟩
  -- the new limit and the rest
  have both : ∃ x y : U64, (if i >= b.probe_up_acked_per_inc
        then (do
          let delta ← i / b.probe_up_acked_per_inc
          let i3 ← delta * b.probe_up_acked_per_inc
          let i4 ← i - i3
          let i5 ← delta * f.smss
          let i6 ← b.inflight_longterm + i5
          ok (i6, i4))
        else ok (b.inflight_longterm, i) : Result (U64 × U64)) = ok (x, y) ∧
      x.val = b.inflight_longterm.val + i.val / b.probe_up_acked_per_inc.val * f.smss.val ∧
      y.val = i.val - i.val / b.probe_up_acked_per_inc.val * b.probe_up_acked_per_inc.val := by
    by_cases more : i ≥ b.probe_up_acked_per_inc
    · rw [ite_eq_left more]
      obtain ⟨delta, r1, v1⟩ := div64 i (y := b.probe_up_acked_per_inc) (by omega)
      have small : delta.val * b.probe_up_acked_per_inc.val ≤ i.val := by rw [v1]; exact Nat.div_mul_le_self _ _
      have small' : delta.val * f.smss.val ≤ i.val := Nat.le_trans (Nat.mul_le_mul_left _ slope) small
      obtain ⟨x3, r3, v3⟩ := mul64 (x := delta) (y := b.probe_up_acked_per_inc) (by omega)
      obtain ⟨x4, r4, v4⟩ := sub64 (x := i) (y := x3) (by omega)
      obtain ⟨x5, r5, v5⟩ := mul64 (x := delta) (y := f.smss) (by omega)
      obtain ⟨x6, r6, v6⟩ := add64 (x := b.inflight_longterm) (y := x5) (by omega)
      refine ⟨x6, x4, by simp only [r1, r3, r4, r5, r6, bind_ok], ?_, ?_⟩
      · rw [v6, v5, v1]
      · rw [v4, v3, v1]
    · rw [ite_eq_right more]
      have : i.val / b.probe_up_acked_per_inc.val = 0 := Nat.div_eq_of_lt (by rw [ge_word] at more; omega)
      exact ⟨_, _, rfl, by rw [this]; omega, by rw [this]; omega⟩
  obtain ⟨x, y, run, hx, hy⟩ := both
  rw [run, bind_ok, uncurry_apply_pair]
  rw [hi] at hx hy
  have st1 : Stands { b with inflight_longterm := x, bw_probe_up_acked := y } f l { s with
      model.bwProbeUpAcked := b.bw_probe_up_acked.val + r.newly_acked.val -
        (b.bw_probe_up_acked.val + r.newly_acked.val) / b.probe_up_acked_per_inc.val * b.probe_up_acked_per_inc.val
      model.inflightLongterm := b.inflight_longterm.val +
        (b.bw_probe_up_acked.val + r.newly_acked.val) / b.probe_up_acked_per_inc.val * f.smss.val } := by
    open_state s st
    close_state [hx, hy]
  by_cases start : b.round_start = true
  · rw [ite_eq_left start, ite_eq_left start]
    exact raise_inflight_longterm_slope_spec st1 rounds
  · rw [ite_eq_right start, ite_eq_right start, WP.spec_ok]
    exact st1

/-- The end of `adapt_long_term_model`, which each of its branches repeats. -/
def raise_limit (b : bbr.Bbr) (f : bbr.Flow) (r : bbr.Sample) : Result (Bool × bbr.Bbr) := do
  if b.inflight_longterm != bbr.INFINITE
  then
    let high ← bbr.is_inflight_too_high r.lost r.tx_in_flight
    if high
    then ok (false, b)
    else
      let limit ← lift (core.cmp.impls.OrdU64.max b.inflight_longterm r.tx_in_flight)
      if phaseOf b.phase = .up
      then
        let q ← bbr.Bbr.probe_inflight_longterm_upward { b with inflight_longterm := limit } f r
        ok (false, q)
      else ok (false, { b with inflight_longterm := limit })
  else ok (false, b)

theorem adapt_long_term_model_eq (b : bbr.Bbr) (f : bbr.Flow) (r : bbr.Sample) :
    bbr.Bbr.adapt_long_term_model b f r =
      if b.is_bw_probe_stopping && b.round_start then
        let c := { b with is_bw_probe_stopping := false, check_probe_loss := false }
        if (phaseOf b.phase).inProbeBw then
          let c := if r.app_limited then c else { c with bw_previous := b.bw_current, bw_current := 0#u64 }
          if b.prev_probe_precautionary && !b.prev_probe_too_high then do
            let q ← bbr.Bbr.start_probe_bw_refill c
            ok (true, q)
          else raise_limit c f r
        else raise_limit c f r
      else raise_limit b f r := by
  obtain ⟨⟩ := b
  rename_i phase start _ _ _ _ _ stopping _ high precautionary _ _ _
  unfold bbr.Bbr.adapt_long_term_model raise_limit
  dsimp only
  rw [in_probe_bw_eq, bind_ok]
  cases phase <;> cases stopping <;> cases start <;> cases high <;> cases precautionary <;> cases r.app_limited <;>
    simp only [phaseOf, BbrSpec.Phase.inProbeBw, bind_ok, uncurry_apply_pair, reduceCtorEq, Bool.false_eq_true, ↓reduceIte,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false]

/-- The end of `adaptLongTermModel`. -/
def raiseLimit (s : Sender) (rs : Sample) : Sender :=
  if BbrSpec.Sender.isInflightTooHigh rs.lost rs.txInFlight ∨ s.model.inflightLongterm = BbrSpec.inf then s
  else
    let s := { s with model.inflightLongterm := max s.model.inflightLongterm rs.txInFlight }
    if s.model.phase = .up then s.probeInflightLongtermUpward rs else s

theorem adaptLongTermModel_eq (s : Sender) (rs : Sample) : s.adaptLongTermModel rs =
    if s.model.isBwProbeStopping && s.model.roundStart then
      let c := { s with model.checkProbeLoss := false, model.isBwProbeStopping := false }
      if s.model.phase.inProbeBw then
        let c := if rs.appLimited then c else c.advanceMaxBwFilter
        if s.model.prevProbePrecautionary && !s.model.prevProbeTooHigh then (c.startRefill, true)
        else (raiseLimit c rs, false)
      else (raiseLimit c rs, false)
    else (raiseLimit s rs, false) := by
  obtain ⟨_, _, _, _, _, model⟩ := s
  obtain ⟨phase, _, start, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stopping, _, high,
    precautionary⟩ := model
  unfold BbrSpec.Sender.adaptLongTermModel raiseLimit
  dsimp only
  by_cases starts : (stopping && start) = true
  · obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp starts
    cases phase <;> cases high <;> cases precautionary <;> cases rs.appLimited <;>
      simp only [BbrSpec.Phase.inProbeBw, BbrSpec.Sender.advanceMaxBwFilter, reduceCtorEq, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, and_true, and_false, true_and, false_and, and_self] <;>
      split <;> rfl
  · cases stopping <;> cases start <;> first
      | exact absurd rfl starts
      | (simp only [BbrSpec.Phase.inProbeBw, BbrSpec.Sender.advanceMaxBwFilter, reduceCtorEq, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, and_true, and_false, true_and, false_and, and_self]
         split <;> rfl)

theorem raise_limit_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs) (room : SampleRoom n p rs) :
    raise_limit b f r ⦃ q => q.1 = false ∧ Stands q.2 f l (raiseLimit s rs) ⦄ := by
  have acked := w.acked
  have budget := w.budget
  have delivered := w.delivered
  have tx : r.tx_in_flight.val ≤ 1152921504606846976 := by rw [← sm.txInFlight]; exact room.inFlight
  have e1 : s.model.inflightLongterm = b.inflight_longterm.val := by rw [st.model]; rfl
  unfold raise_limit raiseLimit
  rw [e1, sm.lost, sm.txInFlight, is_inflight_too_high_eq]
  by_cases infinite : b.inflight_longterm = bbr.INFINITE
  · have value := (is_infinite _).mp infinite
    have no : (b.inflight_longterm != bbr.INFINITE) = false := by simp [infinite]
    simp only [no, value, or_true, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, true_and]
    exact st
  have value : b.inflight_longterm.val ≠ BbrSpec.inf := fun e => infinite ((is_infinite _).mpr e)
  have yes : (b.inflight_longterm != bbr.INFINITE) = true := by simp [infinite]
  simp only [yes, value, or_false, ↓reduceIte, bind_ok]
  by_cases high : BbrSpec.Sender.isInflightTooHigh r.lost.val r.tx_in_flight.val = true
  · rw [ite_eq_left high, ite_eq_left high, WP.spec_ok]
    exact ⟨rfl, st⟩
  rw [ite_eq_right high, ite_eq_right high]
  simp only [lift, bind_ok]
  have limit := max_word b.inflight_longterm r.tx_in_flight
  generalize core.cmp.impls.OrdU64.max b.inflight_longterm r.tx_in_flight = x at limit ⊢
  have longterm := w.longterm.resolve_left value
  have st1 : Stands { b with inflight_longterm := x } f l
      { s with model.inflightLongterm := max b.inflight_longterm.val r.tx_in_flight.val } := by
    open_state s st
    close_state [limit]
  have w1 : Small n p a { b with inflight_longterm := x } f := { w with longterm := Or.inr (by dsimp only; omega) }
  have phase : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  by_cases up : phaseOf b.phase = .up
  · rw [ite_eq_left up, ite_eq_left (phase.trans up)]
    step with (probe_inflight_longterm_upward_spec st1 w1 sm room.newly (by unfold BbrSpec.inf; dsimp only; omega)) as ⟨q, st2⟩
    exact st2
  · rw [ite_eq_right up, ite_eq_right (fun e => up (phase.symm.trans e)), WP.spec_ok]
    exact ⟨rfl, st1⟩

theorem adapt_long_term_model_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs) (room : SampleRoom n p rs) :
    bbr.Bbr.adapt_long_term_model b f r ⦃ q => q.1 = (s.adaptLongTermModel rs).2 ∧ Stands q.2 f l (s.adaptLongTermModel rs).1 ⦄ := by
  have e1 : s.model.isBwProbeStopping = b.is_bw_probe_stopping := by rw [st.model]; rfl
  have e2 : s.model.roundStart = b.round_start := by rw [st.model]; rfl
  have e3 : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  have e4 : s.model.prevProbePrecautionary = b.prev_probe_precautionary := by rw [st.model]; rfl
  have e5 : s.model.prevProbeTooHigh = b.prev_probe_too_high := by rw [st.model]; rfl
  rw [adapt_long_term_model_eq, adaptLongTermModel_eq, e1, e2, e3, e4, e5, sm.appLimited]
  by_cases ending : (b.is_bw_probe_stopping && b.round_start) = true
  swap
  · rw [ite_eq_right ending, ite_eq_right ending]
    exact raise_limit_spec st w sm room
  rw [ite_eq_left ending, ite_eq_left ending]
  dsimp only
  have st1 : Stands { b with is_bw_probe_stopping := false, check_probe_loss := false } f l
      { s with model.checkProbeLoss := false, model.isBwProbeStopping := false } := by
    open_state s st
    close_state []
  have w1 : Small n p a { b with is_bw_probe_stopping := false, check_probe_loss := false } f := { w with }
  by_cases probing : (phaseOf b.phase).inProbeBw = true
  swap
  · rw [ite_eq_right probing, ite_eq_right probing]
    exact raise_limit_spec st1 w1 sm room
  rw [ite_eq_left probing, ite_eq_left probing]
  have next : ∃ c, c = (if r.app_limited then { b with is_bw_probe_stopping := false, check_probe_loss := false }
      else { b with is_bw_probe_stopping := false, check_probe_loss := false, bw_previous := b.bw_current, bw_current := 0#u64 }) ∧
      Small n p a c f ∧ Stands c f l (if r.app_limited then { s with model.checkProbeLoss := false, model.isBwProbeStopping := false }
        else BbrSpec.Sender.advanceMaxBwFilter { s with model.checkProbeLoss := false, model.isBwProbeStopping := false }) := by
    refine ⟨_, rfl, ?_⟩
    by_cases limited : r.app_limited = true
    · rw [ite_eq_left limited, ite_eq_left limited]
      exact ⟨w1, st1⟩
    · rw [ite_eq_right limited, ite_eq_right limited]
      refine ⟨{ w with bwPrevious := w.bwCurrent, bwCurrent := Nat.zero_le _ }, ?_⟩
      unfold BbrSpec.Sender.advanceMaxBwFilter
      open_state s st
      close_state []
  obtain ⟨c, e, w2, st2⟩ := next
  rw [← e]
  by_cases again : (b.prev_probe_precautionary && !b.prev_probe_too_high) = true
  · rw [ite_eq_left again, ite_eq_left again]
    step with (start_probe_bw_refill_spec st2) as ⟨q, st3⟩
    exact st3
  · rw [ite_eq_right again, ite_eq_right again]
    exact raise_limit_spec st2 w2 sm room

/-! ## The questions of the cycle -/

/-- Rounds up, so that Rust can compare a product instead of a quotient. -/
theorem rounds_reach (rounds target smss : ℕ) (h : 0 < smss) :
    rounds ≥ min (BbrSpec.divUp target smss) 63 ↔ rounds ≥ 63 ∨ rounds * smss ≥ target := by
  unfold BbrSpec.divUp
  have : (target + smss - 1) / smss ≤ rounds ↔ target ≤ rounds * smss := by
    rw [Nat.div_le_iff_le_mul_add_pred h, Nat.mul_comm smss]
    omega
  omega

theorem is_time_to_probe_bw_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (now : U64) :
    bbr.Bbr.is_time_to_probe_bw b f now ⦃ q => q = s.isTimeToProbeBw now.val ⦄ := by
  have w := small st h hn
  have stamp := w.cycleStamp
  have wait := w.probeWait
  have least := w.least
  have most := w.most
  have e1 : s.model.cycleStamp = b.cycle_stamp.val := by rw [st.model]; rfl
  have e2 : s.model.bwProbeWait = b.bw_probe_wait.val := by rw [st.model]; rfl
  have e3 : s.model.roundsSinceProbeUp = b.rounds_since_probe_up.val := by rw [st.model]; rfl
  have e4 : BbrSpec.maxProbeRounds = 63 := rfl
  unfold bbr.Bbr.is_time_to_probe_bw BbrSpec.Sender.isTimeToProbeBw
  rw [e1, e2, e3, e4, st.smss]
  have reach := rounds_reach b.rounds_since_probe_up.val s.targetInflight f.smss.val least
  simp only [reach]
  step as ⟨i, hi⟩
  simp only [gt_word, ge_word, rounds_val, hi]
  by_cases h1 : b.cycle_stamp.val + b.bw_probe_wait.val < now.val
  · simp only [h1, ↓reduceIte, WP.spec_ok, gt_iff_lt, true_or, decide_true]
  by_cases h2 : 63 ≤ b.rounds_since_probe_up.val
  · simp only [h1, h2, ↓reduceIte, WP.spec_ok, gt_iff_lt, ge_iff_le, true_or, or_true, decide_true]
  simp only [h1, h2, ↓reduceIte, gt_iff_lt, ge_iff_le, false_or]
  have product : b.rounds_since_probe_up.val * f.smss.val ≤ 63 * 16777216 := Nat.mul_le_mul (by omega) most
  step as ⟨x, hx⟩
  step with (target_inflight_spec st h hn) as ⟨y, hy, _⟩
  rw [hx, hy]

theorem is_time_to_cruise_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) :
    bbr.Bbr.is_time_to_cruise b f.smss ⦃ q => q = s.isTimeToCruise ⦄ := by
  have w := small st h hn
  have e1 : s.conn.inflight = b.inflight.val := by rw [st.conn]; rfl
  have e2 : s.model.maxBw = b.max_bw.val := by rw [st.model]; rfl
  unfold bbr.Bbr.is_time_to_cruise BbrSpec.Sender.isTimeToCruise
  rw [e1, e2]
  step with (inflight_with_headroom_spec st w.most) as ⟨i, hi⟩
  simp only [le_word, hi]
  by_cases h1 : b.inflight.val ≤ s.inflightWithHeadroom
  · simp only [h1, ↓reduceIte, true_and]
    step with (inflight_for_spec st h hn b.max_bw w.maxBw) as ⟨j, hj⟩
    rw [hj]
  · simp only [h1, ↓reduceIte, WP.spec_ok, false_and, decide_false]

theorem is_time_to_go_down_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs) (found : U64)
    (hfound : found.val ≤ 144115188075855872) :
    bbr.Bbr.is_time_to_go_down b f r found ⦃ q => q.1 = (s.isTimeToGoDown rs found.val).2 ∧
      Stands q.2 f l (s.isTimeToGoDown rs found.val).1 ⦄ := by
  have most := w.most
  have e1 : s.model.prevProbeTooHigh = b.prev_probe_too_high := by rw [st.model]; rfl
  have e2 : s.model.inflightLongterm = b.inflight_longterm.val := by rw [st.model]; rfl
  have e3 : s.model.fullBwNow = b.full_bw_now := by rw [st.model]; rfl
  have same : s.isTimeToGoDown rs found.val =
      if b.prev_probe_too_high ∧ found.val + f.smss.val > b.inflight_longterm.val then
        ({ s with model.prevProbePrecautionary := true }, true)
      else if s.isCwndLimited ∧ f.cwnd.val ≥ b.inflight_longterm.val then (s.resetFullBw r.rate.val, false)
      else (s, b.full_bw_now) := by
    unfold BbrSpec.Sender.isTimeToGoDown
    rw [← e1, ← e2, ← e3, st.smss, st.cwnd, sm.rate]
  rw [same]
  -- the second half, which both branches of Rust repeat
  have rest : (do
      let limited ← bbr.Bbr.is_cwnd_limited b
      if limited then
        if f.cwnd >= b.inflight_longterm then
          let q ← bbr.Bbr.reset_full_bw b r.rate
          ok (false, q)
        else ok (b.full_bw_now, b)
      else ok (b.full_bw_now, b) : Result (Bool × bbr.Bbr)) ⦃ q =>
        q.1 = (if s.isCwndLimited ∧ f.cwnd.val ≥ b.inflight_longterm.val then (s.resetFullBw r.rate.val, false)
          else (s, b.full_bw_now)).2 ∧
        Stands q.2 f l (if s.isCwndLimited ∧ f.cwnd.val ≥ b.inflight_longterm.val then (s.resetFullBw r.rate.val, false)
          else (s, b.full_bw_now)).1 ⦄ := by
    rw [is_cwnd_limited_eq st, bind_ok]
    simp only [ge_word]
    cases s.isCwndLimited
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, WP.spec_ok, true_and]
      exact st
    · by_cases reached : b.inflight_longterm.val ≤ f.cwnd.val
      · simp only [reached, ge_iff_le, and_self, ↓reduceIte]
        step with (reset_full_bw_spec st r.rate) as ⟨q, st1⟩
        exact st1
      · simp only [reached, ge_iff_le, and_false, ↓reduceIte, WP.spec_ok, true_and]
        exact st
  unfold bbr.Bbr.is_time_to_go_down
  by_cases high : b.prev_probe_too_high = true
  · rw [ite_eq_left high]
    step as ⟨i, hi⟩
    by_cases above : i > b.inflight_longterm
    · have above' : found.val + f.smss.val > b.inflight_longterm.val := by rw [gt_word] at above; omega
      rw [ite_eq_left above, ite_eq_left ⟨high, above'⟩, WP.spec_ok]
      refine ⟨rfl, ?_⟩
      open_state s st
      close_state []
    · have above' : ¬ found.val + f.smss.val > b.inflight_longterm.val := by rw [gt_word] at above; omega
      have no : ¬ (b.prev_probe_too_high = true ∧ found.val + f.smss.val > b.inflight_longterm.val) := fun e => above' e.2
      rw [ite_eq_right above, ite_eq_right no]
      exact rest
  · have no : ¬ (b.prev_probe_too_high = true ∧ found.val + f.smss.val > b.inflight_longterm.val) := fun e => high e.1
    rw [ite_eq_right high, ite_eq_right no]
    exact rest

theorem update_probe_bw_cycle_phase_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (sm : Samples r rs)
    (room : SampleRoom n p rs) (found : U64) (hfound : found.val ≤ 144115188075855872) (now : U64) :
    bbr.Bbr.update_probe_bw_cycle_phase b f r found now ⦃ q => Stands q f l (s.updateProbeBwCyclePhase rs found.val now.val) ⦄ := by
  have w := small st h hn
  have e1 : s.model.fullBwReached = b.full_bw_reached := by rw [st.model]; rfl
  unfold bbr.Bbr.update_probe_bw_cycle_phase BbrSpec.Sender.updateProbeBwCyclePhase
  rw [sm.hasData, e1]
  cases r.has_data <;> cases b.full_bw_reached <;>
    simp only [Bool.not_true, Bool.not_false, true_or, or_true, or_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> try assumption
  have h1 := room_adaptLongTermModel h hn room
  step with (adapt_long_term_model_spec st w sm room) as ⟨decided, b1, e, st1⟩
  rw [← e]
  generalize (s.adaptLongTermModel rs).1 = s1 at st1 h1 ⊢
  have w1 := small st1 h1 hn
  have picks := Nat.le_trans w1.picks w1.budget
  have phase : s1.model.phase = phaseOf b1.phase := by rw [st1.model]; rfl
  have start : s1.model.roundStart = b1.round_start := by rw [st1.model]; rfl
  cases decided
  swap
  · simp only [↓reduceIte, WP.spec_ok]
    exact st1
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [phase]
  cases now_phase : b1.phase <;> simp only [phaseOf, WP.spec_ok] <;> try assumption
  · step with (is_time_to_probe_bw_spec st1 h1 hn now) as ⟨go, hgo⟩
    rw [← hgo]
    cases go
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step with (is_time_to_cruise_spec st1 h1 hn) as ⟨cruise, hcruise⟩
      rw [← hcruise]
      cases cruise
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact st1
      · simp only [↓reduceIte, WP.spec_ok]
        unfold BbrSpec.Sender.startCruise
        open_state s1 st1
        close_state []
    · simp only [↓reduceIte]
      exact start_probe_bw_refill_spec st1
  · step with (is_time_to_probe_bw_spec st1 h1 hn now) as ⟨go, hgo⟩
    rw [← hgo]
    cases go
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact st1
    · simp only [↓reduceIte]
      exact start_probe_bw_refill_spec st1
  · rw [start]
    by_cases started : b1.round_start = true
    · rw [ite_eq_left started, ite_eq_left started]
      refine start_probe_bw_up_spec ?_ (by exact w1.slopeRounds) r.rate sm.rate
      open_state s1 st1
      close_state []
    · rw [ite_eq_right started, ite_eq_right started, WP.spec_ok]
      exact st1
  · step with (is_time_to_go_down_spec st1 w1 sm found hfound) as ⟨go, b2, e', st2⟩
    rw [← e']
    have picks2 : b2.picks.val ≤ 144115188075855872 := by
      have h2 := room_isTimeToGoDown h1 room.rate found.val
      have w2 := small st2 h2 hn
      exact Nat.le_trans w2.picks w2.budget
    generalize (s1.isTimeToGoDown rs found.val).1 = s2 at st2 ⊢
    cases go
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact st2
    · simp only [↓reduceIte]
      refine start_probe_bw_down_spec ?_ (by exact picks2) now
      open_state s2 st2
      close_state []

end BbrProof
