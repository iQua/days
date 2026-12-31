import Proof.Bbr.ProbeRtt

/-!
# The rate sample and the control parameters
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {r : bbr.Sample} {rs : Sample}

theorem generate_rate_sample_spec (st : Stands b f l s) (sm : Samples r rs)
    (small : (s.generateRateSample rs).2.rate ≤ topRate) :
    bbr.Bbr.generate_rate_sample b r ⦃ q => Stands q.1 f l (s.generateRateSample rs).1 ∧ Samples q.2 (s.generateRateSample rs).2 ⦄ := by
  -- the end of the application-limited phase
  have e1 : s.conn.appLimited = b.app_limited.val := by rw [st.conn]; rfl
  have e2 : s.conn.delivered = b.delivered.val := by rw [st.conn]; rfl
  have limited : ∃ x : U64, (if b.app_limited != 0#u64 then if b.delivered > b.app_limited then ok 0#u64 else ok b.app_limited
        else ok b.app_limited : Result U64) = ok x ∧
      Stands { b with app_limited := x } f l
        (if s.conn.appLimited ≠ 0 ∧ s.conn.delivered > s.conn.appLimited then { s with conn.appLimited := 0 } else s) := by
    have zero : (b.app_limited != 0#u64) = decide (b.app_limited.val ≠ 0) := by
      by_cases h : b.app_limited = 0#u64
      · simp [h]
      · have : b.app_limited.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp [h, this]
    have condition : (s.conn.appLimited ≠ 0 ∧ s.conn.delivered > s.conn.appLimited) =
        (b.app_limited.val ≠ 0 ∧ b.app_limited.val < b.delivered.val) := by rw [e1, e2]
    rw [zero]
    simp only [condition, gt_word, decide_eq_true_eq]
    by_cases h1 : b.app_limited.val ≠ 0
    · by_cases h2 : b.app_limited.val < b.delivered.val
      · refine ⟨0#u64, by simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte], ?_⟩
        rw [ite_eq_left ⟨h1, h2⟩]
        open_state s st
        close_state []
      · refine ⟨b.app_limited, by simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte], ?_⟩
        rw [ite_eq_right (fun e => h2 e.2)]
        exact st
    · refine ⟨b.app_limited, by rw [ite_eq_right h1], ?_⟩
      rw [ite_eq_right (fun e => h1 e.1)]
      exact st
  obtain ⟨x, run, st1⟩ := limited
  unfold bbr.Bbr.generate_rate_sample
  unfold BbrSpec.Sender.generateRateSample at small ⊢
  rw [run, bind_ok]
  dsimp only at small ⊢
  generalize (if s.conn.appLimited ≠ 0 ∧ s.conn.delivered > s.conn.appLimited then { s with conn.appLimited := 0 } else s : Sender) = s1
    at st1 small ⊢
  have e3 : s1.conn.delivered = b.delivered.val := by rw [st1.conn]; rfl
  have e4 : s1.conn.lost = b.lost.val := by rw [st1.conn]; rfl
  have e5 : s1.conn.minRtt = b.lifetime_min_rtt.val := by rw [st1.conn]; rfl
  have second : BbrSpec.second = bbr.SECOND.val := by rw [second_val]; rfl
  rw [e3, e4, e5, sm.hasData, sm.sendElapsed, sm.ackElapsed, sm.priorDelivered, sm.priorLost, second] at small ⊢
  by_cases has : r.has_data = true
  swap
  · have has' : (!r.has_data) = true := by simpa using has
    rw [ite_eq_right has, ite_eq_left has', WP.spec_ok]
    exact ⟨st1, sm⟩
  have has' : ¬ (!r.has_data) = true := by simpa using has
  rw [ite_eq_right has'] at small
  rw [ite_eq_left has, ite_eq_right has']
  simp only [lift, bind_ok, ge_word, gt_word]
  have interval := max_word r.send_elapsed r.ack_elapsed
  have delivered := sat_sub b.delivered r.prior_delivered
  have lost := sat_sub b.lost r.prior_lost
  generalize core.cmp.impls.OrdU64.max r.send_elapsed r.ack_elapsed = i at interval ⊢
  generalize core.num.U64.saturating_sub b.delivered r.prior_delivered = d at delivered ⊢
  generalize core.num.U64.saturating_sub b.lost r.prior_lost = o at lost ⊢
  rw [← interval, ← delivered, ← lost] at small ⊢
  have zero : (0#u64 : U64).val = 0 := rfl
  by_cases short : b.lifetime_min_rtt.val ≤ i.val
  swap
  · have short' : i.val < b.lifetime_min_rtt.val ∨ i.val = 0 := Or.inl (by omega)
    rw [ite_eq_right short, ite_eq_left short', WP.spec_ok]
    refine ⟨st1, ?_⟩
    obtain ⟨⟩ := sm
    constructor <;> first | rfl | assumption
  rw [ite_eq_left short, zero]
  by_cases none : 0 < i.val
  swap
  · have none' : i.val < b.lifetime_min_rtt.val ∨ i.val = 0 := Or.inr (by omega)
    rw [ite_eq_right none, ite_eq_left none', WP.spec_ok]
    refine ⟨st1, ?_⟩
    obtain ⟨⟩ := sm
    constructor <;> first | rfl | assumption
  have some' : ¬ (i.val < b.lifetime_min_rtt.val ∨ i.val = 0) := by omega
  rw [ite_eq_right some'] at small
  rw [ite_eq_left none, ite_eq_right some']
  have fits : d.val * bbr.SECOND.val / i.val < 18446744073709551616 := by
    refine Nat.lt_of_le_of_lt small ?_
    unfold topRate; decide
  step with (mul_div_spec d bbr.SECOND i fits) as ⟨rate, hrate⟩
  refine ⟨st1, ?_⟩
  obtain ⟨⟩ := sm
  constructor <;> first | rfl | assumption | exact hrate.symm

theorem advance_latest_delivery_signals_spec (st : Stands b f l s) (sm : Samples r rs) :
    bbr.Bbr.advance_latest_delivery_signals b r ⦃ q => Stands q f l (s.advanceLatestDeliverySignals rs) ⦄ := by
  have e1 : s.model.lossRoundStart = b.loss_round_start := by rw [st.model]; rfl
  unfold bbr.Bbr.advance_latest_delivery_signals BbrSpec.Sender.advanceLatestDeliverySignals
  by_cases start : b.loss_round_start = true
  · rw [ite_eq_left start, ite_eq_left (e1.trans start), WP.spec_ok, sm.rate, sm.delivered]
    open_state s st
    close_state []
  · rw [ite_eq_right start, ite_eq_right (fun e => start (e1.symm.trans e)), WP.spec_ok]
    exact st

theorem init_pacing_rate_words (st : Stands b f l s) (smss rtt : U64) (same : smss = f.smss) (most : smss.val ≤ 16777216)
    (small : rtt.val ≤ 4503599627370496) :
    bbr.Bbr.init_pacing_rate b smss rtt ⦃ q => Stands q f l (s.initPacingRate rtt.val) ⦄ := by
  have e1 : s.initialCwnd = min (10 * smss.val) (max (2 * smss.val) 14600) := by
    unfold BbrSpec.Sender.initialCwnd; rw [st.smss, same]
  have second : BbrSpec.second = bbr.SECOND.val := by rw [second_val]; rfl
  have value := second_val
  unfold bbr.Bbr.init_pacing_rate BbrSpec.Sender.initPacingRate
  step with (initial_cwnd_words smss most) as ⟨i, hi⟩
  rw [e1, ← hi, second]
  have i_le : i.val ≤ 167772160 := by omega
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  have e2 : 277 * (i.val * bbr.SECOND.val) / (100 * rtt.val) = j.val * bbr.SECOND.val / k.val := by rw [hj, hk, Nat.mul_assoc]
  have fits : j.val * bbr.SECOND.val / k.val < 18446744073709551616 := by
    refine Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ?_
    rw [value]; omega
  step with (mul_div_spec j bbr.SECOND k fits) as ⟨q, hq⟩
  rw [e2]
  open_state s st
  close_state [hq]

theorem set_pacing_rate_with_gain_spec (st : Stands b f l s) (w : Small n p a b f) (gain : U64) (hg : gain.val ≤ 277) :
    bbr.Bbr.set_pacing_rate_with_gain b gain ⦃ q => Stands q f l (s.setPacingRateWithGain gain.val) ⦄ := by
  have bw := w.bw
  have percent := percent_val
  have e1 : s.model.bw = b.bw.val := by rw [st.model]; rfl
  have e2 : s.model.fullBwReached = b.full_bw_reached := by rw [st.model]; rfl
  have e3 : s.conn.pacingRate = b.pacing_rate.val := by rw [st.conn]; rfl
  have product : gain.val * bbr.PACING_PERCENT.val ≤ 277 * 99 := by rw [percent]; omega
  obtain ⟨i, run, hi⟩ := mul64 (x := gain) (y := bbr.PACING_PERCENT) (by omega)
  have most : b.bw.val * i.val ≤ 1099511627776 * 27423 := Nat.mul_le_mul bw (by omega)
  have fits : b.bw.val * i.val / (10000#u64 : U64).val < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  obtain ⟨j, run', hj⟩ := Protocols.success (mul_div_spec b.bw i 10000#u64 fits)
  have rate : (core.cmp.impls.OrdU64.max j 1#u64).val = max 1 (gain.val * b.bw.val * (100 - BbrSpec.pacingMargin) / 10000) := by
    rw [max_word, hj, hi, percent, Nat.max_comm]
    have : b.bw.val * (gain.val * 99) = gain.val * b.bw.val * (100 - BbrSpec.pacingMargin) := by
      rw [Nat.mul_comm b.bw.val, Nat.mul_right_comm]; rfl
    rw [this]; rfl
  unfold bbr.Bbr.set_pacing_rate_with_gain BbrSpec.Sender.setPacingRateWithGain
  rw [run, bind_ok, run', bind_ok]
  simp only [lift, bind_ok]
  generalize core.cmp.impls.OrdU64.max j 1#u64 = x at rate ⊢
  rw [e1, ← rate]
  have st1 : Stands { b with pacing_rate := x } f l { s with conn.pacingRate := x.val } := by
    open_state s st
    close_state []
  have condition : (s.model.fullBwReached = true ∨ x.val > s.conn.pacingRate) = (b.full_bw_reached = true ∨ x > b.pacing_rate) := by
    rw [e2, e3, gt_word]
  simp only [condition]
  by_cases h1 : b.full_bw_reached = true
  · rw [ite_eq_left h1, ite_eq_left (Or.inl h1), WP.spec_ok]
    exact st1
  · rw [ite_eq_right h1]
    by_cases h2 : x > b.pacing_rate
    · rw [ite_eq_left h2, ite_eq_left (Or.inr h2), WP.spec_ok]
      exact st1
    · rw [ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩), WP.spec_ok]
      exact st

theorem set_send_quantum_spec (st : Stands b f l s) (smss : U64) (same : smss = f.smss) (most : smss.val ≤ 16777216) :
    bbr.Bbr.set_send_quantum b smss ⦃ q => Stands q f l s.setSendQuantum ⦄ := by
  have e1 : s.conn.pacingRate = b.pacing_rate.val := by rw [st.conn]; rfl
  obtain ⟨i, r1, v1⟩ := div64 bbr.SECOND (y := bbr.MILLI) (by rw [milli_val]; decide)
  have v1 : i.val = 1000 := by rw [v1, second_val, milli_val]
  obtain ⟨j, r2, v2⟩ := div64 b.pacing_rate (y := i) (by rw [v1]; decide)
  obtain ⟨k, r3, v3⟩ := mul64 (x := 2#u64) (y := smss) (by simp; omega)
  have v3 : k.val = 2 * smss.val := by simpa using v3
  have share : b.pacing_rate.val * BbrSpec.milli / BbrSpec.second = b.pacing_rate.val / 1000 := by
    unfold BbrSpec.milli BbrSpec.second; omega
  have limit : BbrSpec.maxQuantum = bbr.MAX_QUANTUM.val := by rw [quantum_val]; rfl
  unfold bbr.Bbr.set_send_quantum BbrSpec.Sender.setSendQuantum
  rw [r1, bind_ok, r2, bind_ok, r3, e1, share, limit, st.smss, ← same]
  open_state s st
  close_state [max_word, min_word, v3, v2, v1]

theorem bound_cwnd_for_model_spec (st : Stands b f l s) (most : f.smss.val ≤ 16777216) :
    bbr.Bbr.bound_cwnd_for_model b f ⦃ q => Stands b q l s.boundCwndForModel ∧ q = { f with cwnd := q.cwnd } ⦄ := by
  have e1 : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  have e2 : s.model.inflightLongterm = b.inflight_longterm.val := by rw [st.model]; rfl
  have e3 : s.model.inflightShortterm = b.inflight_shortterm.val := by rw [st.model]; rfl
  unfold bbr.Bbr.bound_cwnd_for_model BbrSpec.Sender.boundCwndForModel BbrSpec.Sender.minPipeCwnd
  rw [e1, e2, e3, st.cwnd, st.smss]
  have headroom := inflight_with_headroom_spec st most
  generalize hcap : (match phaseOf b.phase with
    | .down | .refill | .up => b.inflight_longterm.val
    | .cruise | .probeRtt => s.inflightWithHeadroom
    | .startup | .drain => BbrSpec.inf) = cap
  refine WP.spec_bind (Pₘ := fun q => q.1 = f ∧ q.2.val = cap) ?_ ?_
  · rw [← hcap]
    cases b.phase <;> simp only [phaseOf, WP.spec_ok, true_and, infinite_val]
    all_goals
      refine WP.spec_bind headroom fun q hq => ?_
      rw [WP.spec_ok]
      exact ⟨rfl, hq⟩
  rintro ⟨f1, x⟩ ⟨e, hx⟩
  dsimp only at e hx
  subst e
  rw [uncurry_apply_pair]
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  refine set_cwnd_stands st ?_
  rw [min_word, max_word, min_word, hx, hi, ← hcap]
  rfl

theorem set_cwnd_spec (st : Stands b f l s) (h : Room n p a s) (sm : Samples r rs) (hn : n + r.newly_acked.val ≤ topBudget) :
    bbr.Bbr.set_cwnd b f r ⦃ q => Stands b q l (s.updateCwnd rs) ⦄ := by
  have hn' : n ≤ topBudget := by omega
  have hn'' : n + r.newly_acked.val ≤ 144115188075855872 := by unfold topBudget at hn; exact hn
  have w := small st h hn'
  have most := w.most
  have cwnd := w.cwnd
  have quantum := w.quantum
  have extra := w.extraAcked
  have e1 : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  have e2 : s.model.bw = b.bw.val := by rw [st.model]; rfl
  have e3 : s.model.extraAcked = b.extra_acked.val := by rw [st.model]; rfl
  have e4 : s.model.fullBwReached = b.full_bw_reached := by rw [st.model]; rfl
  have e5 : s.conn.delivered = b.delivered.val := by rw [st.conn]; rfl
  have e6 : s.conn.sendQuantum = b.send_quantum.val := by rw [st.conn]; rfl
  unfold bbr.Bbr.set_cwnd BbrSpec.Sender.updateCwnd
  dsimp only
  step with (cwnd_gain_spec b.phase) as ⟨gain, hgain, hgain'⟩
  step with (bdp_multiple_spec st h hn' b.bw gain w.bw hgain') as ⟨gained, hgained, hgained'⟩
  simp only [lift, bind_ok]
  step with (quantization_budget_spec st w _) as ⟨limit, hlimit⟩
  have sum : (core.num.U64.saturating_add gained b.extra_acked).val = gained.val + b.extra_acked.val := by
    rw [sat_add]; unfold BbrSpec.inf; omega
  have limit_eq : limit.val = s.quantizationBudget (s.bdpMultiple s.model.bw s.model.phase.cwndGain + s.model.extraAcked) := by
    rw [hlimit, sum, e1, e2, e3, ← hgain, ← hgained]
    refine Nat.min_eq_right ?_
    unfold BbrSpec.Sender.quantizationBudget BbrSpec.Sender.minPipeCwnd
    rw [st.smss, e6]
    unfold BbrSpec.inf
    split <;> omega
  rw [← limit_eq, e4, e5, st.cwnd, sm.newlyAcked]
  step as ⟨grown, hgrown⟩
  generalize hwindow : (if b.full_bw_reached = true then min (f.cwnd.val + r.newly_acked.val) limit.val
    else if f.cwnd.val < limit.val ∨ b.delivered.val < s.initialCwnd then f.cwnd.val + r.newly_acked.val else f.cwnd.val) = window
  refine WP.spec_bind (Pₘ := fun q => q.val = window) ?_ ?_
  · rw [← hwindow, ← hgrown]
    by_cases full : b.full_bw_reached = true
    · rw [ite_eq_left full, ite_eq_left full, WP.spec_ok, min_word]
    · rw [ite_eq_right full, ite_eq_right full]
      by_cases below : f.cwnd < limit
      · have below' := (lt_word _ _).mp below
        rw [ite_eq_left below, ite_eq_left (Or.inl below'), WP.spec_ok]
      · have below' : ¬ f.cwnd.val < limit.val := fun e => below ((lt_word _ _).mpr e)
        rw [ite_eq_right below]
        step with (initial_cwnd_spec st w) as ⟨first, hfirst⟩
        rw [← hfirst]
        simp only [lt_word, below', false_or]
        split <;> rw [WP.spec_ok]
  intro x hx
  step as ⟨floor, hfloor⟩
  have floored := max_word x floor
  rw [hx, hfloor, ← st.smss] at floored
  generalize core.cmp.impls.OrdU64.max x floor = y at floored ⊢
  have floor_eq : max window s.minPipeCwnd = y.val := floored.symm
  rw [floor_eq]
  refine WP.spec_bind (Pₘ := fun q => q = (b.phase, decide (phaseOf b.phase = .probeRtt)))
    (by cases b.phase <;> simp only [WP.spec_ok] <;> rfl) ?_
  rintro _ rfl
  rw [uncurry_apply_pair]
  have capped : (if decide (phaseOf b.phase = .probeRtt) then do
        let q ← bbr.Bbr.probe_rtt_cwnd_now b f.smss
        ok (core.cmp.impls.OrdU64.min y q)
      else ok y : Result U64) ⦃ q => q.val = if s.model.phase = .probeRtt then min y.val s.probeRttCwndNow else y.val ⦄ := by
    by_cases inside : phaseOf b.phase = .probeRtt
    · rw [ite_eq_left (e1.trans inside)]
      simp only [inside, decide_true, ↓reduceIte]
      step with (probe_rtt_cwnd_now_spec st h hn') as ⟨q, hq⟩
      rw [min_word, hq]
    · rw [ite_eq_right (fun e => inside (e1.symm.trans e))]
      simp only [inside, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  refine WP.spec_bind capped ?_
  intro z hz
  have st1 := set_cwnd_stands st hz
  refine WP.spec_mono (bound_cwnd_for_model_spec st1 (by exact most)) fun q hq => ?_
  exact hq.1

end BbrProof
