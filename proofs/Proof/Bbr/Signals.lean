import Proof.Bbr.Transitions

/-!
# The first steps of an ACK

The rate sample, the delivery signals, the rounds, the bandwidth, the lower bounds, and the ends of STARTUP and DRAIN.
-/

namespace BbrProof

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {r : bbr.Sample} {rs : Sample}

/-- The numbers of the model in the words of Rust. -/
macro "in_words" : tactic => `(tactic| simp only [modelOf, connOf])

theorem update_latest_delivery_signals_spec (st : Stands b f l s) (sm : Samples r rs) :
    bbr.Bbr.update_latest_delivery_signals b r ⦃ q => Stands q f l (s.updateLatestDeliverySignals rs) ⦄ := by
  open_state s st
  unfold bbr.Bbr.update_latest_delivery_signals BbrSpec.Sender.updateLatestDeliverySignals
  simp only [lift, bind_ok, sm.hasData, sm.priorDelivered, sm.rate, sm.delivered, ge_word]
  in_words
  cases r.has_data <;> by_cases h : b.loss_round_delivered.val ≤ r.prior_delivered.val <;>
    simp only [h, ge_iff_le, and_true, and_false, true_and, false_and, Bool.false_eq_true, ↓reduceIte] <;>
    close_state [max_word]

theorem update_round_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs) :
    bbr.Bbr.update_round b r ⦃ q => Stands q f (l.advance q.round_start) (s.updateRound rs) ⦄ := by
  have number := st.round
  have budget := w.budget
  have rounds := w.roundCount
  have since := w.roundsSince
  open_state s st
  unfold bbr.Bbr.update_round BbrSpec.Sender.updateRound BbrSpec.Sender.startRound bbr.Bbr.start_round
  simp only [sm.hasData, sm.priorDelivered]
  in_words
  cases r.has_data <;> by_cases h : b.next_round_delivered.val ≤ r.prior_delivered.val <;>
    simp only [h, ge_word, ge_iff_le, and_true, and_false, true_and, false_and, Bool.false_eq_true, ↓reduceIte, bind_ok,
      uncurry_apply_pair, decide_true, decide_false]
  iterate 2 (· close_state [])
  · step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have number : i.val = (l.advance true).round := by rw [hi, number]; rfl
    close_state [hi, hj]
  · close_state []

theorem update_max_bw_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs) :
    bbr.Bbr.update_max_bw b r ⦃ q => Stands q f (l.advance q.round_start) (s.updateMaxBw rs) ⦄ := by
  unfold bbr.Bbr.update_max_bw BbrSpec.Sender.updateMaxBw
  step with (update_round_spec st w sm) as ⟨b1, st1⟩
  generalize BbrSpec.Sender.updateRound _ _ = s at st1 ⊢
  simp only [sm.rate, sm.appLimited, lift, bind_ok, gt_word, ge_word]
  have zero : (0#u64 : U64).val = 0 := rfl
  have e : s.model.maxBw = b1.max_bw.val := by rw [st1.model]; rfl
  rw [zero, e]
  open_state s st1
  by_cases h1 : 0 < r.rate.val <;> by_cases h2 : b1.max_bw.val ≤ r.rate.val <;> cases r.app_limited <;>
    simp only [h1, h2, gt_iff_lt, ge_iff_le, true_and, false_and, true_or, false_or, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    close_state [max_word]

theorem seven_tenths (x : U64) : bbr.mul_div x 7#u64 10#u64 ⦃ r => r.val = 7 * x.val / 10 ⦄ := by
  have := u64_lt x
  have e : x.val * (7#u64 : U64).val / (10#u64 : U64).val = 7 * x.val / 10 := by rw [Nat.mul_comm]; rfl
  refine WP.spec_mono (mul_div_spec x 7#u64 10#u64 (by rw [e]; omega)) fun r value => ?_
  rw [value, e]

theorem adapt_lower_bounds_spec (st : Stands b f l s) :
    bbr.Bbr.adapt_lower_bounds b f ⦃ q => Stands q f l s.adaptLowerBounds ∧ q.round_start = b.round_start ⦄ := by
  have cwnd := st.cwnd
  have phase : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  have loss : s.model.isLossInRound = b.is_loss_in_round := by rw [st.model]; rfl
  unfold bbr.Bbr.adapt_lower_bounds BbrSpec.Sender.adaptLowerBounds
  rw [cwnd, phase, loss, probing_eq, bind_ok]
  cases (phaseOf b.phase).probing <;> cases h : b.is_loss_in_round <;>
    simp only [Bool.not_true, Bool.not_false, true_or, or_true, or_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, and_true] <;>
    try assumption
  open_state s st
  in_words
  have pick (x y : U64) : (if x = bbr.INFINITE then ok y else ok x) = ok (if x = bbr.INFINITE then y else x) := by
    split <;> rfl
  have value (x y : U64) : (if x = bbr.INFINITE then y else x).val = if x.val = BbrSpec.inf then y.val else x.val := by
    simp only [is_infinite]; split <;> rfl
  rw [pick, pick, bind_ok, bind_ok]
  step with (seven_tenths _) as ⟨i, hi⟩
  simp only [lift, bind_ok]
  step with (seven_tenths _) as ⟨j, hj⟩
  rw [value] at hi hj
  close_state [max_word, hi, hj, h]
  rfl

theorem update_congestion_signals_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs) :
    bbr.Bbr.update_congestion_signals b f r ⦃ q => Stands q f (l.advance q.round_start) (s.updateCongestionSignals rs) ⦄ := by
  unfold bbr.Bbr.update_congestion_signals BbrSpec.Sender.updateCongestionSignals
  step with (update_max_bw_spec st w sm) as ⟨b1, st1⟩
  generalize BbrSpec.Sender.updateMaxBw _ _ = s at st1 ⊢
  have e : s.model.lossRoundStart = b1.loss_round_start := by rw [st1.model]; rfl
  rw [e]
  cases b1.loss_round_start <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  · assumption
  · step with (adapt_lower_bounds_spec st1) as ⟨b2, st2, same⟩
    rw [← same] at st2
    generalize BbrSpec.Sender.adaptLowerBounds _ = s at st2 ⊢
    open_state s st2
    close_state []

theorem check_full_bw_reached_spec (st : Stands b f l s) (w : Small n p a b f) (sm : Samples r rs) :
    bbr.Bbr.check_full_bw_reached b r ⦃ q => Stands q f l (s.checkFullBwReached rs) ⦄ := by
  have full := w.fullBw
  have count := w.count
  have e1 : s.model.fullBwNow = b.full_bw_now := by rw [st.model]; rfl
  have e2 : s.model.roundStart = b.round_start := by rw [st.model]; rfl
  have e3 : s.model.fullBw = b.full_bw.val := by rw [st.model]; rfl
  unfold bbr.Bbr.check_full_bw_reached BbrSpec.Sender.checkFullBwReached
  rw [e1, e2, e3, sm.appLimited, sm.rate]
  cases h1 : b.full_bw_now <;> cases h2 : b.round_start <;> cases r.app_limited <;>
    simp only [Bool.not_true, Bool.not_false, true_or, or_true, or_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> try assumption
  have count : b.full_bw_count.val ≤ 2 := count.resolve_left (by rw [h1]; decide)
  step as ⟨i, hi⟩
  simp only [lift, bind_ok, ge_word]
  have least : (core.num.U64.saturating_add b.full_bw i).val ≤ r.rate.val ↔ 4 * r.rate.val ≥ 5 * b.full_bw.val := by
    rw [sat_add, hi]
    unfold BbrSpec.inf
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  by_cases grown : 4 * r.rate.val ≥ 5 * b.full_bw.val
  · rw [ite_eq_left (least.mpr grown), ite_eq_left grown]
    exact reset_full_bw_spec st r.rate
  · rw [ite_eq_right (fun h => grown (least.mp h)), ite_eq_right grown]
    step as ⟨j, hj⟩
    open_state s st
    in_words
    by_cases three : 3 ≤ j.val
    · have : j ≥ 3#u8 := by scalar_tac
      have three' : 3 ≤ b.full_bw_count.val + 1 := by omega
      simp only [this, three', ge_iff_le, ↓reduceIte, decide_true, Bool.or_true]
      close_state [hj, h2]
    · have : ¬ j ≥ 3#u8 := by scalar_tac
      have three' : ¬ 3 ≤ b.full_bw_count.val + 1 := by omega
      simp only [this, three', ge_iff_le, ↓reduceIte, decide_false, Bool.or_false]
      close_state [hj, h1, h2]

theorem check_startup_high_loss_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (sm : Samples r rs) :
    bbr.Bbr.check_startup_high_loss b f r ⦃ q => Stands q f l (s.checkStartupHighLoss rs) ⦄ := by
  have w := small st h hn
  have e1 : s.model.fullBwReached = b.full_bw_reached := by rw [st.model]; rfl
  have e2 : s.model.lossRoundStart = b.loss_round_start := by rw [st.model]; rfl
  have e3 : s.model.lossEventsInRound = b.loss_events_in_round.val := by rw [st.model]; rfl
  have e4 : BbrSpec.startupFullLossCnt = 6 := rfl
  have e5 : s.model.bw = b.bw.val := by rw [st.model]; rfl
  unfold bbr.Bbr.check_startup_high_loss BbrSpec.Sender.checkStartupHighLoss BbrSpec.Sender.bdp
  rw [e1, e2, e3, e4, e5, st.recovering, sm.lost, sm.txInFlight, is_inflight_too_high_eq]
  cases h1 : b.full_bw_reached <;> cases h2 : b.loss_round_start <;> cases h3 : f.recovering <;>
    simp only [Bool.not_true, Bool.not_false, true_or, or_true, or_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> try assumption
  simp only [lt_word, loss_count_val, bind_ok]
  split
  · rw [WP.spec_ok]; assumption
  · cases BbrSpec.Sender.isInflightTooHigh r.lost.val r.tx_in_flight.val <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · first | assumption | (rw [WP.spec_ok]; assumption)
    · have st1 : Stands { b with full_bw_reached := true, loss_round_start := true } f l { s with model.fullBwReached := true } := by
        open_state s st
        close_state [h2]
      have h1 := room_fullBwReached h true
      step with (bdp_of_spec st1 h1 b.bw w.bw) as ⟨i, hi, _⟩
      have same : BbrSpec.Sender.bdpOf { s with model.fullBwReached := true } b.bw.val = s.bdpOf b.bw.val := rfl
      rw [same] at hi
      generalize s.bdpOf b.bw.val = bdp at hi ⊢
      open_state s st
      close_state [max_word, hi, h2]

theorem check_startup_done_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (sm : Samples r rs) :
    bbr.Bbr.check_startup_done b f r ⦃ q => Stands q f l (s.checkStartupDone rs) ⦄ := by
  unfold bbr.Bbr.check_startup_done BbrSpec.Sender.checkStartupDone
  step with (check_startup_high_loss_spec st h hn sm) as ⟨b1, st1⟩
  generalize BbrSpec.Sender.checkStartupHighLoss _ _ = s at st1 ⊢
  have e1 : s.model.phase = phaseOf b1.phase := by rw [st1.model]; rfl
  have e2 : s.model.fullBwReached = b1.full_bw_reached := by rw [st1.model]; rfl
  rw [e1, e2]
  have back (phase : bbr.Phase) (e : b1.phase = phase) : { b1 with phase := phase } = b1 := by rw [← e]
  cases h1 : b1.phase <;> simp only [bind_ok, uncurry_apply_pair, phaseOf, reduceCtorEq, false_and, true_and,
    Bool.false_eq_true, ↓reduceIte, WP.spec_ok, back _ h1] <;> try assumption
  cases h2 : b1.full_bw_reached <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> try assumption
  unfold BbrSpec.Sender.enterDrain
  open_state s st1
  close_state [h2]

theorem check_drain_done_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (now : U64) :
    bbr.Bbr.check_drain_done b f now ⦃ q => Stands q f l (s.checkDrainDone now.val) ⦄ := by
  have w := small st h hn
  have budget := w.budget
  have start := w.drainStart
  have picks := Nat.le_trans w.picks budget
  have e1 : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  have e2 : s.conn.inflight = b.inflight.val := by rw [st.conn]; rfl
  have e3 : s.model.bw = b.bw.val := by rw [st.model]; rfl
  have e4 : s.model.roundCount = b.round_count.val := by rw [st.model]; rfl
  have e5 : s.model.drainStartRound = b.drain_start_round.val := by rw [st.model]; rfl
  have back (phase : bbr.Phase) (e : b.phase = phase) : { b with phase := phase } = b := by rw [← e]
  unfold bbr.Bbr.check_drain_done BbrSpec.Sender.checkDrainDone
  rw [e1, e2, e3, e4, e5]
  cases h1 : b.phase <;> simp only [bind_ok, uncurry_apply_pair, phaseOf, reduceCtorEq, false_and, true_and,
    Bool.false_eq_true, ↓reduceIte, WP.spec_ok, back _ h1] <;> try assumption
  step with (inflight_for_spec st h hn b.bw w.bw) as ⟨i, hi⟩
  simp only [le_word, hi]
  by_cases low : b.inflight.val ≤ s.inflightFor b.bw.val 100
  · simp only [low, true_or, ↓reduceIte]
    exact start_probe_bw_down_spec st picks now
  · simp only [low, false_or, ↓reduceIte]
    step as ⟨j, hj⟩
    simp only [gt_word, hj, gt_iff_lt]
    split
    · exact start_probe_bw_down_spec st picks now
    · first | assumption | (rw [WP.spec_ok]; assumption)

end BbrProof
