import Proof.Bbr.Transitions

/-!
# The minimum RTT and ProbeRTT
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)

set_option linter.unusedSimpArgs false

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ} {r : bbr.Sample} {rs : Sample}

theorem min_rtt_len_spec : bbr.MIN_RTT_FILTER_LEN ⦃ r => r.val = BbrSpec.minRttFilterLen ∧ r.val ≤ 10000000000 ⦄ := by
  unfold bbr.MIN_RTT_FILTER_LEN
  obtain ⟨z, run, value⟩ := mul64 (x := 10#u64) (y := bbr.SECOND) (by rw [second_val]; decide)
  rw [run, WP.spec_ok, value, second_val]
  unfold BbrSpec.minRttFilterLen BbrSpec.second
  norm_num

theorem probe_rtt_duration_spec : bbr.PROBE_RTT_DURATION ⦃ r => r.val = BbrSpec.probeRttDuration ∧ r.val ≤ 200000000 ⦄ := by
  unfold bbr.PROBE_RTT_DURATION
  obtain ⟨z, run, value⟩ := mul64 (x := 200#u64) (y := bbr.MILLI) (by rw [milli_val]; decide)
  rw [run, WP.spec_ok, value, milli_val]
  unfold BbrSpec.probeRttDuration BbrSpec.milli
  norm_num

theorem update_min_rtt_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (sm : Samples r rs) (now : U64) :
    bbr.Bbr.update_min_rtt b f r now ⦃ q => Stands q f l (s.updateMinRtt rs now.val) ⦄ := by
  have w := small st h hn
  have stamp := w.minRttStamp
  have e1 : s.model.minRttStamp = b.min_rtt_stamp.val := by rw [st.model]; rfl
  have e3 : s.model.bw = b.bw.val := by rw [st.model]; rfl
  have e4 : s.model.minRtt = b.min_rtt.val := by rw [st.model]; rfl
  unfold bbr.Bbr.update_min_rtt BbrSpec.Sender.updateMinRtt
  obtain ⟨i, run, hi, hi'⟩ := Protocols.success min_rtt_len_spec
  obtain ⟨j, run', hj⟩ := add64 (x := b.min_rtt_stamp) (y := i) (by omega)
  rw [run, bind_ok, run', bind_ok]
  rw [e1, ← hi, sm.rtt]
  have same : (now > j) = (now.val > b.min_rtt_stamp.val + i.val) := by
    rw [gt_word, hj]
  by_cases late : now.val > b.min_rtt_stamp.val + i.val
  · simp only [same, late, decide_true, ↓reduceIte, or_true]
    have st1 : Stands { b with min_rtt_expired := true } f l { s with model.minRttExpired := true } := by
      open_state s st
      close_state []
    step with (bdp_multiple_spec st1 (room_expired h true) hn b.bw 50#u64 w.bw (by decide)) as ⟨v, hv, _⟩
    rw [← e3] at hv
    generalize BbrSpec.Sender.bdpMultiple _ _ _ = volume at hv ⊢
    cases has : r.has_data <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · open_state s st
      close_state [hv]
    · open_state s st
      close_state [hv]
  · simp only [same, late, decide_false, ↓reduceIte, bind_ok, or_false, Bool.false_eq_true]
    cases has : r.has_data <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    · open_state s st
      close_state []
    · rw [e4]
      by_cases less : r.rtt.val < b.min_rtt.val
      · simp only [lt_word, less, ↓reduceIte, WP.spec_ok]
        open_state s st
        close_state []
      · simp only [lt_word, less, ↓reduceIte, WP.spec_ok]
        open_state s st
        close_state []

theorem probe_rtt_cwnd_now_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) :
    bbr.Bbr.probe_rtt_cwnd_now b f.smss ⦃ q => q.val = s.probeRttCwndNow ⦄ := by
  have w := small st h hn
  have most := w.most
  have e1 : s.model.bw = b.bw.val := by rw [st.model]; rfl
  have e2 : s.model.probeRttCwnd = b.probe_rtt_cwnd.val := by rw [st.model]; rfl
  unfold bbr.Bbr.probe_rtt_cwnd_now BbrSpec.Sender.probeRttCwndNow BbrSpec.Sender.minPipeCwnd
  rw [e1, e2, st.smss]
  step with (bdp_multiple_spec st h hn b.bw 50#u64 w.bw (by decide)) as ⟨v, hv, _⟩
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  rw [max_word, min_word, hv, hi]

theorem check_probe_rtt_done_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (now : U64) :
    bbr.Bbr.check_probe_rtt_done b f now ⦃ q => Stands q.1 q.2 l (s.checkProbeRttDone now.val) ⦄ := by
  have w := small st h hn
  have picks := Nat.le_trans w.picks w.budget
  have e1 : s.model.probeRttDoneStamp = if b.probe_rtt_timed then some b.probe_rtt_done_stamp.val else none := by
    rw [st.model]; rfl
  unfold bbr.Bbr.check_probe_rtt_done BbrSpec.Sender.checkProbeRttDone
  rw [e1]
  by_cases timed : b.probe_rtt_timed = true
  swap
  · rw [ite_eq_right timed, ite_eq_right timed, WP.spec_ok]
    exact st
  rw [ite_eq_left timed, ite_eq_left timed]
  dsimp only
  by_cases early : now ≤ b.probe_rtt_done_stamp
  · have early' : ¬ now.val > b.probe_rtt_done_stamp.val := by rw [le_word] at early; omega
    rw [ite_eq_left early, ite_eq_right early', WP.spec_ok]
    exact st
  have early' : now.val > b.probe_rtt_done_stamp.val := by rw [le_word] at early; omega
  rw [ite_eq_right early, ite_eq_left early']
  have st1 : Stands { b with min_rtt_stamp := now } f l { s with model.minRttStamp := now.val } := by
    open_state s st
    close_state []
  step with (restore_cwnd_spec st1) as ⟨f1, st2, _⟩
  unfold BbrSpec.Sender.exitProbeRtt
  step with (reset_short_term_model_spec st2) as ⟨b1, st3⟩
  have picks1 : b1.picks.val ≤ 144115188075855872 := by
    have e : s.model.picks = b.picks.val := by rw [st.model]; rfl
    have e' : (BbrSpec.Sender.resetShortTermModel (BbrSpec.Sender.restoreCwnd { s with model.minRttStamp := now.val })).model.picks =
        s.model.picks := by
      unfold BbrSpec.Sender.resetShortTermModel BbrSpec.Sender.restoreCwnd BbrSpec.Sender.setCwnd BbrSpec.Sender.withReno
      dsimp only
      split <;> rfl
    rw [st3.model, e] at e'
    exact Nat.le_trans (Nat.le_of_eq e') picks
  generalize BbrSpec.Sender.resetShortTermModel _ = s3 at st3 ⊢
  have full : s3.model.fullBwReached = b1.full_bw_reached := by rw [st3.model]; rfl
  rw [full]
  by_cases reached : b1.full_bw_reached = true
  · rw [ite_eq_left reached, ite_eq_left reached]
    step with (start_probe_bw_down_spec st3 picks1 now) as ⟨b2, st4⟩
    unfold BbrSpec.Sender.startCruise
    generalize BbrSpec.Sender.startDown _ _ = s4 at st4 ⊢
    open_state s4 st4
    close_state []
  · rw [ite_eq_right reached, ite_eq_right reached, WP.spec_ok]
    open_state s3 st3
    close_state []

theorem handleProbeRtt_some {s1 : Sender} (e : s.markAppLimited = s1) {t : ℕ} (h : s1.model.probeRttDoneStamp = some t) (now : ℕ) :
    s.handleProbeRtt now =
      let s2 := if s1.model.roundStart then { s1 with model.probeRttRoundDone := true } else s1
      if s2.model.probeRttRoundDone then s2.checkProbeRttDone now else s2 := by
  unfold BbrSpec.Sender.handleProbeRtt
  rw [e]
  dsimp only
  split
  · rename_i none
    rw [none] at h
    cases h
  · rfl

theorem handleProbeRtt_none {s1 : Sender} (e : s.markAppLimited = s1) (h : s1.model.probeRttDoneStamp = none) (now : ℕ) :
    s.handleProbeRtt now = if s1.conn.inflight ≤ s1.probeRttCwndNow then
      BbrSpec.Sender.startRound { s1 with
        model.probeRttDoneStamp := some (now + BbrSpec.probeRttDuration), model.probeRttRoundDone := false }
      else s1 := by
  unfold BbrSpec.Sender.handleProbeRtt
  rw [e]
  dsimp only
  split
  · rfl
  · rename_i some
    rw [some] at h
    cases h

theorem handle_probe_rtt_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (now : U64)
    (hnow : now.val ≤ lastTime) :
    bbr.Bbr.handle_probe_rtt b f now ⦃ q => Stands q.1 q.2 l (s.handleProbeRtt now.val) ⦄ := by
  have w := small st h hn
  have time : now.val ≤ 4503599627370496 := by unfold lastTime at hnow; exact hnow
  unfold bbr.Bbr.handle_probe_rtt
  step with (mark_connection_app_limited_spec st w) as ⟨b1, st1⟩
  have h1 := room_markAppLimited h
  generalize marked : BbrSpec.Sender.markAppLimited s = s1 at st1 h1
  have e1 : s1.model.probeRttDoneStamp = if b1.probe_rtt_timed then some b1.probe_rtt_done_stamp.val else none := by
    rw [st1.model]; rfl
  have e2 : s1.model.roundStart = b1.round_start := by rw [st1.model]; rfl
  have e3 : s1.conn.inflight = b1.inflight.val := by rw [st1.conn]; rfl
  by_cases timed : b1.probe_rtt_timed = true
  · rw [ite_eq_left timed]
    rw [ite_eq_left timed] at e1
    rw [handleProbeRtt_some marked e1]
    dsimp only
    -- the flag of the round
    have flag : (if b1.round_start then ok true else ok b1.probe_rtt_round_done : Result Bool) =
        ok (b1.round_start || b1.probe_rtt_round_done) := by cases b1.round_start <;> rfl
    rw [flag, bind_ok]
    have st2 : Stands { b1 with probe_rtt_round_done := b1.round_start || b1.probe_rtt_round_done } f l
        (if s1.model.roundStart then { s1 with model.probeRttRoundDone := true } else s1) := by
      by_cases start : b1.round_start = true
      · rw [ite_eq_left (e2.trans start)]
        open_state s1 st1
        close_state [start, Bool.true_or]
      · rw [ite_eq_right (fun e => start (e2.symm.trans e))]
        have start : b1.round_start = false := by simpa using start
        have : { b1 with probe_rtt_round_done := b1.round_start || b1.probe_rtt_round_done } = b1 := by rw [start]; simp only [Bool.false_or]; rw [← start]
        rw [this]
        exact st1
    have h2 : Room n p a (if s1.model.roundStart then { s1 with model.probeRttRoundDone := true } else s1) := by
      split
      · exact room_roundDone h1 true
      · exact h1
    obtain ⟨s2, e5⟩ : ∃ s2, s2 = (if s1.model.roundStart then { s1 with model.probeRttRoundDone := true } else s1 : Sender) := ⟨_, rfl⟩
    rw [← e5] at st2 h2
    suffices goal : (if (b1.round_start || b1.probe_rtt_round_done) = true then
        bbr.Bbr.check_probe_rtt_done { b1 with probe_rtt_round_done := b1.round_start || b1.probe_rtt_round_done } f now
        else ok ({ b1 with probe_rtt_round_done := b1.round_start || b1.probe_rtt_round_done }, f)) ⦃ q =>
        Stands q.1 q.2 l (if s2.model.probeRttRoundDone then s2.checkProbeRttDone now.val else s2) ⦄ by
      rw [e5] at goal
      exact goal
    have e4 : s2.model.probeRttRoundDone = (b1.round_start || b1.probe_rtt_round_done) := by rw [st2.model]; rfl
    rw [e4]
    by_cases done : (b1.round_start || b1.probe_rtt_round_done) = true
    · rw [ite_eq_left done, ite_eq_left done]
      exact check_probe_rtt_done_spec st2 h2 hn now
    · rw [ite_eq_right done, ite_eq_right done, WP.spec_ok]
      exact st2
  · rw [ite_eq_right timed]
    rw [ite_eq_right timed] at e1
    rw [handleProbeRtt_none marked e1, e3]
    step with (probe_rtt_cwnd_now_spec st1 h1 hn) as ⟨v, hv⟩
    simp only [le_word, hv]
    split
    · obtain ⟨i, run, hi, hi'⟩ := Protocols.success probe_rtt_duration_spec
      obtain ⟨j, run', hj⟩ := add64 (x := now) (y := i) (by omega)
      rw [run, bind_ok, run', bind_ok]
      rw [hi] at hj
      refine WP.spec_bind (start_round_spec (f := f) (l := l) (s := { s1 with
        model.probeRttDoneStamp := some (now.val + BbrSpec.probeRttDuration), model.probeRttRoundDone := false }) ?_) ?_
      · open_state s1 st1
        close_state [hj, ↓reduceIte]
      · intro q st2
        rw [WP.spec_ok]
        exact st2
    · rw [WP.spec_ok]
      exact st1

theorem check_probe_rtt_spec (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) (sm : Samples r rs) (now : U64)
    (hnow : now.val ≤ lastTime) :
    bbr.Bbr.check_probe_rtt b f r now ⦃ q => Stands q.1 q.2 l (s.checkProbeRtt rs now.val) ⦄ := by
  have e1 : s.model.phase = phaseOf b.phase := by rw [st.model]; rfl
  have e2 : s.model.minRttExpired = b.min_rtt_expired := by rw [st.model]; rfl
  have e3 : s.model.idleRestart = b.idle_restart := by rw [st.model]; rfl
  unfold bbr.Bbr.check_probe_rtt BbrSpec.Sender.checkProbeRtt
  rw [e1, e2, e3, sm.delivered]
  dsimp only
  refine WP.spec_bind (Pₘ := fun q => q = (b.phase, decide (phaseOf b.phase = .probeRtt)))
    (by cases b.phase <;> simp only [WP.spec_ok] <;> rfl) ?_
  rintro _ rfl
  rw [uncurry_apply_pair]
  -- EnterProbeRTT
  have entered : (if decide (phaseOf b.phase = .probeRtt) then ok b
      else if b.min_rtt_expired then
        if b.idle_restart then ok b
        else do
          let q ← bbr.Bbr.save_cwnd b f
          bbr.Bbr.start_round { q with phase := bbr.Phase.ProbeRtt, is_bw_probe_stopping := true, probe_rtt_timed := false }
      else ok b : Result bbr.Bbr) ⦃ q => Stands q f l
        (if phaseOf b.phase ≠ .probeRtt ∧ b.min_rtt_expired = true ∧ (!b.idle_restart) = true then
          BbrSpec.Sender.startRound { s.saveCwnd with
            model.phase := .probeRtt, model.probeRttDoneStamp := none, model.isBwProbeStopping := true }
        else s) ⦄ := by
    by_cases inside : phaseOf b.phase = .probeRtt
    · simp only [inside, decide_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, WP.spec_ok]
      exact st
    cases b.min_rtt_expired <;> cases b.idle_restart <;>
      simp only [inside, decide_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true, true_and, and_true, and_false, false_and,
        Bool.not_true, Bool.not_false, WP.spec_ok] <;> try exact st
    step with (save_cwnd_spec st) as ⟨b1, st1⟩
    generalize BbrSpec.Sender.saveCwnd s = s1 at st1 ⊢
    refine start_round_spec ?_
    open_state s1 st1
    close_state [Bool.false_eq_true, ↓reduceIte]
  have h1 : Room n p a (if phaseOf b.phase ≠ .probeRtt ∧ b.min_rtt_expired = true ∧ (!b.idle_restart) = true then
          BbrSpec.Sender.startRound { s.saveCwnd with
            model.phase := .probeRtt, model.probeRttDoneStamp := none, model.isBwProbeStopping := true }
        else s) := by
    split
    · exact room_enterProbeRtt h
    · exact h
  refine WP.spec_bind entered ?_
  intro b1 st1
  generalize (if phaseOf b.phase ≠ .probeRtt ∧ b.min_rtt_expired = true ∧ (!b.idle_restart) = true then _ else s) = s1 at st1 h1 ⊢
  have e4 : s1.model.phase = phaseOf b1.phase := by rw [st1.model]; rfl
  rw [e4]
  refine WP.spec_bind (Pₘ := fun q => q = (b1.phase, decide (phaseOf b1.phase = .probeRtt)))
    (by cases b1.phase <;> simp only [WP.spec_ok] <;> rfl) ?_
  rintro _ rfl
  rw [uncurry_apply_pair]
  have handled : (if decide (phaseOf b1.phase = .probeRtt) then bbr.Bbr.handle_probe_rtt b1 f now else ok (b1, f)) ⦃ q =>
      Stands q.1 q.2 l (if phaseOf b1.phase = .probeRtt then s1.handleProbeRtt now.val else s1) ⦄ := by
    by_cases inside : phaseOf b1.phase = .probeRtt
    · simp only [inside, decide_true, ↓reduceIte]
      exact handle_probe_rtt_spec st1 h1 hn now hnow
    · simp only [inside, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact st1
  refine WP.spec_bind handled ?_
  rintro ⟨b2, f2⟩ st2
  dsimp only at st2
  rw [uncurry_apply_pair]
  generalize (if phaseOf b1.phase = .probeRtt then s1.handleProbeRtt now.val else s1) = s2 at st2 ⊢
  simp only [gt_word]
  have zero : (0#u64 : U64).val = 0 := rfl
  rw [zero]
  split
  · rw [WP.spec_ok]
    open_state s2 st2
    close_state []
  · rw [WP.spec_ok]
    exact st2

end BbrProof
