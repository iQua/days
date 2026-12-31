import Proof.Bbr.Act

/-!
# The model does not touch the TCP sender

`UpdateOnACK` changes the window, and nothing else of the TCP sender (`poured_updateOnAck`).
-/

namespace BbrProof

open BbrSpec (Sender Sample)

variable (s : Sender) (rs : Sample) (now found : ℕ)

theorem tcp_latest : (s.updateLatestDeliverySignals rs).tcp = s.tcp := by
  unfold BbrSpec.Sender.updateLatestDeliverySignals; dsimp only; split <;> rfl

theorem tcp_maxBw : (s.updateMaxBw rs).tcp = s.tcp := by
  have round : (s.updateRound rs).tcp = s.tcp := by unfold BbrSpec.Sender.updateRound; split <;> rfl
  unfold BbrSpec.Sender.updateMaxBw; dsimp only; split <;> exact round

theorem tcp_congestion : (s.updateCongestionSignals rs).tcp = s.tcp := by
  have lower : ∀ s : Sender, s.adaptLowerBounds.tcp = s.tcp := by intro s; unfold BbrSpec.Sender.adaptLowerBounds; split <;> rfl
  unfold BbrSpec.Sender.updateCongestionSignals; dsimp only
  split
  · exact (lower _).trans (tcp_maxBw s rs)
  · exact tcp_maxBw s rs

theorem tcp_fullBw : (s.checkFullBwReached rs).tcp = s.tcp := by
  unfold BbrSpec.Sender.checkFullBwReached
  split
  · rfl
  · split <;> rfl

theorem tcp_startup : (s.checkStartupDone rs).tcp = s.tcp := by
  have high : (s.checkStartupHighLoss rs).tcp = s.tcp := by
    unfold BbrSpec.Sender.checkStartupHighLoss
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  unfold BbrSpec.Sender.checkStartupDone; dsimp only
  split <;> exact high

theorem tcp_down : (s.startDown now).tcp = s.tcp := rfl

theorem tcp_refill : s.startRefill.tcp = s.tcp := rfl

theorem tcp_cruise : s.startCruise.tcp = s.tcp := rfl

theorem tcp_up (loss : Bool) : (BbrSpec.Sender.startUp { s with model.checkProbeLoss := loss } rs).tcp = s.tcp := rfl

theorem tcp_drain : (s.checkDrainDone now).tcp = s.tcp := by
  unfold BbrSpec.Sender.checkDrainDone
  split
  · exact tcp_down s now
  · rfl

theorem tcp_adapt : (s.adaptLongTermModel rs).1.tcp = s.tcp := by
  have upward : ∀ s : Sender, (s.probeInflightLongtermUpward rs).tcp = s.tcp := by
    intro s; unfold BbrSpec.Sender.probeInflightLongtermUpward
    split
    · rfl
    · dsimp only; split <;> rfl
  unfold BbrSpec.Sender.adaptLongTermModel
  dsimp only
  generalize h1 : (if s.model.isBwProbeStopping ∧ s.model.roundStart then
    { s with model.checkProbeLoss := false, model.isBwProbeStopping := false } else s : Sender) = s1
  have e1 : s1.tcp = s.tcp := by rw [← h1]; split <;> rfl
  generalize h2 : (if (s.model.isBwProbeStopping ∧ s.model.roundStart) ∧ s1.model.phase.inProbeBw ∧ !rs.appLimited then s1.advanceMaxBwFilter else s1 : Sender) = s2
  have e2 : s2.tcp = s.tcp := by rw [← h2, ← e1]; split <;> rfl
  split
  · exact e2
  · split
    · exact e2
    · split
      · exact (upward _).trans e2
      · exact e2

theorem tcp_cycle : (s.updateProbeBwCyclePhase rs found now).tcp = s.tcp := by
  unfold BbrSpec.Sender.updateProbeBwCyclePhase
  split
  · rfl
  have e := tcp_adapt s rs
  generalize s.adaptLongTermModel rs = q at e
  obtain ⟨s1, decided⟩ := q
  dsimp only at e ⊢
  split
  · exact e
  split
  · split
    · exact (tcp_refill _).trans e
    · split
      · exact (tcp_cruise _).trans e
      · exact e
  · split
    · exact (tcp_refill _).trans e
    · exact e
  · split
    · exact (tcp_up _ rs _).trans e
    · exact e
  · have go : (s1.isTimeToGoDown rs found).1.tcp = s1.tcp := by
      unfold BbrSpec.Sender.isTimeToGoDown
      split
      · rfl
      · split <;> rfl
    generalize s1.isTimeToGoDown rs found = q at go
    obtain ⟨s2, go'⟩ := q
    dsimp only at go ⊢
    split
    · exact (tcp_down _ now).trans (go.trans e)
    · exact go.trans e
  · exact e

theorem tcp_oldMinRtt (expired : Bool) (w : ℕ) : (if expired then { s with model.probeRttCwnd := w } else s : Sender).tcp = s.tcp := by
  split <;> rfl

theorem tcp_newMinRtt (expired : Bool) (rtt : Option ℕ) : (match rtt with
    | some r => if r < s.model.minRtt ∨ expired then { s with model.minRtt := r, model.minRttStamp := now } else s
    | none => s : Sender).tcp = s.tcp := by
  split
  · split <;> rfl
  · rfl

theorem tcp_minRtt : (s.updateMinRtt rs now).tcp = s.tcp := by
  unfold BbrSpec.Sender.updateMinRtt
  generalize decide (now > s.model.minRttStamp + BbrSpec.minRttFilterLen) = expired
  exact (tcp_newMinRtt _ now expired rs.rtt).trans
    ((tcp_oldMinRtt _ expired _).trans (show ({ s with model.minRttExpired := expired } : Sender).tcp = s.tcp from rfl))

variable {s} in
theorem Poured.eq_left {s1 s2 : Sender} (h : s1.tcp = s.tcp) (p : Poured s1 s2) : Poured s s2 := (Poured.of_eq h).trans p

theorem poured_probeRtt : Poured s (s.checkProbeRtt rs now) := by
  have handle : ∀ s : Sender, Poured s (s.handleProbeRtt now) := by
    intro s
    unfold BbrSpec.Sender.handleProbeRtt
    have e : s.markAppLimited.tcp = s.tcp := rfl
    dsimp only
    generalize s.markAppLimited = s1 at e
    split
    · split <;> exact .of_eq e
    · generalize h2 : (if s1.model.roundStart then { s1 with model.probeRttRoundDone := true } else s1 : Sender) = s2
      have e2 : s2.tcp = s.tcp := by rw [← h2, ← e]; split <;> rfl
      split
      · exact .eq_left e2 (idle_done s2 now).1
      · exact .of_eq e2
  unfold BbrSpec.Sender.checkProbeRtt
  dsimp only
  generalize h1 : (if s.model.phase ≠ .probeRtt ∧ s.model.minRttExpired ∧ !s.model.idleRestart then
    ({ s.saveCwnd with model.phase := .probeRtt, model.probeRttDoneStamp := none, model.isBwProbeStopping := true } : Sender).startRound else s) = s1
  have e1 : s1.tcp = s.tcp := by rw [← h1]; split <;> rfl
  generalize h2 : (if s1.model.phase = .probeRtt then s1.handleProbeRtt now else s1) = s2
  have p2 : Poured s1 s2 := by
    rw [← h2]
    split
    · exact handle s1
    · exact .of_eq rfl
  have p : Poured s s2 := .eq_left e1 p2
  split
  · exact p.trans (.of_eq rfl)
  · exact p

theorem poured_model : Poured s (s.updateModelAndState rs found now) := by
  unfold BbrSpec.Sender.updateModelAndState
  dsimp only
  have e1 := tcp_latest s rs
  generalize s.updateLatestDeliverySignals rs = s1 at e1
  have e2 := (tcp_congestion s1 rs).trans e1
  generalize s1.updateCongestionSignals rs = s2 at e2
  have e3 : (s2.updateAckAggregation rs now).tcp = s.tcp := e2
  generalize s2.updateAckAggregation rs now = s3 at e3
  have e4 := (tcp_fullBw s3 rs).trans e3
  generalize s3.checkFullBwReached rs = s4 at e4
  have e5 := (tcp_startup s4 rs).trans e4
  generalize s4.checkStartupDone rs = s5 at e5
  have e6 := (tcp_drain s5 now).trans e5
  generalize s5.checkDrainDone now = s6 at e6
  have e7 := (tcp_cycle s6 rs now found).trans e6
  generalize s6.updateProbeBwCyclePhase rs found now = s7 at e7
  have e8 := (tcp_minRtt s7 rs now).trans e7
  generalize s7.updateMinRtt rs now = s8 at e8
  have p := Poured.eq_left e8 (poured_probeRtt s8 rs now)
  generalize s8.checkProbeRtt rs now = s9 at p
  refine p.trans (.of_eq ?_)
  show (s9.advanceLatestDeliverySignals rs).tcp = s9.tcp
  unfold BbrSpec.Sender.advanceLatestDeliverySignals
  split <;> rfl

/-- The pacing rate, the quantum and the window. -/
theorem poured_window : Poured s (((s.setPacingRateWithGain s.model.phase.pacingGain).setSendQuantum).updateCwnd rs) := by
  have p4 := (idle_rate s s.model.phase.pacingGain).1
  generalize s.setPacingRateWithGain s.model.phase.pacingGain = s4 at p4
  have p5 : Poured s s4.setSendQuantum := p4.trans (.of_eq rfl)
  generalize s4.setSendQuantum = s5 at p5
  refine p5.trans ?_
  unfold BbrSpec.Sender.updateCwnd
  dsimp only
  generalize (if s5.model.phase = .probeRtt then _ else _) = w
  have p6 := Poured.setCwnd s5 w
  generalize s5.setCwnd w = s6 at p6
  unfold BbrSpec.Sender.boundCwndForModel
  dsimp only
  exact p6.trans (.setCwnd _ _)

/-- **`UpdateOnACK` changes only the window of the TCP sender.** -/
theorem poured_updateOnAck : Poured s (s.updateOnAck rs found now) := by
  unfold BbrSpec.Sender.updateOnAck
  have e1 : (s.generateRateSample rs).1.tcp = s.tcp := by
    unfold BbrSpec.Sender.generateRateSample
    dsimp only
    split <;> split <;> (try split) <;> rfl
  generalize s.generateRateSample rs = q at e1
  obtain ⟨s1, rs1⟩ := q
  dsimp only at e1 ⊢
  have p2 := Poured.eq_left e1 (poured_model s1 rs1 now found)
  generalize s1.updateModelAndState rs1 found now = s2 at p2
  refine (p2.trans (.of_eq ?_)).trans (poured_window _ rs1)
  split
  · split <;> rfl
  · rfl

end BbrProof
