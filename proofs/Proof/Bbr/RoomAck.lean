import Proof.Bbr.Room

/-!
# The numbers stay in their words: the steps of an ACK
-/

namespace BbrProof

open BbrSpec BbrSpec.Sender

set_option allowUnsafeReducibility true in
attribute [local reducible] BbrSpec.Sender.smss BbrSpec.Sender.cwnd

variable {n m p a : ℕ} {s : Sender} {rs : Sample}

theorem room_updateLatest (h : Room n p a s) (r : SampleRoom n p rs) : Room n p a (s.updateLatestDeliverySignals rs) := by
  have latest : max s.model.bwLatest rs.rate ≤ topRate := Nat.max_le.mpr ⟨h.bwLatest, r.rate⟩
  have volume : max s.model.inflightLatest rs.delivered ≤ n := Nat.max_le.mpr ⟨h.inflightLatest, r.delivered⟩
  cases h
  unfold updateLatestDeliverySignals
  dsimp only
  split <;> fields

theorem room_updateRound (h : Room n p a s) : Room (n + 1) p a (s.updateRound rs) := by
  have rounds := Nat.succ_le_succ h.roundCount
  have since := Nat.succ_le_succ h.roundsSince
  have h := h.mono (Nat.le_succ n)
  unfold updateRound startRound
  cases h
  split <;> fields

theorem room_updateMaxBw (h : Room n p a s) (r : SampleRoom n p rs) : Room (n + 1) p a (s.updateMaxBw rs) := by
  have h := room_updateRound (rs := rs) h
  unfold updateMaxBw
  dsimp only
  split
  · have current : max (s.updateRound rs).model.bwCurrent rs.rate ≤ topRate := Nat.max_le.mpr ⟨h.bwCurrent, r.rate⟩
    have most : max (s.updateRound rs).model.bwPrevious (max (s.updateRound rs).model.bwCurrent rs.rate) ≤ topRate :=
      Nat.max_le.mpr ⟨h.bwPrevious, current⟩
    cases h; fields
  · exact h

theorem room_adaptLowerBounds (h : Room n p a s) : Room n p a s.adaptLowerBounds := by
  have latest := h.bwLatest
  have volume := h.inflightLatest
  have most := h.maxBw
  have cwnd := h.cwnd
  have hb := h.bwShortterm
  have hv := h.shortterm
  unfold adaptLowerBounds
  split
  · exact h
  · have rate : max s.model.bwLatest
        (7 * (if s.model.bwShortterm = inf then s.model.maxBw else s.model.bwShortterm) / 10) ≤ topRate := by
      split <;> omega
    have vol : max s.model.inflightLatest
        (7 * (if s.model.inflightShortterm = inf then s.cwnd else s.model.inflightShortterm) / 10) ≤ n := by
      split <;> omega
    have rate := Or.inr (a := max s.model.bwLatest
        (7 * (if s.model.bwShortterm = inf then s.model.maxBw else s.model.bwShortterm) / 10) = inf) rate
    have vol := Or.inr (a := max s.model.inflightLatest
        (7 * (if s.model.inflightShortterm = inf then s.cwnd else s.model.inflightShortterm) / 10) = inf) vol
    cases h; fields

theorem room_updateCongestion (h : Room n p a s) (r : SampleRoom n p rs) : Room (n + 1) p a (s.updateCongestionSignals rs) := by
  have h := room_updateMaxBw h r
  unfold updateCongestionSignals
  dsimp only
  split
  · have h := room_adaptLowerBounds h
    cases h; fields
  · exact h

/-- Every value of the filter is at most the window at its time. -/
def FilterRoom (n : ℕ) (filter : List (ℕ × ℕ)) : Prop := ∀ e ∈ filter, e.2 ≤ n

theorem windowMax_mem {filter : List (ℕ × ℕ)} {time value len : ℕ} (h : FilterRoom n filter) (hv : value ≤ n) :
    FilterRoom n (windowMax filter time value len) := by
  have kept : ∀ e ∈ filter.filter (fun e => decide (time < e.1 + len)), e.2 ≤ n := fun e he => h e (List.mem_filter.mp he).1
  unfold windowMax
  split
  · rename_i t v rest eq
    rw [eq] at kept
    have first := kept (t, v) (by simp)
    split
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.max_le.mpr ⟨first, hv⟩
      · exact kept e (List.mem_cons_of_mem _ he)
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hv
      · exact kept e he
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact hv

theorem foldl_max_le {l : List (ℕ × ℕ)} (h : FilterRoom n l) : ∀ {first : ℕ}, first ≤ n → l.foldl (fun m e => max m e.2) first ≤ n := by
  induction l with
  | nil => intro first hf; exact hf
  | cons e l ih =>
    intro first hf
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (Nat.max_le.mpr ⟨hf, h e (by simp)⟩)

theorem room_updateAckAggregation (h : Room n p a s) (f : FilterRoom n s.model.extraAckedFilter) (newly : rs.newlyAcked = a)
    {now : ℕ} :
    Room n p 0 (s.updateAckAggregation rs now) ∧ FilterRoom n (s.updateAckAggregation rs now).model.extraAckedFilter := by
  unfold updateAckAggregation
  dsimp only
  set extra := min ((if s.model.extraAckedDelivered ≤ s.model.bw * (now - s.model.extraAckedStart) / second then 0
    else s.model.extraAckedDelivered) + rs.newlyAcked -
    if s.model.extraAckedDelivered ≤ s.model.bw * (now - s.model.extraAckedStart) / second then 0
    else s.model.bw * (now - s.model.extraAckedStart) / second) s.cwnd with hextra
  have small : extra ≤ n := Nat.le_trans (Nat.min_le_right _ _) h.cwnd
  have kept := windowMax_mem (time := s.model.roundCount) (len := if s.model.fullBwReached then extraAckedFilterLen else 1) f small
  have most := foldl_max_le kept (Nat.zero_le n)
  have aggregated : (if s.model.extraAckedDelivered ≤ s.model.bw * (now - s.model.extraAckedStart) / second then 0
      else s.model.extraAckedDelivered) + rs.newlyAcked + 0 ≤ s.conn.delivered := by
    have := h.aggregated
    split <;> omega
  refine ⟨?_, kept⟩
  cases h; fields

theorem room_checkFullBwReached (h : Room n p a s) (r : SampleRoom n p rs) : Room n p a (s.checkFullBwReached rs) := by
  unfold checkFullBwReached
  split
  · exact h
  · rename_i idle
    split
    · exact room_resetFullBw h r.rate
    · have count := h.count
      have count : decide (s.model.fullBwCount + 1 ≥ 3) = true ∨ s.model.fullBwCount + 1 ≤ 2 := by
        rw [decide_eq_true_iff]; omega
      cases h; fields

theorem room_fullBwReached (h : Room n p a s) (reached : Bool) : Room n p a { s with model.fullBwReached := reached } := by
  cases h; fields

theorem room_checkStartupDone (h : Room n p a s) (hn : n ≤ topBudget) : Room n p a (s.checkStartupDone rs) := by
  have h1 : Room n p a (s.checkStartupHighLoss rs) := by
    unfold checkStartupHighLoss
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · have bdp : s.bdp ≤ _ := bdpOf_le h h.bw
          have latest := h.inflightLatest
          have acked := h.acked
          have long : max s.bdp s.model.inflightLatest + s.model.bwProbeUpAcked + p ≤ topVolume + s.conn.delivered := by
            unfold topBudget at hn; unfold topVolume; omega
          have long := Or.inr (a := max s.bdp s.model.inflightLatest = inf) long
          cases h; fields
  unfold checkStartupDone
  dsimp only
  split
  · exact room_enterDrain h1
  · exact h1

theorem room_checkDrainDone (h : Room n p a s) {now : ℕ} (hnow : now ≤ lastTime) : Room (n + 1) p a (s.checkDrainDone now) := by
  unfold checkDrainDone
  split
  · exact room_startDown h hnow
  · exact h.mono (Nat.le_succ n)

theorem room_probeUpward (h : Room n p a s) (hn : n ≤ topBudget) (newly : rs.newlyAcked = p) : Room n 0 a (s.probeInflightLongtermUpward rs) := by
  unfold probeInflightLongtermUpward
  split
  · exact h.counted (Nat.zero_le p) (Nat.le_refl a)
  · dsimp only
    have acked := h.acked
    have longterm := h.longterm
    have slope := h.slope
    set total := s.model.bwProbeUpAcked + rs.newlyAcked with htotal
    have parts : total / s.model.probeUpAckedPerInc * s.model.probeUpAckedPerInc ≤ total := Nat.div_mul_le_self _ _
    have less : total / s.model.probeUpAckedPerInc * s.smss ≤ total / s.model.probeUpAckedPerInc * s.model.probeUpAckedPerInc :=
      Nat.mul_le_mul_left _ slope
    have acked' : total - total / s.model.probeUpAckedPerInc * s.model.probeUpAckedPerInc + 0 ≤ s.conn.delivered := by omega
    rename_i limited
    have h1 : Room n 0 a { s with
        model.bwProbeUpAcked := total - total / s.model.probeUpAckedPerInc * s.model.probeUpAckedPerInc
        model.inflightLongterm := s.model.inflightLongterm + total / s.model.probeUpAckedPerInc * s.smss } := by
      have longterm' : s.model.inflightLongterm + total / s.model.probeUpAckedPerInc * s.smss = inf ∨
          s.model.inflightLongterm + total / s.model.probeUpAckedPerInc * s.smss +
            (total - total / s.model.probeUpAckedPerInc * s.model.probeUpAckedPerInc) + 0 ≤ topVolume + s.conn.delivered := by
        have cwnd := h.cwnd
        have known : s.model.inflightLongterm ≠ inf := by
          intro eq
          apply limited
          right
          rw [eq]; unfold inf; unfold topBudget at hn; omega
        have longterm := longterm.resolve_left known
        right; omega
      cases h; fields
    split
    · exact room_raiseSlope h1
    · exact h1

theorem room_adaptLongTermModel (h : Room n p a s) (hn : n ≤ topBudget) (r : SampleRoom n p rs) :
    Room n 0 a (s.adaptLongTermModel rs).1 := by
  unfold adaptLongTermModel
  dsimp only
  set s1 := if s.model.isBwProbeStopping = true ∧ s.model.roundStart = true then
    { s with model.checkProbeLoss := false, model.isBwProbeStopping := false } else s with hs1
  have h1 : Room n p a s1 := by
    rw [hs1]
    split
    · cases h; fields
    · exact h
  set s2 := if (s.model.isBwProbeStopping = true ∧ s.model.roundStart = true) ∧ s1.model.phase.inProbeBw = true ∧
    (!rs.appLimited) = true then s1.advanceMaxBwFilter else s1 with hs2
  have h2 : Room n p a s2 := by
    rw [hs2]
    split
    · have zero : 0 ≤ topRate := Nat.zero_le _
      cases h1; unfold advanceMaxBwFilter; fields
    · exact h1
  split
  · exact (room_startRefill h2).counted (Nat.zero_le p) (Nat.le_refl a)
  · split
    · exact h2.counted (Nat.zero_le p) (Nat.le_refl a)
    · rename_i known
      have known : s2.model.inflightLongterm ≠ inf := fun eq => known (.inr eq)
      have longterm := h2.longterm.resolve_left known
      have acked := h2.acked
      have tx := r.inFlight
      have longterm : max s2.model.inflightLongterm rs.txInFlight + s2.model.bwProbeUpAcked + p ≤
          topVolume + s2.conn.delivered := by
        unfold topVolume at longterm ⊢; omega
      have longterm := Or.inr (a := max s2.model.inflightLongterm rs.txInFlight = inf) longterm
      have h3 : Room n p a { s2 with model.inflightLongterm := max s2.model.inflightLongterm rs.txInFlight } := by
        cases h2; fields
      split
      · exact room_probeUpward h3 hn r.newly
      · exact h3.counted (Nat.zero_le p) (Nat.le_refl a)

theorem room_isTimeToGoDown (h : Room n p a s) (hr : rs.rate ≤ topRate) (found : ℕ) :
    Room n p a (s.isTimeToGoDown rs found).1 := by
  unfold isTimeToGoDown
  split
  · cases h; fields
  · split
    · exact room_resetFullBw h hr
    · exact h

theorem room_updateProbeBwCyclePhase (h : Room n p a s) (hn : n ≤ topBudget) (r : SampleRoom n p rs) (found : ℕ) {now : ℕ}
    (hnow : now ≤ lastTime) : Room (n + 1) 0 a (s.updateProbeBwCyclePhase rs found now) := by
  unfold updateProbeBwCyclePhase
  split
  · exact (h.counted (Nat.zero_le p) (Nat.le_refl a)).mono (Nat.le_succ n)
  · have h1 := room_adaptLongTermModel h hn r
    have h1' := h1.mono (Nat.le_succ n)
    dsimp only
    split
    · exact h1'
    · split
      · split
        · exact room_startRefill h1'
        · split
          · exact room_startCruise h1'
          · exact h1'
      · split
        · exact room_startRefill h1'
        · exact h1'
      · split
        · refine room_startUp (s := { (s.adaptLongTermModel rs).1 with model.checkProbeLoss := true }) ?_ r.rate
          cases h1'; fields
        · exact h1'
      · have h2 := room_isTimeToGoDown h1 r.rate found
        split
        · refine room_startDown (s := { ((s.adaptLongTermModel rs).1.isTimeToGoDown rs found).1 with
            model.prevProbeTooHigh := false }) ?_ hnow
          cases h2; fields
        · exact h2.mono (Nat.le_succ n)
      · exact h1'

theorem room_expired (h : Room n p a s) (expired : Bool) : Room n p a { s with model.minRttExpired := expired } := by
  cases h; fields

theorem room_probeRttCwnd (h : Room n p a s) (cwnd : ℕ) : Room n p a { s with model.probeRttCwnd := cwnd } := by
  cases h; fields

theorem room_minRtt (h : Room n p a s) {rtt now : ℕ} (hr : rtt ≤ lastTime) (hnow : now ≤ lastTime) :
    Room n p a { s with model.minRtt := rtt, model.minRttStamp := now } := by
  have rtt := Or.inr (a := rtt = inf) hr
  cases h; fields

theorem room_newMinRtt (h : Room n p a s) {m' p' : ℕ} (r : SampleRoom m' p' rs) {now : ℕ} (hnow : now ≤ lastTime)
    (expired : Bool) : Room n p a (match rs.rtt with
      | some rtt => if rtt < s.model.minRtt ∨ expired then { s with model.minRtt := rtt, model.minRttStamp := now } else s
      | none => s) := by
  cases eq : rs.rtt with
  | none => exact h
  | some rtt =>
    dsimp only
    split
    · exact room_minRtt h (r.rtt _ eq) hnow
    · exact h

theorem room_oldMinRtt (h : Room n p a s) (expired : Bool) (cwnd : ℕ) :
    Room n p a (if expired then { s with model.probeRttCwnd := cwnd } else s) := by
  split
  · exact room_probeRttCwnd h _
  · exact h

theorem room_updateMinRtt (h : Room n p a s) {m' p' : ℕ} (r : SampleRoom m' p' rs) {now : ℕ} (hnow : now ≤ lastTime) :
    Room n p a (s.updateMinRtt rs now) := by
  unfold updateMinRtt
  generalize decide (now > s.model.minRttStamp + minRttFilterLen) = expired
  exact room_newMinRtt (room_oldMinRtt (room_expired h expired) expired _) r hnow expired

theorem room_exitProbeRtt (h : Room n p a s) {now : ℕ} (hnow : now ≤ lastTime) : Room (n + 1) p a (s.exitProbeRtt now) := by
  have h := room_resetShortTermModel h
  unfold exitProbeRtt
  dsimp only
  split
  · exact room_startCruise (room_startDown h hnow)
  · have h := h.mono (Nat.le_succ n)
    cases h; fields

theorem room_checkProbeRttDone (h : Room n p a s) {now : ℕ} (hnow : now ≤ lastTime) :
    Room (n + 1) p a (s.checkProbeRttDone now) := by
  unfold checkProbeRttDone
  split
  · split
    · refine room_exitProbeRtt (room_restoreCwnd ?_) hnow
      cases h; fields
    · exact h.mono (Nat.le_succ n)
  · exact h.mono (Nat.le_succ n)

theorem room_handleProbeRtt (h : Room n p a s) {now : ℕ} (hnow : now ≤ lastTime) : Room (n + 1) p a (s.handleProbeRtt now) := by
  have h := room_markAppLimited h
  have h' := h.mono (Nat.le_succ n)
  unfold handleProbeRtt
  dsimp only
  split
  · split
    · unfold startRound
      cases h'; fields
    · exact h'
  · set s1 := if s.markAppLimited.model.roundStart = true then { s.markAppLimited with model.probeRttRoundDone := true }
      else s.markAppLimited with hs1
    have h1 : Room n p a s1 := by
      rw [hs1]
      split
      · cases h; fields
      · exact h
    split
    · exact room_checkProbeRttDone h1 hnow
    · exact h1.mono (Nat.le_succ n)

theorem room_roundDone (h : Room n p a s) (done : Bool) : Room n p a { s with model.probeRttRoundDone := done } := by
  cases h; fields

theorem room_enterProbeRtt (h : Room n p a s) : Room n p a (startRound { s.saveCwnd with
    model.phase := .probeRtt, model.probeRttDoneStamp := none, model.isBwProbeStopping := true }) := by
  have h := room_saveCwnd h
  unfold startRound
  cases h; fields

theorem room_checkProbeRtt (h : Room n p a s) {now : ℕ} (hnow : now ≤ lastTime) : Room (n + 1) p a (s.checkProbeRtt rs now) := by
  unfold checkProbeRtt
  dsimp only
  set s1 := if s.model.phase ≠ .probeRtt ∧ s.model.minRttExpired = true ∧ (!s.model.idleRestart) = true then
      startRound { s.saveCwnd with model.phase := .probeRtt, model.probeRttDoneStamp := none, model.isBwProbeStopping := true }
    else s with hs1
  have h1 : Room n p a s1 := by
    rw [hs1]
    split
    · have h := room_saveCwnd h
      unfold startRound
      cases h; fields
    · exact h
  set s2 := if s1.model.phase = .probeRtt then s1.handleProbeRtt now else s1 with hs2
  have h2 : Room (n + 1) p a s2 := by
    rw [hs2]
    split
    · exact room_handleProbeRtt h1 hnow
    · exact h1.mono (Nat.le_succ n)
  split
  · cases h2; fields
  · exact h2

theorem room_advanceLatest (h : Room n p a s) {p' : ℕ} (r : SampleRoom n p' rs) :
    Room n p a (s.advanceLatestDeliverySignals rs) := by
  have rate := r.rate
  have volume := r.delivered
  unfold advanceLatestDeliverySignals
  split
  · have zero := Nat.zero_le n
    cases h; fields
  · exact h

theorem room_boundBw (h : Room n p a s) : Room n p a s.boundBwForModel := by
  have bw : min s.model.maxBw s.model.bwShortterm ≤ topRate := Nat.le_trans (Nat.min_le_left _ _) h.maxBw
  unfold boundBwForModel
  cases h; fields

/-! ## The control parameters -/

theorem room_initPacingRate (h : Room n p a s) (rtt : ℕ) : Room n p a (s.initPacingRate rtt) := by
  unfold initPacingRate; cases h; fields

theorem room_setPacingRate (h : Room n p a s) (gain : ℕ) : Room n p a (s.setPacingRateWithGain gain) := by
  unfold setPacingRateWithGain
  dsimp only
  split
  · cases h; fields
  · exact h

theorem room_setSendQuantum (h : Room n p a s) : Room n p a s.setSendQuantum := by
  have most := h.most
  have quantum : max (min (s.conn.pacingRate * milli / second) maxQuantum) (2 * s.smss) ≤ 33554432 := by
    unfold maxQuantum; omega
  unfold setSendQuantum
  cases h; fields

theorem room_updateCwnd (h : Room n p a s) {newly : ℕ} (hr : rs.newlyAcked = newly) : Room (n + newly) p a (s.updateCwnd rs) := by
  have floor := h.floor
  have cwnd := h.cwnd
  have h := h.mono (Nat.le_add_right n newly)
  unfold updateCwnd boundCwndForModel
  dsimp only
  refine room_setCwnd (room_setCwnd h ?_) ?_
  · unfold minPipeCwnd
    split <;> split <;> (try split) <;> omega
  · refine Nat.le_trans (Nat.min_le_left _ _) (room_setCwnd h ?_).cwnd
    unfold minPipeCwnd
    split <;> split <;> (try split) <;> omega

end BbrProof
