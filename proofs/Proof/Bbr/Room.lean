import Proof.Bbr.Spec

/-!
# The numbers of a flow stay in their words

`Room n p a s` bounds each number that a step adds to or multiplies. `n` is a budget: every counter and every volume is at most
`n`, and a step raises `n` by what it can add. `p` is what an ACK has delivered and the growth of `inflight_longterm` has not counted yet, and `a` what the
measurement of the aggregation has not counted yet. Each step keeps `Room`, so the premises of the refinements hold along a run as long as the budget does.
-/

namespace BbrProof

open BbrSpec BbrSpec.Sender

set_option allowUnsafeReducibility true in
attribute [local reducible] BbrSpec.Sender.smss BbrSpec.Sender.cwnd

/-- The last time of a run: `2^52` ns, 52 days. -/
@[irreducible] def lastTime : ℕ := 4503599627370496

/-- The highest rate: `2^40` bytes per second, 8.8 Tbit/s. -/
@[irreducible] def topRate : ℕ := 1099511627776

/-- The largest budget: `2^57`. -/
@[irreducible] def topBudget : ℕ := 144115188075855872

/-- No product of a rate and an RTT is above this volume, and no `P.tx_in_flight` is. -/
@[irreducible] def topVolume : ℕ := 5000000000000000000

structure Room (n p a : ℕ) (s : Sender) : Prop where
  least : 1 ≤ s.smss
  most : s.smss ≤ 16777216
  floor : 10 * s.smss ≤ n
  start : 14600 ≤ n
  cwnd : s.cwnd ≤ n
  delivered : s.conn.delivered ≤ n
  lost : s.conn.lost ≤ n
  inflight : s.conn.inflight ≤ n
  quantum : s.conn.sendQuantum ≤ 33554432
  priorCwnd : s.model.priorCwnd ≤ n
  roundCount : s.model.roundCount ≤ n
  drainStart : s.model.drainStartRound ≤ n
  roundsSince : s.model.roundsSinceProbeUp ≤ n
  lossEvents : s.model.lossEventsInRound ≤ n
  picks : s.model.picks ≤ n
  minRttStamp : s.model.minRttStamp ≤ lastTime
  cycleStamp : s.model.cycleStamp ≤ lastTime
  probeWait : s.model.bwProbeWait ≤ 3000000000
  maxBw : s.model.maxBw ≤ topRate
  bwPrevious : s.model.bwPrevious ≤ topRate
  bwCurrent : s.model.bwCurrent ≤ topRate
  bwLatest : s.model.bwLatest ≤ topRate
  bw : s.model.bw ≤ topRate
  bwShortterm : s.model.bwShortterm = inf ∨ s.model.bwShortterm ≤ topRate
  fullBw : s.model.fullBw ≤ topRate
  minRtt : s.model.minRtt = inf ∨ s.model.minRtt ≤ lastTime
  acked : s.model.bwProbeUpAcked + p ≤ s.conn.delivered
  longterm : s.model.inflightLongterm = inf ∨
    s.model.inflightLongterm + s.model.bwProbeUpAcked + p ≤ topVolume + s.conn.delivered
  shortterm : s.model.inflightShortterm = inf ∨ s.model.inflightShortterm ≤ n
  inflightLatest : s.model.inflightLatest ≤ n
  aggregated : s.model.extraAckedDelivered + a ≤ s.conn.delivered
  extraAcked : s.model.extraAcked ≤ n
  slope : s.smss ≤ s.model.probeUpAckedPerInc
  slopeRounds : s.model.bwProbeUpRounds ≤ 30
  count : s.model.fullBwNow = true ∨ s.model.fullBwCount ≤ 2

/-- What the sample of an ACK may be. -/
structure SampleRoom (n p : ℕ) (rs : Sample) : Prop where
  newly : rs.newlyAcked = p
  rate : rs.rate ≤ topRate
  delivered : rs.delivered ≤ n
  lost : rs.lost ≤ n
  inFlight : rs.txInFlight ≤ 1152921504606846976
  rtt : ∀ r, rs.rtt = some r → r ≤ lastTime

variable {n m p p' a a' : ℕ} {s : Sender} {rs : Sample}

/-- The bounds of a state that is written out: each is that of the state before, or a hypothesis. The transparency is low,
because the unifier would compute with the large numbers. -/
macro "fields" : tactic => `(tactic| (constructor <;> (try dsimp only) <;> with_reducible first | assumption | omega))

macro "fields_or " t:term : tactic => `(tactic| (constructor <;> (try dsimp only) <;> with_reducible first | assumption | exact $t))

theorem Room.mono (h : Room n p a s) (le : n ≤ m) : Room m p a s := by
  have shortterm := h.shortterm.imp id (Nat.le_trans · le)
  cases h
  constructor <;> first | with_reducible assumption | with_reducible exact Nat.le_trans (by assumption) le

/-- What was counted can be forgotten. -/
theorem Room.counted (h : Room n p a s) (le : p' ≤ p) (le' : a' ≤ a) : Room n p' a' s := by
  have acked := h.acked
  have aggregated := h.aggregated
  have longterm := h.longterm
  cases h
  fields

theorem SampleRoom.mono (h : SampleRoom n p rs) (le : n ≤ m) : SampleRoom m p rs := by
  cases h
  fields

/-! ## The volumes -/

theorem bdpOf_le (h : Room n p a s) {bw : ℕ} (hbw : bw ≤ topRate) : s.bdpOf bw ≤ 4951760157141521100 := by
  unfold bdpOf
  split
  · omega
  · rename_i known
    have rtt : s.model.minRtt ≤ lastTime := h.minRtt.resolve_left known
    have : bw * s.model.minRtt ≤ topRate * lastTime := Nat.mul_le_mul hbw rtt
    unfold divUp second
    unfold topRate lastTime at this
    omega

theorem initialCwnd_le (h : Room n p a s) : s.initialCwnd ≤ n := by
  have := h.floor
  unfold initialCwnd
  omega

theorem bdpMultiple_le (h : Room n p a s) (hn : n ≤ topBudget) {bw gain : ℕ} (hbw : bw ≤ topRate) (hg : gain ≤ 225) :
    s.bdpMultiple bw gain ≤ 11141460353568422475 := by
  have small := initialCwnd_le h
  have bdp := bdpOf_le h hbw
  unfold topBudget at hn
  unfold bdpMultiple
  split
  · omega
  · have : gain * s.bdpOf bw ≤ 225 * 4951760157141521100 := Nat.mul_le_mul hg bdp
    omega

theorem quantizationBudget_le (h : Room n p a s) (cap : ℕ) :
    s.quantizationBudget cap ≤ max cap 100663296 + 33554432 := by
  have := h.quantum
  have := h.most
  unfold quantizationBudget minPipeCwnd
  split <;> omega

theorem targetInflight_le (h : Room n p a s) : s.targetInflight ≤ n := Nat.le_trans (Nat.min_le_right _ _) h.cwnd

/-! ## The steps -/

theorem setCwnd_eq (s : Sender) (w : ℕ) : ∃ t, s.setCwnd w = { s with tcp := t } ∧ t.smss = s.tcp.smss ∧
    (t.control.window = w ∨ t.control.window = s.tcp.control.window) := by
  unfold setCwnd withReno
  split
  · rename_i r eq
    refine ⟨_, rfl, ?_, .inl rfl⟩
    unfold SackSpec.Sender.smss
    rw [eq]
    rfl
  · exact ⟨s.tcp, rfl, rfl, .inr rfl⟩

theorem room_setCwnd (h : Room n p a s) {w : ℕ} (hw : w ≤ n) : Room n p a (s.setCwnd w) := by
  obtain ⟨t, eq, same, window⟩ := setCwnd_eq s w
  have least : 1 ≤ t.smss := by rw [same]; exact h.least
  have most : t.smss ≤ 16777216 := by rw [same]; exact h.most
  have floor : 10 * t.smss ≤ n := by rw [same]; exact h.floor
  have slope : t.smss ≤ s.model.probeUpAckedPerInc := by rw [same]; exact h.slope
  have cwnd : t.control.window ≤ n := by
    rcases window with e | e <;> rw [e]
    · exact hw
    · exact h.cwnd
  rw [eq]
  cases h
  fields

theorem room_markAppLimited (h : Room n p a s) : Room n p a s.markAppLimited := by
  cases h; unfold markAppLimited; fields_or Nat.zero_le _

theorem room_checkAppLimited (h : Room n p a s) : Room n p a s.checkAppLimited := by
  unfold checkAppLimited; split
  · exact room_markAppLimited h
  · exact h

theorem room_saveCwnd (h : Room n p a s) : Room n p a s.saveCwnd := by
  have : (if !s.inLossRecovery && s.model.phase ≠ .probeRtt then s.cwnd else max s.model.priorCwnd s.cwnd) ≤ n := by
    have := h.cwnd
    have := h.priorCwnd
    split <;> omega
  cases h; unfold saveCwnd; fields

theorem room_restoreCwnd (h : Room n p a s) : Room n p a s.restoreCwnd :=
  room_setCwnd h (Nat.max_le.mpr ⟨h.cwnd, h.priorCwnd⟩)

theorem room_startRound (h : Room n p a s) : Room n p a s.startRound := by
  cases h; unfold startRound; fields

theorem room_resetFullBw (h : Room n p a s) {baseline : ℕ} (hb : baseline ≤ topRate) : Room n p a (s.resetFullBw baseline) := by
  cases h; unfold resetFullBw
  fields_or .inr (Nat.zero_le 2)

theorem room_resetCongestionSignals (h : Room n p a s) : Room n p a s.resetCongestionSignals := by
  cases h; unfold resetCongestionSignals; fields_or Nat.zero_le _

theorem room_resetShortTermModel (h : Room n p a s) : Room n p a s.resetShortTermModel := by
  cases h; unfold resetShortTermModel; fields_or .inl rfl

theorem room_draw (h : Room n p a s) {rounds wait : ℕ} (hr : rounds < 2) (hw : wait < 1000000000) :
    Room (n + 1) p a { s with model.roundsSinceProbeUp := rounds, model.bwProbeWait := 2 * 1000000000 + wait,
                              model.picks := s.model.picks + 1 } := by
  have start := h.start
  have picks : s.model.picks + 1 ≤ n + 1 := Nat.succ_le_succ h.picks
  have rounds : rounds ≤ n + 1 := by omega
  have wait : 2 * 1000000000 + wait ≤ 3000000000 := by omega
  have h := h.mono (Nat.le_succ n)
  cases h; fields

theorem room_pickProbeWait (h : Room n p a s) : Room (n + 1) p a s.pickProbeWait :=
  room_draw h (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by unfold second; omega))

theorem room_startDown (h : Room n p a s) {now : ℕ} (hnow : now ≤ lastTime) : Room (n + 1) p a (s.startDown now) := by
  have big : s.resetCongestionSignals.smss ≤ inf := Nat.le_trans h.most (by unfold inf; omega)
  have h := room_resetCongestionSignals h
  have h : Room n p a { s.resetCongestionSignals with model.probeUpAckedPerInc := inf } := by
    cases h; fields
  have h := room_pickProbeWait h
  unfold startDown startRound
  cases h; fields

theorem room_startCruise (h : Room n p a s) : Room n p a s.startCruise := by
  cases h; unfold startCruise; fields

theorem room_startRefill (h : Room n p a s) : Room n p a s.startRefill := by
  have h := room_resetShortTermModel h
  have acked : 0 + p ≤ s.conn.delivered := by have := h.acked; exact Nat.le_trans (Nat.add_le_add_right (Nat.zero_le _) p) this
  have longterm : s.model.inflightLongterm = inf ∨ s.model.inflightLongterm + 0 + p ≤ topVolume + s.conn.delivered :=
    h.longterm.imp id fun le => Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) p) le
  have zero : 0 ≤ 30 := Nat.zero_le _
  unfold startRefill startRound
  cases h; fields

theorem room_raiseSlope (h : Room n p a s) : Room n p a s.raiseSlope := by
  have slope : s.smss ≤ max (s.cwnd / 2 ^ s.model.bwProbeUpRounds) s.smss := Nat.le_max_right _ _
  have rounds : min (s.model.bwProbeUpRounds + 1) 30 ≤ 30 := Nat.min_le_right _ _
  cases h; unfold raiseSlope; fields

theorem room_startUp (h : Room n p a s) (hr : rs.rate ≤ topRate) : Room n p a (s.startUp rs) := by
  have h := room_resetFullBw (room_startRound h) hr
  refine room_raiseSlope (s := { s.startRound.resetFullBw rs.rate with model.phase := .up }) ?_
  cases h; fields

theorem room_enterDrain (h : Room n p a s) : Room n p a s.enterDrain := by
  have := h.roundCount
  cases h; unfold enterDrain; fields

/-! ### The rate sample and the losses -/

theorem isInflightTooHigh_iff (lost tx : ℕ) : isInflightTooHigh lost tx = decide (tx / 50 < lost) := by
  unfold isInflightTooHigh
  exact decide_eq_decide.mpr (by omega)

theorem room_generateRateSample (h : Room n p a s) : Room n p a (s.generateRateSample rs).1 := by
  have h' : Room n p a (if s.conn.appLimited ≠ 0 ∧ s.conn.delivered > s.conn.appLimited then
      { s with conn.appLimited := 0 } else s) := by
    split
    · cases h; fields
    · exact h
  unfold generateRateSample
  extract_lets s1 rs1
  split
  · exact h'
  · split <;> exact h'

theorem room_handleInflightTooHigh (h : Room n p a s) (hn : n ≤ topBudget) {tx now : ℕ} (limited : Bool)
    (htx : tx ≤ topVolume) (hnow : now ≤ lastTime) : Room (n + 1) p a (s.handleInflightTooHigh tx limited now) := by
  let s1 : Sender := { s with model.prevProbeTooHigh := true, model.checkProbeLoss := false }
  let s2 : Sender := if limited then s1 else { s1 with model.inflightLongterm := max tx (7 * s1.targetInflight / 10) }
  have h1 : Room n p a s1 := by cases h; fields
  have h2 : Room n p a s2 := by
    unfold s2
    split
    · exact h1
    · have target := targetInflight_le h1
      have acked := h1.acked
      have long : max tx (7 * s1.targetInflight / 10) + s1.model.bwProbeUpAcked + p ≤ topVolume + s1.conn.delivered := by
        unfold topBudget at hn; unfold topVolume at htx ⊢; omega
      have long := Or.inr (a := max tx (7 * s1.targetInflight / 10) = inf) long
      cases h1; fields
  change Room (n + 1) p a (if s2.model.phase = .up then s2.startDown now else s2)
  split
  · exact room_startDown h2 hnow
  · exact h2.mono (Nat.le_succ n)

theorem room_noteLoss (h : Room n p a s) : Room (n + 1) p a s.noteLoss := by
  have h1 : Room n p a (if s.model.isLossInRound then s
      else saveCwnd { s with model.lossRoundDelivered := s.conn.delivered }) := by
    split
    · exact h
    · apply room_saveCwnd
      cases h; fields
  have events := Nat.succ_le_succ h1.lossEvents
  have h1 := h1.mono (Nat.le_succ n)
  unfold noteLoss
  cases h1; fields

theorem inflightAtLoss_le {tx lost size : ℕ} (htx : tx ≤ 1152921504606846976) : inflightAtLoss tx lost size ≤ topVolume := by
  unfold inflightAtLoss topVolume; omega

theorem room_handleLostPacket (h : Room n p a s) {q : Packet} (hn : n + q.size + 1 ≤ topBudget) {now : ℕ}
    (htx : q.txInFlight ≤ 1152921504606846976) (hnow : now ≤ lastTime) :
    Room (n + q.size + 2) p a (s.handleLostPacket now q) := by
  have h1 : Room (n + q.size) p a { s with conn.lost := s.conn.lost + q.size, conn.inflight := s.conn.inflight - q.size } := by
    have lost := Nat.add_le_add_right h.lost q.size
    have inflight : s.conn.inflight - q.size ≤ n + q.size := by have := h.inflight; omega
    have h := h.mono (Nat.le_add_right n q.size)
    cases h; fields
  have h2 := room_noteLoss h1
  unfold handleLostPacket
  dsimp only
  split
  · exact h2.mono (Nat.le_succ _)
  · split
    · exact room_handleInflightTooHigh h2 hn _ (inflightAtLoss_le htx) hnow
    · exact h2.mono (Nat.le_succ _)

end BbrProof
