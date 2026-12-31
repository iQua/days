import Proof.Bbr.Joined
import Proof.Bbr.Act
import Proof.Bbr.Send
import Proof.Bbr.Choice

/-!
# Only a departure moves the clock of the pacer

`C.next_send` changes when a packet leaves, and never else. So the time of a departure that waits stays what it is while ACKs come
(`ack_due`, `timeout_due`), and after a step the next departure is later than the step (`finish_later`).
-/

namespace BbrProof

open BbrSpec (Sender Sample divUp)

/-- The clock of the pacer is the same. -/
def Unpaced (s s' : Sender) : Prop := s'.conn.nextSend = s.conn.nextSend

theorem Unpaced.of_eq {s s' : Sender} (h : s'.conn.nextSend = s.conn.nextSend) : Unpaced s s' := h

theorem Unpaced.trans {s s' s'' : Sender} (a : Unpaced s s') (c : Unpaced s' s'') : Unpaced s s'' := Eq.trans c a

variable (s : Sender) (rs : Sample) (now found : ℕ)

theorem clock_latest : (s.updateLatestDeliverySignals rs).conn.nextSend = s.conn.nextSend := by
  unfold BbrSpec.Sender.updateLatestDeliverySignals; dsimp only; split <;> rfl

theorem clock_maxBw : (s.updateMaxBw rs).conn.nextSend = s.conn.nextSend := by
  have round : (s.updateRound rs).conn.nextSend = s.conn.nextSend := by unfold BbrSpec.Sender.updateRound; split <;> rfl
  unfold BbrSpec.Sender.updateMaxBw; dsimp only; split <;> exact round

theorem clock_congestion : (s.updateCongestionSignals rs).conn.nextSend = s.conn.nextSend := by
  have lower : ∀ s : Sender, s.adaptLowerBounds.conn.nextSend = s.conn.nextSend := by intro s; unfold BbrSpec.Sender.adaptLowerBounds; split <;> rfl
  unfold BbrSpec.Sender.updateCongestionSignals; dsimp only
  split
  · exact (lower _).trans (clock_maxBw s rs)
  · exact clock_maxBw s rs

theorem clock_fullBw : (s.checkFullBwReached rs).conn.nextSend = s.conn.nextSend := by
  unfold BbrSpec.Sender.checkFullBwReached
  split
  · rfl
  · split <;> rfl

theorem clock_startup : (s.checkStartupDone rs).conn.nextSend = s.conn.nextSend := by
  have high : (s.checkStartupHighLoss rs).conn.nextSend = s.conn.nextSend := by
    unfold BbrSpec.Sender.checkStartupHighLoss
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  unfold BbrSpec.Sender.checkStartupDone; dsimp only
  split <;> exact high

theorem clock_down : (s.startDown now).conn.nextSend = s.conn.nextSend := rfl

theorem clock_refill : s.startRefill.conn.nextSend = s.conn.nextSend := rfl

theorem clock_cruise : s.startCruise.conn.nextSend = s.conn.nextSend := rfl

theorem clock_up (loss : Bool) : (BbrSpec.Sender.startUp { s with model.checkProbeLoss := loss } rs).conn.nextSend = s.conn.nextSend := rfl

theorem clock_drain : (s.checkDrainDone now).conn.nextSend = s.conn.nextSend := by
  unfold BbrSpec.Sender.checkDrainDone
  split
  · exact clock_down s now
  · rfl

theorem clock_adapt : (s.adaptLongTermModel rs).1.conn.nextSend = s.conn.nextSend := by
  have upward : ∀ s : Sender, (s.probeInflightLongtermUpward rs).conn.nextSend = s.conn.nextSend := by
    intro s; unfold BbrSpec.Sender.probeInflightLongtermUpward
    split
    · rfl
    · dsimp only; split <;> rfl
  unfold BbrSpec.Sender.adaptLongTermModel
  dsimp only
  generalize h1 : (if s.model.isBwProbeStopping ∧ s.model.roundStart then
    { s with model.checkProbeLoss := false, model.isBwProbeStopping := false } else s : Sender) = s1
  have e1 : s1.conn.nextSend = s.conn.nextSend := by rw [← h1]; split <;> rfl
  generalize h2 : (if (s.model.isBwProbeStopping ∧ s.model.roundStart) ∧ s1.model.phase.inProbeBw ∧ !rs.appLimited then s1.advanceMaxBwFilter else s1 : Sender) = s2
  have e2 : s2.conn.nextSend = s.conn.nextSend := by rw [← h2, ← e1]; split <;> rfl
  split
  · exact e2
  · split
    · exact e2
    · split
      · exact (upward _).trans e2
      · exact e2

theorem clock_cycle : (s.updateProbeBwCyclePhase rs found now).conn.nextSend = s.conn.nextSend := by
  unfold BbrSpec.Sender.updateProbeBwCyclePhase
  split
  · rfl
  have e := clock_adapt s rs
  generalize s.adaptLongTermModel rs = q at e
  obtain ⟨s1, decided⟩ := q
  dsimp only at e ⊢
  split
  · exact e
  split
  · split
    · exact (clock_refill _).trans e
    · split
      · exact (clock_cruise _).trans e
      · exact e
  · split
    · exact (clock_refill _).trans e
    · exact e
  · split
    · exact (clock_up _ rs _).trans e
    · exact e
  · have go : (s1.isTimeToGoDown rs found).1.conn.nextSend = s1.conn.nextSend := by
      unfold BbrSpec.Sender.isTimeToGoDown
      split
      · rfl
      · split <;> rfl
    generalize s1.isTimeToGoDown rs found = q at go
    obtain ⟨s2, go'⟩ := q
    dsimp only at go ⊢
    split
    · exact (clock_down _ now).trans (go.trans e)
    · exact go.trans e
  · exact e

theorem clock_oldMinRtt (expired : Bool) (w : ℕ) : (if expired then { s with model.probeRttCwnd := w } else s : Sender).conn.nextSend = s.conn.nextSend := by
  split <;> rfl

theorem clock_newMinRtt (expired : Bool) (rtt : Option ℕ) : (match rtt with
    | some r => if r < s.model.minRtt ∨ expired then { s with model.minRtt := r, model.minRttStamp := now } else s
    | none => s : Sender).conn.nextSend = s.conn.nextSend := by
  split
  · split <;> rfl
  · rfl

theorem clock_minRtt : (s.updateMinRtt rs now).conn.nextSend = s.conn.nextSend := by
  unfold BbrSpec.Sender.updateMinRtt
  generalize decide (now > s.model.minRttStamp + BbrSpec.minRttFilterLen) = expired
  exact (clock_newMinRtt _ now expired rs.rtt).trans
    ((clock_oldMinRtt _ expired _).trans (show ({ s with model.minRttExpired := expired } : Sender).conn.nextSend = s.conn.nextSend from rfl))

variable {s} in
theorem Unpaced.eq_left {s1 s2 : Sender} (h : s1.conn.nextSend = s.conn.nextSend) (p : Unpaced s1 s2) : Unpaced s s2 := (Unpaced.of_eq h).trans p

theorem unpaced_probeRtt : Unpaced s (s.checkProbeRtt rs now) := by
  have handle : ∀ s : Sender, Unpaced s (s.handleProbeRtt now) := by
    intro s
    unfold BbrSpec.Sender.handleProbeRtt
    have e : s.markAppLimited.conn.nextSend = s.conn.nextSend := rfl
    dsimp only
    generalize s.markAppLimited = s1 at e
    split
    · split <;> exact .of_eq e
    · generalize h2 : (if s1.model.roundStart then { s1 with model.probeRttRoundDone := true } else s1 : Sender) = s2
      have e2 : s2.conn.nextSend = s.conn.nextSend := by rw [← h2, ← e]; split <;> rfl
      split
      · exact .eq_left e2 (idle_done s2 now).2.1
      · exact .of_eq e2
  unfold BbrSpec.Sender.checkProbeRtt
  dsimp only
  generalize h1 : (if s.model.phase ≠ .probeRtt ∧ s.model.minRttExpired ∧ !s.model.idleRestart then
    ({ s.saveCwnd with model.phase := .probeRtt, model.probeRttDoneStamp := none, model.isBwProbeStopping := true } : Sender).startRound else s) = s1
  have e1 : s1.conn.nextSend = s.conn.nextSend := by rw [← h1]; split <;> rfl
  generalize h2 : (if s1.model.phase = .probeRtt then s1.handleProbeRtt now else s1) = s2
  have p2 : Unpaced s1 s2 := by
    rw [← h2]
    split
    · exact handle s1
    · exact .of_eq rfl
  have p : Unpaced s s2 := .eq_left e1 p2
  split
  · exact p.trans (.of_eq rfl)
  · exact p

theorem unpaced_model : Unpaced s (s.updateModelAndState rs found now) := by
  unfold BbrSpec.Sender.updateModelAndState
  dsimp only
  have e1 := clock_latest s rs
  generalize s.updateLatestDeliverySignals rs = s1 at e1
  have e2 := (clock_congestion s1 rs).trans e1
  generalize s1.updateCongestionSignals rs = s2 at e2
  have e3 : (s2.updateAckAggregation rs now).conn.nextSend = s.conn.nextSend := e2
  generalize s2.updateAckAggregation rs now = s3 at e3
  have e4 := (clock_fullBw s3 rs).trans e3
  generalize s3.checkFullBwReached rs = s4 at e4
  have e5 := (clock_startup s4 rs).trans e4
  generalize s4.checkStartupDone rs = s5 at e5
  have e6 := (clock_drain s5 now).trans e5
  generalize s5.checkDrainDone now = s6 at e6
  have e7 := (clock_cycle s6 rs now found).trans e6
  generalize s6.updateProbeBwCyclePhase rs found now = s7 at e7
  have e8 := (clock_minRtt s7 rs now).trans e7
  generalize s7.updateMinRtt rs now = s8 at e8
  have p := Unpaced.eq_left e8 (unpaced_probeRtt s8 rs now)
  generalize s8.checkProbeRtt rs now = s9 at p
  refine p.trans (.of_eq ?_)
  show (s9.advanceLatestDeliverySignals rs).conn.nextSend = s9.conn.nextSend
  unfold BbrSpec.Sender.advanceLatestDeliverySignals
  split <;> rfl

/-- The pacing rate, the quantum and the window. -/
theorem unpaced_window : Unpaced s (((s.setPacingRateWithGain s.model.phase.pacingGain).setSendQuantum).updateCwnd rs) := by
  have p4 : Unpaced s _ := (idle_rate s s.model.phase.pacingGain).2.1
  generalize s.setPacingRateWithGain s.model.phase.pacingGain = s4 at p4
  have p5 : Unpaced s s4.setSendQuantum := p4.trans (.of_eq rfl)
  generalize s4.setSendQuantum = s5 at p5
  refine p5.trans ?_
  unfold BbrSpec.Sender.updateCwnd
  dsimp only
  generalize (if s5.model.phase = .probeRtt then _ else _) = w
  have p6 : Unpaced s5 _ := (idle_setCwnd s5 w).2.1
  generalize s5.setCwnd w = s6 at p6
  unfold BbrSpec.Sender.boundCwndForModel
  dsimp only
  exact Unpaced.trans p6 (idle_setCwnd _ _).2.1

/-- **`UpdateOnACK` does not move the clock of the pacer.** -/
theorem unpaced_updateOnAck : Unpaced s (s.updateOnAck rs found now) := by
  unfold BbrSpec.Sender.updateOnAck
  have e1 : (s.generateRateSample rs).1.conn.nextSend = s.conn.nextSend := by
    unfold BbrSpec.Sender.generateRateSample
    dsimp only
    split <;> split <;> (try split) <;> rfl
  generalize s.generateRateSample rs = q at e1
  obtain ⟨s1, rs1⟩ := q
  dsimp only at e1 ⊢
  have p2 := Unpaced.eq_left e1 (unpaced_model s1 rs1 now found)
  generalize s1.updateModelAndState rs1 found now = s2 at p2
  refine (p2.trans (.of_eq ?_)).trans (unpaced_window _ rs1)
  split
  · split <;> rfl
  · rfl

/-! ## Losses, and the parts of an ACK and of a timeout -/

theorem unpaced_reno (f : TcpSpec.Reno → TcpSpec.Reno) : Unpaced s (s.withReno f) := by
  unfold BbrSpec.Sender.withReno Unpaced; split <;> rfl

theorem unpaced_save : Unpaced s s.saveCwnd := by
  unfold BbrSpec.Sender.saveCwnd Unpaced; first | rfl | (split <;> rfl)

theorem unpaced_restore : Unpaced s s.restoreCwnd := (idle_setCwnd s _).2.1

theorem unpaced_limited : Unpaced s s.checkAppLimited := by
  unfold BbrSpec.Sender.checkAppLimited Unpaced; split <;> rfl

theorem unpaced_noteLoss : Unpaced s s.noteLoss := by
  unfold BbrSpec.Sender.noteLoss
  dsimp only
  split
  · rfl
  · exact unpaced_save { s with model.lossRoundDelivered := s.conn.delivered }

theorem unpaced_high (tx : ℕ) (limited : Bool) : Unpaced s (s.handleInflightTooHigh tx limited now) := by
  unfold BbrSpec.Sender.handleInflightTooHigh
  dsimp only
  generalize h : (if limited = true then _ else _ : Sender) = s1
  have e : Unpaced s s1 := by rw [← h]; split <;> rfl
  split
  · exact e.trans (idle_down _ now).2.1
  · exact e

theorem unpaced_lost (p : BbrSpec.Packet) : Unpaced s (BbrSpec.Sender.handleLostPacket now s p) := by
  unfold BbrSpec.Sender.handleLostPacket
  dsimp only
  have e := unpaced_noteLoss { s with conn.lost := s.conn.lost + p.size, conn.inflight := s.conn.inflight - p.size }
  generalize BbrSpec.Sender.noteLoss _ = s1 at e ⊢
  have e : Unpaced s s1 := e
  split
  · exact e
  · split
    · exact e.trans (unpaced_high _ _ _ _)
    · exact e

theorem unpaced_markLost (q : BbrSpec.Packet → Bool) : Unpaced s (s.markLost q now) := by
  unfold BbrSpec.Sender.markLost
  dsimp only
  have go : ∀ (l : List BbrSpec.Packet) (u : Sender), Unpaced u (l.foldl (BbrSpec.Sender.handleLostPacket now) u) := by
    intro l
    induction l with
    | nil => intro u; rfl
    | cons p l ih => intro u; exact (unpaced_lost u now p).trans (ih _)
  generalize s.packets.filter _ = l
  exact go l _

theorem unpaced_heard (ack : SackSpec.Ack) : Unpaced s (heard s ack now).1 := by
  have one : ∀ (c : BbrSpec.Conn) (rs : Sample) (p : BbrSpec.Packet), (BbrSpec.Sender.updateRateSample c rs now p).1.nextSend = c.nextSend := by
    intro c rs p
    unfold BbrSpec.Sender.updateRateSample
    dsimp only
    split <;> rfl
  have sample : ∀ (l : List BbrSpec.Packet) (c : BbrSpec.Conn) (rs : Sample),
      (l.foldl (fun (c, rs) p => BbrSpec.Sender.updateRateSample c rs now p) (c, rs)).1.nextSend = c.nextSend := by
    intro l
    induction l with
    | nil => intro c rs; rfl
    | cons p l ih =>
      intro c rs
      rw [List.foldl_cons]
      exact (ih _ _).trans (one c rs p)
  have e := unpaced_limited s
  unfold heard
  dsimp only
  generalize s.checkAppLimited = s1 at e
  exact Eq.trans (sample _ _ _) e

/-- **An ACK does not move the clock**, before `act`. -/
theorem ack_unpaced (ack : SackSpec.Ack) (rs : Sample) (found : ℕ) : Unpaced s ((judged s ack now).updateOnAck rs found now) := by
  refine Unpaced.trans ?_ (unpaced_updateOnAck _ rs now found)
  unfold judged
  dsimp only
  have e1 : Unpaced s (ended s (heard s ack now).1 ack) := by
    refine (unpaced_heard s now ack).trans ?_
    unfold ended
    split
    · exact (unpaced_reno _ _).trans (unpaced_restore _)
    · rfl
  refine (e1.trans (unpaced_markLost _ now (missing (ended s (heard s ack now).1 ack)))).trans ?_
  unfold entered
  split
  · unfold BbrSpec.Sender.enterRecovery
    dsimp only
    exact (unpaced_save _).trans (unpaced_reno _ _)
  · rfl

/-- **Nor does a timeout.** -/
theorem expired_unpaced : Unpaced s (expired s now) := by
  unfold expired
  dsimp only
  exact ((((unpaced_limited s).trans (unpaced_markLost _ now _)).trans (unpaced_save _)).trans (idle_setCwnd _ _).2.1).trans (unpaced_reno _ _)

/-! ## After a step -/

theorem due_congr {s s' : Sender} (h : Unpaced s s') : s'.due = s.due := by unfold BbrSpec.Sender.due; rw [h]

/-- Whether there is a segment does not depend on the resend timer. -/
theorem pick_timer (t : SackSpec.Sender) (now : ℕ) (restart : Bool) (out : List SackSpec.Segment) :
    (pick (t.setTimer now restart out)).isSome = (pick t).isSome := by
  unfold SackSpec.Sender.setTimer
  dsimp only
  generalize (if t.nxt ≤ t.una then none else _ : Option ℕ) = x
  have new : ({ t with timer := x } : SackSpec.Sender).sendNew.isSome = t.sendNew.isSome := by
    unfold SackSpec.Sender.sendNew; dsimp only; split <;> rfl
  unfold pick
  show Option.isSome (match t.mode with | .recovery => _ | .afterTimeout => _ | .ordinary => _) = _
  cases t.mode with
  | ordinary => exact new
  | afterTimeout =>
    dsimp only
    unfold SackSpec.Sender.nextHole
    show Option.isSome (match t.unsacked t.highRxt with | some h => _ | none => _) = _
    cases t.unsacked t.highRxt with
    | none => exact new
    | some h =>
      dsimp only
      split
      · rfl
      · exact new
  | recovery =>
    dsimp only
    rw [SackSpec.Sender.nextSeg_eq, SackSpec.Sender.nextSeg_eq]
    show Option.isSome (match t.candidate with | some h => _ | none => _) = _
    cases t.candidate with
    | some h =>
      dsimp only
      trans true
      · split
        · rfl
        · split <;> rfl
      · symm
        split
        · rfl
        · split <;> rfl
    | none =>
      dsimp only
      cases a : t.sendNew <;> cases c : SackSpec.Sender.sendNew { t with timer := x } <;> rw [a, c] at new
      · unfold SackSpec.Sender.rescueLast
        dsimp only
        split
        · rw [Option.isSome_map, Option.isSome_map]
        · rfl
      · cases new
      · cases new
      · rfl

theorem later_clock {now x k t : ℕ} (h : (now - 1) * t < x) (big : t ≤ k) : now * t < x + k := by
  cases now with
  | zero => rw [Nat.zero_mul]; omega
  | succ m =>
    rw [Nat.succ_mul]
    rw [Nat.succ_sub_one] at h
    omega

/-- The time of the next departure after `act` and the timer: as before, or later than `now` because a packet has left. -/
theorem act_due (restart : Bool) : ((s.finish now restart).1.due = s.due ∧ ∀ d, (s.finish now restart).1.departure = some d → now < d) ∨
    (s.due ≤ now ∧ now < (s.finish now restart).1.due) := by
  have timer : ∀ u : Sender, ∀ x, ({ u with tcp := u.tcp.setTimer now restart x } : Sender).due = u.due := fun _ _ => rfl
  have last : ∀ u : Sender, (filled u).due = u.due := by intro u; unfold filled; split <;> rfl
  by_cases c : s.next.isSome ∧ s.room = true ∧ s.due ≤ now
  · right
    refine ⟨c.2.2, ?_⟩
    obtain ⟨⟨t, g⟩, e⟩ := Option.isSome_iff_exists.mp c.1
    have act : s.act now = (filled (s.transmit t g now), [g]) := by
      unfold BbrSpec.Sender.act filled
      rw [e]
      dsimp only
      rw [ite_eq_left c.2]
    show now < BbrSpec.Sender.due { (s.act now).1 with tcp := (s.act now).1.tcp.setTimer now restart (s.act now).2 }
    rw [timer, act, last]
    have moved : (s.transmit t g now).conn.nextSend = (s.handleRestartFromIdle now).nextSendAfter g.size now := by
      rw [transmit_eq]
      unfold leave
      dsimp only
      split <;> rfl
    unfold BbrSpec.Sender.due
    rw [moved]
    refine (lt_divUp (by decide)).mpr ?_
    unfold BbrSpec.Sender.nextSendAfter
    have same : Unpaced s (s.handleRestartFromIdle now) := (idle_restart s now).2.1
    have due := due_congr same
    have big : BbrSpec.tick ≤ max BbrSpec.tick (divUp (g.size * BbrSpec.second * BbrSpec.tick) (s.handleRestartFromIdle now).conn.pacingRate) := le_max_left _ _
    have one : BbrSpec.tick = 1024 := rfl
    generalize max BbrSpec.tick (divUp (g.size * BbrSpec.second * BbrSpec.tick) (s.handleRestartFromIdle now).conn.pacingRate) = k at big ⊢
    split
    · omega
    · rename_i c'
      have eq : (s.handleRestartFromIdle now).due = now := by omega
      have : now - 1 < divUp (s.handleRestartFromIdle now).conn.nextSend BbrSpec.tick ∨ now = 0 := by
        have := eq
        unfold BbrSpec.Sender.due at this
        omega
      rcases this with h | h
      · exact later_clock ((lt_divUp (m := BbrSpec.tick) (by decide)).mp h) big
      · have k0 : 0 < k := by have := one; omega
        subst h
        exact lt_of_eq_of_lt (Nat.zero_mul _) (Nat.lt_of_lt_of_le k0 (Nat.le_add_left _ _))
  · left
    have act : s.act now = (filled s, []) := by
      unfold BbrSpec.Sender.act filled
      cases e : s.next with
      | none => rfl
      | some x =>
        dsimp only
        rw [ite_eq_right (fun h => c ⟨by rw [e]; rfl, h⟩)]
    have due : (s.finish now restart).1.due = s.due := by
      show BbrSpec.Sender.due { (s.act now).1 with tcp := (s.act now).1.tcp.setTimer now restart (s.act now).2 } = _
      rw [timer, act, last]
    refine ⟨due, ?_⟩
    intro d e
    unfold BbrSpec.Sender.departure at e
    split at e
    · rename_i h
      rw [due] at e
      injection e with e
      subst e
      by_contra no
      refine c ⟨?_, ?_, by omega⟩
      · have : (s.finish now restart).1.next.isSome = s.next.isSome := by
          show (BbrSpec.Sender.next { (s.act now).1 with tcp := (s.act now).1.tcp.setTimer now restart (s.act now).2 }).isSome = _
          rw [act]
          rw [next_eq, next_eq, Option.isSome_map, Option.isSome_map]
          have := pick_timer (s.act now).1.tcp now restart (s.act now).2
          rw [act] at this
          rw [(filled_same s).1] at this ⊢
          exact this
        rw [← this]; exact h.1
      · have : (s.finish now restart).1.room = s.room := by
          show BbrSpec.Sender.room { (s.act now).1 with tcp := (s.act now).1.tcp.setTimer now restart (s.act now).2 } = _
          rw [act]; unfold filled; split <;> rfl
        rw [← this]; exact h.2
    · cases e

end BbrProof
