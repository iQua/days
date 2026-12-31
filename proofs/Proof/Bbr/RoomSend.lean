import Proof.Bbr.RoomAck

/-!
# The numbers stay in their words: losses, deliveries and sending
-/

namespace BbrProof

open BbrSpec BbrSpec.Sender

set_option allowUnsafeReducibility true in
attribute [local reducible] BbrSpec.Sender.smss BbrSpec.Sender.cwnd

variable {n p a : ℕ} {s : Sender} {rs : Sample}

theorem Room.packets (h : Room n p a s) (list : List Packet) : Room n p a { s with packets := list } := by
  cases h; fields

theorem room_tooHigh (h : Room n p a s) : Room n p a { s with model.prevProbeTooHigh := true, model.checkProbeLoss := false } := by
  cases h; fields

theorem room_lost (h : Room n p a s) (size : ℕ) :
    Room (n + size) p a { s with conn.lost := s.conn.lost + size, conn.inflight := s.conn.inflight - size } := by
  have lost := Nat.add_le_add_right h.lost size
  have inflight : s.conn.inflight - size ≤ n + size := by have := h.inflight; omega
  have h := h.mono (Nat.le_add_right n size)
  cases h; fields

/-- A packet of `size` octets is delivered, and what the ACK has delivered grows with it. -/
theorem room_delivered (h : Room n p a s) (size : ℕ) (c : Conn) (delivered : c.delivered = s.conn.delivered + size)
    (inflight : c.inflight ≤ s.conn.inflight) (lost : c.lost = s.conn.lost) (quantum : c.sendQuantum = s.conn.sendQuantum) :
    Room (n + size) (p + size) (a + size) { s with conn := c } := by
  have e1 : c.delivered ≤ n + size := by have := h.delivered; omega
  have e2 : c.inflight ≤ n + size := by have := h.inflight; omega
  have e3 : c.lost ≤ n + size := by have := h.lost; omega
  have e4 : c.sendQuantum ≤ 33554432 := by rw [quantum]; exact h.quantum
  have e5 : s.model.bwProbeUpAcked + (p + size) ≤ c.delivered := by have := h.acked; omega
  have e6 : s.model.extraAckedDelivered + (a + size) ≤ c.delivered := by have := h.aggregated; omega
  have e7 : s.model.inflightLongterm = inf ∨
      s.model.inflightLongterm + s.model.bwProbeUpAcked + (p + size) ≤ topVolume + c.delivered :=
    h.longterm.imp id fun _ => by omega
  have h := h.mono (Nat.le_add_right n size)
  cases h; fields

theorem room_minRttConn (h : Room n p a s) (rtt : ℕ) : Room n p a { s with conn.minRtt := rtt } := by
  cases h; fields

theorem room_setInflight (h : Room n p a s) (size : ℕ) (c : Conn) (delivered : c.delivered = s.conn.delivered)
    (inflight : c.inflight ≤ s.conn.inflight + size) (lost : c.lost = s.conn.lost) (quantum : c.sendQuantum = s.conn.sendQuantum) :
    Room (n + size) p a { s with conn := c } := by
  have e2 : c.inflight ≤ n + size := by have := h.inflight; omega
  have h := h.mono (Nat.le_add_right n size)
  have e1 : c.delivered ≤ n + size := by rw [delivered]; exact h.delivered
  have e3 : c.lost ≤ n + size := by rw [lost]; exact h.lost
  have e4 : c.sendQuantum ≤ 33554432 := by rw [quantum]; exact h.quantum
  have e5 : s.model.bwProbeUpAcked + p ≤ c.delivered := by rw [delivered]; exact h.acked
  have e6 : s.model.extraAckedDelivered + a ≤ c.delivered := by rw [delivered]; exact h.aggregated
  have e7 : s.model.inflightLongterm = inf ∨
      s.model.inflightLongterm + s.model.bwProbeUpAcked + p ≤ topVolume + c.delivered := by rw [delivered]; exact h.longterm
  cases h; fields

theorem room_restart (h : Room n p a s) (now : ℕ) : Room n p a { s with model.idleRestart := true, model.extraAckedStart := now } := by
  cases h; fields

theorem room_restartFromIdle (h : Room n p a s) {now : ℕ} (hnow : now ≤ lastTime) :
    Room (n + 1) p a (s.handleRestartFromIdle now) := by
  have h1 : Room n p a { s with model.idleRestart := true, model.extraAckedStart := now } := by cases h; fields
  unfold handleRestartFromIdle
  split
  · dsimp only
    split
    · exact (room_setPacingRate h1 100).mono (Nat.le_succ n)
    · split
      · exact room_checkProbeRttDone h1 hnow
      · exact h1.mono (Nat.le_succ n)
  · exact h.mono (Nat.le_succ n)

/-- Another state of the TCP sender with the same controller. -/
theorem room_tcp (h : Room n p a s) (t : SackSpec.Sender) (same : t.control = s.tcp.control) : Room n p a { s with tcp := t } := by
  have e1 : t.smss = s.tcp.smss := by unfold SackSpec.Sender.smss; rw [same]
  have least : 1 ≤ t.smss := by rw [e1]; exact h.least
  have most : t.smss ≤ 16777216 := by rw [e1]; exact h.most
  have floor : 10 * t.smss ≤ n := by rw [e1]; exact h.floor
  have slope : t.smss ≤ s.model.probeUpAckedPerInc := by rw [e1]; exact h.slope
  have cwnd : t.control.window ≤ n := by rw [same]; exact h.cwnd
  cases h; fields

theorem room_cwndLimited (h : Room n p a s) (mark : ℕ) : Room n p a { s with conn.cwndLimited := mark } := by
  cases h; fields

end BbrProof
