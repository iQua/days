import Proof.Roce.RequestReply

/-! A restart or stop changes the clocks, but never changes the
transport update that precedes it. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

structure SameData (s t : SenderState) : Prop where
  una : t.sndUna = s.sndUna
  cursor : t.nextPsn = s.nextPsn
  high : t.bytesEmitted = s.bytesEmitted
  count : t.packetsEmitted = s.packetsEmitted
  credit : t.creditQuanta = s.creditQuanta
  timer : t.rtoDeadlineNs = s.rtoDeadlineNs

variable {c : SenderConfig} {s t u : SenderState} {n rate due ack : Nat} {f : Option Nat}
  {within nack : Bool}

theorem same_self (s : SenderState) : SameData s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_restart (c : SenderConfig) (s : SenderState) (rate n : Nat) (within clocked : Bool) :
    SameData s (settled c rate (restart c n within clocked s)).state := by
  unfold restart
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_fresh (c : SenderConfig) (s : SenderState) (rate n due : Nat) (within : Bool)
    (floor : Option Nat) :
    SameData s (settled c rate (freshRestart c rate n due within floor s)).state := by
  cases floor <;> simp only [freshRestart] <;> split_ifs <;>
    first | exact same_restart .. | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def ackState (c : SenderConfig) (n ack : Nat) (nack : Bool) (s : SenderState) :=
  if RoceSpec.fresh s.sndUna ack nack then afterAck c n ack nack s else s

theorem feedback_data (ce : Option Bool) :
    SameData (ackState c n ack nack s) (onFeedback c rate n ack due nack ce within f s).state := by
  by_cases valid : freshAck s ack nack
  · rw [ackState, ite_eq_left ((fresh_test ..).mpr valid),
      feedback_fresh _ _ _ _ _ _ _ _ _ _ valid]
    exact same_fresh ..
  rw [ackState, ite_eq_right (mt (fresh_test ..).mp valid)]
  simp only [onFeedback, ite_eq_left (stale_condition _ _ _ valid)]
  cases f
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem release_data :
    SameData s (onResume c rate n within s).state :=
  same_restart c s rate n within false

def expiredState (c : SenderConfig) (n : Nat) (s : SenderState) :=
  withDeadline c {s with nextPsn := s.sndUna} (some (n + c.rtoNs))

theorem timeout_data :
    SameData (expiredState c n s) (onTimeout c rate n within s).state :=
  same_restart c (expiredState c n s) rate n within false

theorem frontier_move (s : SenderState) (ack : Nat) (nack : Bool)
    (hf : freshAck s ack nack) : s.sndUna < ack ∨ (s.sndUna = ack ∧ nack = true) := by
  cases nack <;> simp [freshAck] at hf ⊢ <;> omega

theorem SameData.progress (h : SameData (ackState c n ack nack s) t)
    (aligned : boundary c s.sndUna = true) (top : ack ≤ c.totalBytes)
    (valid : boundary c ack = true) (f f' : Option Nat) :
    Progress c (clocksOf s f) (clocksOf t f') := by
  constructor <;> simp only [clocksOf, h.una, h.cursor, ackState] <;> split
  all_goals simp [afterAck, withDeadline, aligned]
  all_goals grind

end RoceProof
