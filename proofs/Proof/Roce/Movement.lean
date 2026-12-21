import Proof.Roce.Boundary

/-! Preservation of the packet boundaries, order and emitted extent.
Only a first transmission changes the right end of the prefix. -/

namespace RoceProof

open LeanGuard.Days.Roce

variable {c : SenderConfig} {s t : SenderState} {n rate due ack : Nat} {nack within : Bool}

def cursorAfter (c : SenderConfig) (s : SenderState) : SenderState :=
  let next := s.nextPsn + packetSize c s.nextPsn
  if s.nextPsn < s.bytesEmitted then {s with nextPsn := next}
  else {s with nextPsn := next, bytesEmitted := next, packetsEmitted := s.packetsEmitted + 1}

theorem Prefix.sent (h : Prefix c s) (live : s.nextPsn < c.totalBytes) :
    Prefix c (cursorAfter c s) := by
  have aligned := packet_end h.cursor live
  have top : s.nextPsn + packetSize c s.nextPsn ≤ c.totalBytes := by
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans_eq (Nat.add_sub_of_le live.le)
  have left := h.una.trans (Nat.le_add_right s.nextPsn (packetSize c s.nextPsn))
  by_cases replay : s.nextPsn < s.bytesEmitted
  · simp only [cursorAfter, replay, ite_true]
    exact ⟨h.mtu, left, packet_fits h.cursor h.right replay h.total, h.total, h.left,
      aligned, h.right, h.count⟩
  · simp only [cursorAfter, replay, ite_false]
    exact ⟨h.mtu, left, le_rfl, top, h.left, aligned, aligned,
      h.extend (Nat.le_antisymm h.high (Nat.le_of_not_lt replay)) live⟩

def positions (s : SenderState) := (s.sndUna, s.nextPsn, s.bytesEmitted, s.packetsEmitted)

theorem Prefix.transfer (h : Prefix c s) (eq : positions t = positions s) : Prefix c t := by
  simp only [positions, Prod.mk.injEq] at eq
  obtain ⟨u, n, b, p⟩ := eq
  refine ⟨h.mtu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [u, n, b, p]
  exact h.una
  exact h.high
  exact h.total
  exact h.left
  exact h.cursor
  exact h.right
  exact h.count

def Choice (c : SenderConfig) (s t : SenderState) : Prop :=
  positions t = positions s ∨ (s.nextPsn < c.totalBytes ∧ positions t = positions (cursorAfter c s))

theorem paid_choice (c : SenderConfig) (s : SenderState) (rate n : Nat) :
    Choice c s (pay c rate n s).1 := by
  simp only [pay]
  split
  · rename_i live
    split
    · refine .inr ⟨live, ?_⟩
      simp only [positions, withDeadline, cursorAfter]
      split <;> rfl
    · exact .inl rfl
  · exact .inl rfl

theorem Prefix.paid (h : Prefix c s) (rate n : Nat) :
    Prefix c (pay c rate n s).1 := by
  rcases paid_choice c s rate n with same | ⟨live, send⟩
  · exact h.transfer same
  · exact (h.sent live).transfer send

theorem finish_same (c : SenderConfig) (s : SenderState) (rate n due : Nat)
    (within : Bool) (e : Option Emission) :
    SameData s (finishTick c rate n due within s e).state := by
  simp only [finishTick]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Prefix.tick (h : Prefix c s) (rate n due stop : Nat) (paused : Bool) :
    Prefix c (RoceSpec.tick c s rate n due stop paused).state := by
  rw [RoceSpec.tick]
  split
  · exact h.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  split
  · exact h.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [tick_parts]
  exact (h.paid rate n).same (finish_same ..)

theorem Prefix.acked (h : Prefix c s) (bound : ack ≤ s.bytesEmitted)
    (mark : boundary c ack = true) (n : Nat) (nack : Bool) :
    Prefix c (ackState c n ack nack s) := by
  rw [ackState]
  split
  · rename_i fresh
    have move := frontier_move s ack nack ((fresh_test ..).mp fresh)
    have top : s.sndUna ≤ ack := move.elim Nat.le_of_lt (fun eq => eq.1.le)
    simp only [afterAck, max_eq_right top]
    cases nack
    · have endPoint : boundary c (max s.nextPsn ack) = true := by
        rcases le_total s.nextPsn ack with le | le
        · rwa [max_eq_right le]
        · rw [max_eq_left le]; exact h.cursor
      exact ⟨h.mtu, le_max_right _ _, max_le h.high bound, h.total, mark, endPoint,
        h.right, h.count⟩
    · exact ⟨h.mtu, le_rfl, bound, h.total, mark, mark, h.right, h.count⟩
  · exact h

theorem Prefix.reply (h : Prefix c s) (bound : ack ≤ s.bytesEmitted)
    (mark : boundary c ack = true) (ce : Option Bool) (floor : Option Nat) :
    Prefix c (onFeedback c rate n ack due nack ce within floor s).state :=
  (h.acked bound mark n nack).same (feedback_data ce)

theorem Prefix.loss (h : Prefix c s) : Prefix c (onTimeout c rate n within s).state := by
  have step : Prefix c (expiredState c n s) :=
    ⟨h.mtu, le_rfl, h.una.trans h.high, h.total, h.left, h.left, h.right, h.count⟩
  exact step.same timeout_data

theorem Prefix.resume (h : Prefix c s) : Prefix c (onResume c rate n within s).state :=
  h.same release_data

end RoceProof
