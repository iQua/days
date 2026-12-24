import Mathlib.Order.MinMax
import Proof.Card.Turn
import Proof.Roce.Spec

/-!
# The positions of a sender

All positions of a sender are the ends of packets, in the order `sndUna ≤ nextPsn ≤ bytesEmitted ≤ totalBytes`. Each step of the
specification keeps that. This file is about the specification alone.
-/

namespace RoceProof

open LeanGuard.Days.Roce

/-- **A sender whose positions are in order.** The first packets go from byte 0 to `bytesEmitted`, and there are
`packetsEmitted` of them. -/
structure Prefix (c : SenderConfig) (s : SenderState) : Prop where
  mtu : 0 < c.mtuBytes
  una : s.sndUna ≤ s.nextPsn
  high : s.nextPsn ≤ s.bytesEmitted
  total : s.bytesEmitted ≤ c.totalBytes
  left : boundary c s.sndUna = true
  cursor : boundary c s.nextPsn = true
  right : boundary c s.bytesEmitted = true
  count : s.bytesEmitted = RoceSpec.prefixBytes c.mtuBytes c.totalBytes s.packetsEmitted

variable {c : SenderConfig} {s t : SenderState} {psn high ack rate now by_ end_ stop : Nat} {nack : Bool}

theorem packet_end (start : boundary c psn = true) (live : psn < c.totalBytes) :
    boundary c (psn + packetSize c psn) = true := by
  simp only [boundary, Bool.or_eq_true, decide_eq_true_eq] at *
  have aligned := start.resolve_right (Nat.ne_of_lt live)
  unfold packetSize
  by_cases whole : c.mtuBytes ≤ c.totalBytes - psn
  · rw [min_eq_left whole, Nat.add_mod_right, aligned]
    exact .inl rfl
  · rw [min_eq_right (by omega)]
    exact .inr (by omega)

theorem packet_fits (start : boundary c psn = true) (finish : boundary c high = true)
    (replay : psn < high) (bound : high ≤ c.totalBytes) :
    psn + packetSize c psn ≤ high := by
  simp only [boundary, Bool.or_eq_true, decide_eq_true_eq] at start finish
  have left := Nat.dvd_of_mod_eq_zero (start.resolve_right (by omega))
  unfold packetSize
  rcases finish with aligned | rfl
  · have gap := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero aligned) left
    have enough := Nat.le_of_dvd (Nat.sub_pos_of_lt replay) gap
    omega
  · omega

theorem Prefix.extend (h : Prefix c s) (first : s.nextPsn = s.bytesEmitted)
    (live : s.nextPsn < c.totalBytes) :
    s.nextPsn + packetSize c s.nextPsn =
      RoceSpec.prefixBytes c.mtuBytes c.totalBytes (s.packetsEmitted + 1) := by
  have high := h.count
  unfold RoceSpec.prefixBytes at *
  rw [Nat.succ_mul]
  unfold packetSize
  omega

/-! ## Each part of a step keeps the order -/

theorem Prefix.settled (h : Prefix c s) : Prefix c (settle c rate by_ stop s) :=
  ⟨h.mtu, h.una, h.high, h.total, h.left, h.cursor, h.right, h.count⟩

theorem Prefix.sent (h : Prefix c s) (live : s.nextPsn < c.totalBytes) : Prefix c (send c now s).1 := by
  have aligned := packet_end h.cursor live
  have top : s.nextPsn + packetSize c s.nextPsn ≤ c.totalBytes := by
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans_eq (Nat.add_sub_of_le live.le)
  have left := h.una.trans (Nat.le_add_right s.nextPsn (packetSize c s.nextPsn))
  by_cases replay : s.nextPsn < s.bytesEmitted
  · simp only [send, replay, decide_true, ite_true]
    exact ⟨h.mtu, left, packet_fits h.cursor h.right replay h.total, h.total, h.left, aligned, h.right, h.count⟩
  · simp only [send, replay, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨h.mtu, left, le_rfl, top, h.left, aligned, aligned,
      h.extend (Nat.le_antisymm h.high (Nat.le_of_not_lt replay)) live⟩

theorem Prefix.advanced (h : Prefix c s) (bound : ack ≤ s.bytesEmitted) (mark : boundary c ack = true) :
    Prefix c (advance c now ack nack s) := by
  have una : boundary c (max s.sndUna ack) = true := by
    rcases le_total s.sndUna ack with le | le
    · rwa [max_eq_right le]
    · rw [max_eq_left le]; exact h.left
  have both : boundary c (max s.nextPsn (max s.sndUna ack)) = true := by
    rcases le_total s.nextPsn (max s.sndUna ack) with le | le
    · rwa [max_eq_right le]
    · rw [max_eq_left le]; exact h.cursor
  have top : max s.sndUna ack ≤ s.bytesEmitted := max_le (h.una.trans h.high) bound
  cases nack
  · exact ⟨h.mtu, le_max_right _ _, max_le h.high top, h.total, una, both, h.right, h.count⟩
  · exact ⟨h.mtu, le_rfl, top, h.total, una, una, h.right, h.count⟩

/-! ## The four steps -/

theorem Prefix.tick (h : Prefix c s) : Prefix c (onTick c rate now stop s) :=
  ⟨h.mtu, h.una, h.high, h.total, h.left, h.cursor, h.right, h.count⟩

theorem Prefix.frame (h : Prefix c s) (live : s.nextPsn < c.totalBytes) :
    Prefix c (onFrame c rate now end_ stop s).1 :=
  (h.sent live).settled

/-- `mark`: a reply names the end of a packet, because a receiver takes only whole packets (`Coupled.answer`). -/
theorem Prefix.reply (h : Prefix c s) (bound : ack ≤ s.bytesEmitted) (mark : boundary c ack = true) :
    Prefix c (onFeedback c rate now ack stop nack s) := by
  unfold onFeedback
  apply Prefix.settled
  split
  · exact h.advanced bound mark
  · exact h

theorem Prefix.loss (h : Prefix c s) : Prefix c (onTimeout c rate now stop s) :=
  Prefix.settled ⟨h.mtu, le_rfl, h.una.trans h.high, h.total, h.left, h.left, h.right, h.count⟩

end RoceProof
