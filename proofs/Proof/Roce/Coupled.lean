import Proof.Roce.Boundary
import Proof.Roce.Delivery

/-!
# A sender, its receiver, and the packets between them

The receiver expects a byte between the first one that is not acknowledged and the last one that was sent. Every step of the
sender and of the receiver keeps that. After the receiver has moved on, a sender that goes back can be behind it, so the
upper bound is `bytesEmitted` and not `nextPsn`.

A packet on its way is checked against `bytesEmitted` (data) or against the byte that the receiver expects (replies). Both
only grow, so a packet that was good when it left is good when it arrives.
-/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (dataAllowed replyAllowed eligibleReceiver)

structure Coupled (c : SenderConfig) (s : SenderState) (v : ReceiverConfig)
    (r : ReceiverState) : Prop where
  sent : Prefix c s
  peer : eligibleReceiver c s v r = true

variable {c : SenderConfig} {s t : SenderState} {v : ReceiverConfig} {r : ReceiverState}
  {ack n rate end_ stop : Nat} {nack : Bool} {p : DataArrival}

theorem aligned_at {i : Nat} :
    RoceSpec.aligned c.mtuBytes c.totalBytes i = true ↔
    i ≤ c.totalBytes ∧ boundary c i = true := by
  simp [RoceSpec.aligned, boundary, or_comm]

theorem Coupled.move (h : Coupled c s v r) (sent : Prefix c t)
    (una : t.sndUna ≤ r.expectedPsn) (high : s.bytesEmitted ≤ t.bytesEmitted) :
    Coupled c t v r := by
  have peer := h.peer
  simp only [eligibleReceiver, Bool.and_eq_true, decide_eq_true_eq] at peer
  refine ⟨sent, ?_⟩
  simp only [eligibleReceiver, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨peer.1.1, una⟩, peer.2.trans high⟩

theorem Coupled.bounds (h : Coupled c s v r) :
    s.sndUna ≤ r.expectedPsn ∧ r.expectedPsn ≤ s.bytesEmitted := by
  have peer := h.peer
  simp only [eligibleReceiver, Bool.and_eq_true, decide_eq_true_eq] at peer
  exact ⟨peer.1.2, peer.2⟩

theorem Coupled.data (h : Coupled c s v r) (packet : dataAllowed c s.bytesEmitted p.psn p.bytes)
    (clock : n ≤ maxU64) :
    Coupled c s v (onData v r n p).state ∧ r.expectedPsn ≤ (onData v r n p).state.expectedPsn := by
  have peer := h.peer
  simp only [eligibleReceiver, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at peer
  obtain ⟨total, every, size, dup, good, edge, low, high⟩ := peer
  simp only [dataAllowed, Bool.and_eq_true, decide_eq_true_eq, aligned_at] at packet
  obtain ⟨⟨⟨_, mark⟩, lt⟩, width⟩ := packet
  have endPoint : p.psn + p.bytes ≤ s.bytesEmitted :=
    width.symm ▸ packet_fits mark h.sent.right lt h.sent.total
  have valid := on_data_preserves v r n p good (endPoint.trans (h.sent.total.trans_eq total.symm))
    clock
  refine ⟨⟨h.sent, ?_⟩, by rw [receiver_progress]; exact Nat.le_add_right ..⟩
  simp only [eligibleReceiver, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨total, every, size, dup, valid, ?_⟩
  rw [receiver_progress]
  unfold progress
  split
  · rename_i eq
    rw [← eq, width]
    refine ⟨packet_end mark (lt.trans_le h.sent.total), ?_, ?_⟩ <;> omega
  · exact ⟨edge, low, high⟩

theorem Coupled.answer (h : Coupled c s v r) {out : ReceiverResult} {a : RoceSpec.Reply}
    {sent : Nat} (arrived : out.state = r) (issued : RoceSpec.reply p sent out = some a) :
    replyAllowed c r.expectedPsn a.ack := by
  have peer := h.peer
  simp only [eligibleReceiver, Bool.and_eq_true, decide_eq_true_eq] at peer
  simp only [RoceSpec.reply, arrived] at issued
  split at issued
  · cases issued
    simp only [replyAllowed, Bool.and_eq_true, aligned_at, decide_eq_true_eq]
    exact ⟨⟨peer.2.trans h.sent.total, peer.1.1.2⟩, le_rfl⟩
  · contradiction

/-! ## The steps of the sender -/

theorem Coupled.reply (h : Coupled c s v r) (packet : replyAllowed c r.expectedPsn ack) :
    Coupled c (onFeedback c rate n ack stop nack s) v r := by
  simp only [replyAllowed, Bool.and_eq_true, decide_eq_true_eq, aligned_at] at packet
  have low := h.bounds.1
  refine h.move (h.sent.reply (packet.2.trans h.bounds.2) packet.1.2) ?_ ?_ <;>
    simp only [onFeedback, settle] <;> split
  · exact max_le low packet.2
  · exact low
  · exact le_rfl
  · exact le_rfl

theorem Coupled.timeout (h : Coupled c s v r) : Coupled c (onTimeout c rate n stop s) v r :=
  h.move h.sent.loss h.bounds.1 le_rfl

theorem Coupled.tick (h : Coupled c s v r) : Coupled c (onTick c rate n stop s) v r :=
  h.move h.sent.tick h.bounds.1 le_rfl

theorem send_grows (n : Nat) : s.bytesEmitted ≤ (send c n s).1.bytesEmitted := by
  simp only [send, decide_eq_true_eq]
  split <;> omega

/-- The packet of a frame starts at the end of another packet, has its full size, and lies below `bytesEmitted`. -/
theorem Prefix.packet (h : Prefix c s) (live : s.nextPsn < c.totalBytes) (n : Nat) :
    dataAllowed c (send c n s).1.bytesEmitted (send c n s).2.psn (send c n s).2.bytes := by
  have some_ : 0 < packetSize c s.nextPsn := by
    have := h.mtu
    unfold packetSize
    omega
  simp only [send, dataAllowed, Bool.and_eq_true, decide_eq_true_eq, aligned_at]
  refine ⟨⟨⟨live.le, h.cursor⟩, ?_⟩, trivial⟩
  split <;> omega

theorem Coupled.frame (h : Coupled c s v r) (live : s.nextPsn < c.totalBytes) :
    Coupled c (onFrame c rate n end_ stop s).1 v r ∧
      dataAllowed c (onFrame c rate n end_ stop s).1.bytesEmitted (onFrame c rate n end_ stop s).2.psn
        (onFrame c rate n end_ stop s).2.bytes :=
  ⟨h.move (h.sent.frame live) h.bounds.1 (send_grows n), h.sent.packet live n⟩

/-! ## Packets on their way -/

theorem data_in_flight {high high' i bytes : Nat} (packet : dataAllowed c high i bytes)
    (increased : high ≤ high') : dataAllowed c high' i bytes := by
  simp only [dataAllowed, Bool.and_eq_true, decide_eq_true_eq] at packet ⊢
  exact ⟨⟨packet.1.1, packet.1.2.trans_le increased⟩, packet.2⟩

theorem reply_in_flight {front front' ack : Nat} (packet : replyAllowed c front ack)
    (increased : front ≤ front') : replyAllowed c front' ack := by
  simp only [replyAllowed, Bool.and_eq_true, decide_eq_true_eq] at packet ⊢
  exact ⟨packet.1, packet.2.trans increased⟩

end RoceProof
