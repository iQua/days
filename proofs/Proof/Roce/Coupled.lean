import Proof.Roce.Movement
import Proof.Roce.Delivery

/-! In-flight packets remain admissible after other events of this
pair. The receiver frontier can lead the replay cursor, so compare
it with the high-water mark. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (dataAllowed replyAllowed eligibleReceiver)

structure Coupled (c : SenderConfig) (s : SenderState) (v : ReceiverConfig)
    (r : ReceiverState) : Prop where
  sent : Prefix c s
  peer : eligibleReceiver c s v r = true

variable {c : SenderConfig} {s t : SenderState} {v : ReceiverConfig} {r : ReceiverState}
  {ack n rate due : Nat} {nack within : Bool} {p : DataArrival}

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

theorem Coupled.reply (h : Coupled c s v r) (packet : replyAllowed c r.expectedPsn ack)
    (ce : Option Bool) (floor : Option Nat) :
    Coupled c (onFeedback c rate n ack due nack ce within floor s).state v r := by
  simp only [replyAllowed, Bool.and_eq_true, decide_eq_true_eq, aligned_at] at packet
  have same := feedback_data (s := s) (c := c) (rate := rate) (n := n) (ack := ack)
    (due := due) (nack := nack) (within := within) (f := floor) ce
  have low := h.bounds.1
  apply h.move (h.sent.reply (packet.2.trans h.bounds.2) packet.1.2 ce floor)
  · rw [same.una]
    unfold ackState
    split
    · exact max_le low packet.2
    · exact low
  · rw [same.high]
    unfold ackState
    split <;> exact le_rfl

theorem Coupled.timeout (h : Coupled c s v r) :
    Coupled c (onTimeout c rate n within s).state v r := by
  apply h.move h.sent.loss
  · rw [timeout_data.una]; exact h.bounds.1
  · rw [timeout_data.high]; exact le_rfl

theorem Coupled.resume (h : Coupled c s v r) :
    Coupled c (onResume c rate n within s).state v r := by
  apply h.move h.sent.resume
  · rw [release_data.una]; exact h.bounds.1
  · rw [release_data.high]

end RoceProof
