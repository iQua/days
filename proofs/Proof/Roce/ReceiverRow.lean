import Proof.Roce.Stream
import Proof.Roce.Check
import LeanGuard.Days.RoceEventLog

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce
open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

/-- The checker validates these facts about the input independently of
    the receiver's outputs. The after-state invariant follows from them. -/
def receiverInput (row : ReceiverRow) : Prop :=
  validReceiverConfig row.config ∧ validReceiverState row.config row.before ∧
    row.key.phase = 0 ∧ 0 < row.packet.bytes ∧ row.packet.bytes < 2 ^ 32 ∧
    row.packet.psn + row.packet.bytes ≤ row.config.totalBytes ∧
    row.packetSentTimeNs < row.key.timeNs

def receiverOutput (row : ReceiverRow) : ReceiverResult :=
  ⟨row.after, row.action, row.feedbackAcknowledgment, row.feedbackCeEcho⟩

private theorem row_iff (row : ReceiverRow) (ht : row.key.timeNs ≤ maxU64) :
    checkReceiverRow row = .ok () ↔
      receiverInput row ∧ row.feedbackPayload.isSome = row.action.sendsFeedback ∧
      receiverOutput row = onData row.config row.before row.key.timeNs row.packet := by
  simp only [checkReceiverRow, require_iff, require_last_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hb, _, phase, pos, width, bound, sent, a, ack, send, ce, after⟩
    refine ⟨⟨hc, hb, phase, pos, width, bound, sent⟩, send, ?_⟩
    unfold receiverOutput
    rw [after, a, ack, ce]
  · rintro ⟨⟨hc, hb, phase, pos, width, bound, sent⟩, send, out⟩
    have after : row.after = (onData row.config row.before row.key.timeNs row.packet).state :=
      congrArg ReceiverResult.state out
    have valid := on_data_preserves row.config row.before row.key.timeNs row.packet hb bound ht
    rw [← after] at valid
    exact ⟨hc, hb, valid, phase, pos, width, bound, sent, congrArg ReceiverResult.action out,
      congrArg ReceiverResult.feedbackAcknowledgment out, send,
      congrArg ReceiverResult.feedbackCeEcho out, after⟩

/-- For a row whose inputs describe this receiver and arrival, LeanGuard
    accepts precisely the well-formed inputs with the extracted outputs. -/
theorem check_receiver_row_iff (s : RoceReceiverState) (x : Arrival) (row : ReceiverRow)
    (hc : row.config = receiverConfig s) (hb : row.before = receiverState s)
    (hp : row.packet = x.packet) (ht : row.key.timeNs = x.now.val) :
    checkReceiverRow row = .ok () ↔
      receiverInput row ∧ ∃ a t send, receive s x.psn x.bytes x.now = ok (a, t) ∧
        a.sends_feedback = ok send ∧ row.feedbackPayload.isSome = send ∧
        receiverOutput row = response t a send x.ce := by
  rw [row_iff row (ht ▸ U64.le_max x.now)]
  apply and_congr_right
  rintro ⟨_, hs, _, _, _, bound, _⟩
  rw [hc, hb] at hs
  rw [hc, hp] at bound
  obtain ⟨a, t, send, hr, ha, _, _, step⟩ := receive_refines s x.psn x.bytes x.now x.ce
    (fits_of_valid s x.psn x.bytes hs bound)
  change response t a send x.ce =
    onData (receiverConfig s) (receiverState s) x.now.val x.packet at step
  have hsend : (action a).sendsFeedback = send := by
    rw [sends_feedback_refines] at ha
    simpa using ha
  rw [hc, hb, hp, ht, ← step, hr]
  constructor
  · rintro ⟨payload, out⟩
    have act : row.action = action a := congrArg ReceiverResult.action out
    exact ⟨a, t, send, rfl, ha, payload.trans (act ▸ hsend), out⟩
  · rintro ⟨b, u, f, hpair, hfeedback, payload, out⟩
    simp at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    rw [ha] at hfeedback
    simp at hfeedback
    rw [← hfeedback] at payload out
    have act : row.action = action a := congrArg ReceiverResult.action out
    exact ⟨by rw [act, hsend, payload], out⟩

end RoceProof
