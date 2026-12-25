import Proof.Roce.Delivery
import Proof.Roce.Replay
import LeanGuard.Days.RoceWitness

/-!
# The witness checker binds each row to its event

`checkSender` and `checkReceiver` accept a row exactly if it fits the event with its key: the cause of the step, the packets that
the event sends, and the state and the configuration of the flow. The lookup of the key, the table of the packets and the reader
of the logs are not part of this statement.
-/

namespace RoceProof.Guard

open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog LeanGuard.Days.RoceWitness
open LeanGuard.Days.Transport LeanGuard.Shared.Witness

/-- What causes a step: its timer, the free card, or a reply. -/
def cause (s : Step) (p : Pair) (r : SenderRow) : Prop :=
  match r.kind with
  | .tick => s.row.event.payload = p.token ∧ s.row.event.kind = "pacing_timer"
  | .timeout => s.row.event.payload = p.token ∧ s.row.event.kind = "timeout"
  | .frame => s.row.event.kind = "tx_ready"
  | .ack | .nack => ∃ packet, s.packet = some packet ∧
    s.row.disposition = "feedback" ∧ s.row.ce = some false ∧ packet.flow = r.flowId ∧
    packet.kind = (if r.kind = .ack then "roce_ack" else "roce_nack") ∧
    packet.ack = r.inputAcknowledgment ∧ packet.ceEcho = r.inputCeEcho

/-- The packet of a frame is the first that the event sends. -/
def enqueuedData (s : Step) (r : SenderRow) : Prop :=
  match r.emission with
  | none => True
  | some e => ∃ p, s.enqueued.head? = some p ∧ some p.payload = r.emittedPayload ∧
      p.flow = r.flowId ∧ p.kind = "roce_data" ∧ p.sequence = some e.psn ∧ p.bytes = e.bytes ∧
      p.retransmission = some e.retransmission ∧ p.sentTime = some s.row.event.key.time

def senderBinding (s : Step) (p : Pair) (r : SenderRow) : Prop :=
  s.row.event.target = r.nodeId ∧ p.source.node = r.nodeId ∧ r.dataClass = p.source.priority ∧
    p.config = r.config ∧ p.state = r.before ∧ cause s p r ∧ enqueuedData s r

private theorem sent_iff (s : Step) (r : SenderRow) :
    (match r.emission with
      | some data => do
        let some packet := s.enqueued.head? | throw "missing RoCE emission"
        requireAt "sender" r.srcLine (some packet.payload == r.emittedPayload && packet.flow == r.flowId &&
          packet.kind == "roce_data" && packet.sequence == some data.psn && packet.bytes == data.bytes &&
          packet.retransmission == some data.retransmission && packet.sentTime == some s.row.event.key.time)
          "wrong RoCE data payload"
      | _ => pure () : Except String Unit) = .ok () ↔ enqueuedData s r := by
  unfold enqueuedData
  cases r.emission with
  | none => simp [pure, Except.pure]
  | some e => cases s.enqueued.head? <;> simp [throw, throwThe, MonadExceptOf.throw, at_last, and_assoc]

theorem sender_binding_iff (s : Step) (p : Pair) (r : SenderRow) :
    checkSender s p r = .ok () ↔ senderBinding s p r := by
  have sent := sent_iff s r
  cases kind : r.kind <;>
    simp only [checkSender, kind, at_then, senderBinding, cause, Bool.and_eq_true, beq_iff_eq, and_assoc, reduceCtorEq, ite_true, ite_false] <;>
    try exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => by first | exact and_congr_right fun _ => and_congr_right fun _ => sent | exact and_congr_right fun _ => sent
  all_goals
    cases s.packet with
    | none => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
    | some packet =>
      simp only [at_then, ← sent, Bool.and_eq_true, beq_iff_eq, and_assoc, Option.some.injEq, exists_eq_left']
      rfl

def enqueuedReply (s : Step) (r : ReceiverRow) (p : Packet) : Prop :=
  match r.feedbackPayload with
  | none => True
  | some id => ∃ a, s.enqueued.find? (·.payload == id) = some a ∧
      a.kind = (if r.action = .nack then "roce_nack" else "roce_ack") ∧
      a.flow = r.flowId ∧ a.bytes = r.config.ackSizeBytes ∧ a.ack = r.feedbackAcknowledgment ∧
      a.ceEcho = r.feedbackCeEcho ∧ a.echoTime = p.sentTime ∧ a.ackedBytes = some p.bytes

def receiverBinding (s : Step) (r : ReceiverRow) : Prop :=
  ∃ p, s.packet = some p ∧ s.row.disposition = "delivered" ∧ s.row.event.target = r.nodeId ∧
    p.kind = "roce_data" ∧ p.flow = r.flowId ∧ p.sequence = some r.packet.psn ∧
    p.sentTime = some r.packetSentTimeNs ∧ p.retransmission = some r.packetRetransmission ∧
    p.bytes = r.packet.bytes ∧ s.row.ce = some r.packet.ce ∧ enqueuedReply s r p

theorem receiver_binding_iff (s : Step) (r : ReceiverRow) :
    checkReceiver s r = .ok () ↔ receiverBinding s r := by
  cases hp : s.packet with
  | none => simp [checkReceiver, hp, receiverBinding, throw, throwThe]
  | some packet =>
    simp only [checkReceiver, hp, at_then, receiverBinding, enqueuedReply, Bool.and_eq_true,
      beq_iff_eq, Option.some.injEq, exists_eq_left', and_assoc]
    cases r.feedbackPayload with
    | none => simp [pure, Except.pure]
    | some id =>
      cases h : s.enqueued.find? (·.payload == id) <;>
        simp [h, throw, throwThe, at_last, and_assoc]

/-- At a bound transport step the two checkers require exactly the
specification's receiver result and feedback-presence bit. -/
theorem receiver_replayed (s : Step) (r : ReceiverRow) (time : r.key.timeNs ≤ maxU64) :
    (checkReceiver s r = .ok () ∧ checkReceiverRow r = .ok ()) ↔
      receiverBinding s r ∧ receiverInput r ∧
        r.feedbackPayload.isSome = r.action.sendsFeedback ∧
        receiverOutput r = onData r.config r.before r.key.timeNs r.packet := by
  rw [receiver_binding_iff, row_iff r time]

end RoceProof.Guard
