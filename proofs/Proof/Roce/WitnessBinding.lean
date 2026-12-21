import Proof.Roce.WitnessPair
import Proof.Roce.ReplayRecord
import Proof.Roce.Delivery

/-! The checker binds each transition to a typed transport dispatch.
The key lookup, descriptor table and CSV parser are outside this step. -/

namespace RoceProof.Guard

open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog LeanGuard.Days.RoceWitness
open LeanGuard.Days.Transport LeanGuard.Shared.Witness

theorem at_then {α : Type} (role : String) (line : Nat) (b : Bool) (msg : String)
    (f : Unit → Except String α) (out : α) :
    (requireAt role line b msg >>= f) = .ok out ↔ b = true ∧ f () = .ok out := by
  cases b <;> simp [requireAt, Bind.bind, Except.bind, throw, throwThe]
  rfl

theorem at_last (role : String) (line : Nat) (b : Bool) (msg : String) :
    requireAt role line b msg = .ok () ↔ b = true := by
  cases b <;> constructor <;> intro <;> first | rfl | contradiction

theorem stop_replayed (r : SenderRow) (stop : Nat) (within : Bool) (out : SenderResult)
    (bounds : StopBounds) :
    checkStop (some stop) r out.stopQuery within bounds = .ok bounds ↔
      RoceSpec.consistentStop stop within out := by
  cases q : out.stopQuery
  · simp [checkStop, RoceSpec.consistentStop, q, pure, Except.pure]
  · simp only [checkStop, at_then, RoceSpec.consistentStop, q, Option.some.injEq,
      decide_eq_true_eq]
    cases within <;> simp [pure, Except.pure]

def cause (s : Step) (p : Pair) (r : SenderRow) (packet : Packet) : Prop :=
  match r.kind with
  | .tick => s.row.event.payload = p.token ∧ s.row.event.kind = "pacing_timer"
  | .timeout => s.row.event.payload = p.token ∧ s.row.event.kind = "timeout"
  | .resume => packet.kind = "pfc" ∧ packet.pause = some false
  | .ack | .nack =>
    s.row.disposition = "feedback" ∧ s.row.ce = some false ∧ packet.flow = r.flowId ∧
    packet.kind = (if r.kind = .ack then "roce_ack" else "roce_nack") ∧
    packet.ack = r.inputAcknowledgment ∧ packet.ceEcho = r.inputCeEcho

def enqueuedData (s : Step) (r : SenderRow) : Prop :=
  match r.emission with
  | none => True
  | some e => ∃ p, s.enqueued.head? = some p ∧ some p.payload = r.emittedPayload ∧
      p.flow = r.flowId ∧ p.kind = "roce_data" ∧ p.sequence = some e.psn ∧ p.bytes = e.bytes ∧
      p.retransmission = some e.retransmission ∧ p.sentTime = some s.row.event.key.time

def senderBinding (s : Step) (p : Pair) (r : SenderRow) : Prop :=
  ∃ packet, s.packet = some packet ∧
    s.row.event.target = r.nodeId ∧ p.source.node = r.nodeId ∧ r.dataClass = p.source.priority ∧
    p.config = r.config ∧ p.state = r.before ∧ cause s p r packet ∧ enqueuedData s r

theorem sender_binding_iff (s : Step) (p : Pair) (r : SenderRow) :
    checkSender s p r = .ok () ↔ senderBinding s p r := by
  cases hp : s.packet with
  | none => simp [checkSender, hp, senderBinding, throw, throwThe]
  | some packet =>
    cases hk : r.kind <;>
      simp only [checkSender, hp, hk, at_then, senderBinding, cause, enqueuedData,
        Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left', and_assoc]
    all_goals
      cases r.emission
      · simp [pure, Except.pure]
      · cases s.enqueued.head? <;>
          simp [throw, throwThe, at_last, and_assoc]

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
