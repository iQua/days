import Proof.Roce.WitnessBinding
import Proof.Roce.Trace

/-! Replay the five sender rows of the seven-event capture. The
first timeout precedes its marked ACK and advances a parked pair.
Only the timeout actually installs the tick at 50,000 ns. -/

namespace RoceProof.Witness

open RustTime.event RustTime.image
open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog
open PfcControl.Grid (senderConfig senderState)

def logRow (p q : Pair) (e : Event) (kind : SenderKind) (input : Option RoceAckHeader)
    (output : Option (PacketDescriptor × RoceDataHeader)) : SenderRow where
  key := EventProof.key e.key
  nodeId := e.target.val
  flowId := flow.id.val
  kind := kind
  classPaused := false
  windowBlocked := false
  dataClass := flow.priority.val
  config := senderConfig q.r
  rateBps := if kind = .tick then some q.r.controller.current_rate_bps.val else none
  inputAcknowledgment := input.map (·.acknowledgment.val)
  inputCeEcho := input.map (·.ce_echo)
  emitted := output.isSome
  emission := output.map fun (d, h) => ⟨h.psn.val, d.size_bytes.val, h.retransmission⟩
  emittedPayload := output.map (·.1.id.val)
  before := senderState p.g p.r
  after := senderState q.g q.r
  controllerDueNs := controllerDue q.r.controller
  srcLine := 0

def Replayed (p q : Pair) (e : Event) (kind : SenderKind)
    (input : Option RoceAckHeader) (output : Option (PacketDescriptor × RoceDataHeader))
    (query tick : Option Nat) (timer : RoceSpec.Replacement) : Prop :=
  let row := logRow p q e kind input output
  let rate := q.r.controller.current_rate_bps.val
  let f := windowFloor p.g p.r
  checkSenderShape row = .ok () ∧
  replaySender row rate f = ⟨senderState q.g q.r, row.emission, query⟩ ∧
  replayFloor row f = windowFloor q.g q.r ∧
  Guard.requested row = tick ∧ Guard.replacement row = timer ∧
  ∀ src, LeanGuard.Days.RoceWitness.advance (Guard.transport src p.g p.r) row rate =
    Guard.transport src q.g q.r

def ReplayChecks : Prop :=
    Replayed start sent tick1 .tick none (some (data1, firstData))
      (some 50000) none ⟨none, some 30000⟩ ∧
    Replayed sent rewound alarm1 .timeout none none
      (some 50000) (some 50000) ⟨none, some 60000⟩ ∧
    Replayed received acknowledged reply1 .ack (some firstAck) none
      none none ⟨some 60000, none⟩ ∧
    Replayed acknowledged lastSent tick2 .tick none (some (data2, lastData))
      none none ⟨none, some 80000⟩ ∧
    Replayed lastReceived complete reply2 .ack (some lastAck) none
      none none ⟨some 80000, none⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem capture_replayed : ReplayChecks := by
  simp only [ReplayChecks, Replayed]
  repeat' apply And.intro
  all_goals first | rfl | exact fun _ => rfl

end RoceProof.Witness
