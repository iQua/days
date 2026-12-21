import Proof.Roce.Run
import Proof.Roce.Delivery
import Proof.Roce.HostFeedback

/-! The comparison includes every child in allocation order, every
controller transition and the packet descriptors on both ends. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.dcqcn
open LeanGuard.Days
open PfcControl.HostRole.Witness (packetRow flowRow)

def transition (e : Event) (children : List Event) (kind : String)
    (before after : Pair) (input : PacketDescriptor) (output : Option PacketDescriptor)
    (ack : Option RoceAckHeader) (rate : Option U64) (control : List Control) : StepRow :=
  ⟨dispatch e, children.map child, kind, before.row, after.row, packetRow input,
    output.map packetRow, ack.map (·.ce_echo), ack.map (·.acknowledgment.val),
    rate.map UScalar.val, control⟩

def advance (kind : String) (bound : Nat) (frozen : Bool) (counts : Dcqcn.Counts) : Control :=
  ⟨kind, bound, frozen, [counts.alphaTicks, counts.increaseFires, counts.decreaseCuts]⟩

def firstCounts : Dcqcn.Counts := ⟨0, 0, 0⟩
def tickCounts : Dcqcn.Counts := ⟨1, 2, 1⟩
def finalCounts : Dcqcn.Counts := ⟨32, 4, 0⟩

def markedData1 := {data1 with ecn_marked := true}
def markedData2 := {data2 with ecn_marked := true}

def captured : Capture where
  flow := flowRow flow
  nodes := nodes.val
  stop := stop.val
  steps := [
    transition tick1 [alarm1, ready 0#u64 flow.source 2#u64 data1.id]
      "tick" start sent token (some data1) none (some initial.current_rate_bps) [],
    transition alarm1 [tick2, timeout 60000#u64 6#u64]
      "timeout" sent rewound token none none none [],
    transition arrive1 [ready 32000#u64 flow.target 0#u64 ack1.id]
      "ack" rewound received markedData1 (some ack1) (some firstAck) none [],
    transition reply1 [] "ack" received acknowledged ack1 none (some firstAck) none
      [advance "feedback" 34048 false firstCounts],
    transition tick2 [timeout 80000#u64 7#u64, ready 50000#u64 flow.source 8#u64 data2.id]
      "tick" acknowledged lastSent token (some data2) none (some cut.current_rate_bps)
      [advance "advance" 50001 false tickCounts],
    transition arrive2 [ready 66000#u64 flow.target 3#u64 ack2.id]
      "ack" lastSent lastReceived markedData2 (some ack2) (some lastAck) none [],
    transition reply2 [] "ack" lastReceived complete ack2 none (some lastAck) none
      [advance "advance" 68048 true finalCounts]]

end RoceProof.Witness
