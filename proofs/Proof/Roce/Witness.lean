import Proof.Roce.WitnessTick
import Proof.Roce.WitnessBudget
import Proof.Roce.WitnessReply
import Proof.Roce.WitnessReplay

/-! The JSON reader checks equality to this precise capture, including
all intermediate states. The kernel checks these applications. -/

namespace RoceProof.Witness

open PfcControl.Grid (senderConfig senderState)

structure Realized (c : Capture) : Prop where
  run : c = captured
  replay : ReplayChecks
  initialSender : senderState start.g start.r = RoceSpec.opening (senderConfig start.r) 0 false
  initialReceiver : receiverState start.peer = LeanGuard.Days.Roce.initialReceiver
  entry : Admitted start.g start.r inventory
  charges : Timeline start.g start.r inventory spent ∧ Accounted
  premises : ∀ p ∈ states, Good p
  first : Ticked start sent tick1 data1 firstData {} 30000
  loss : expires sent.g sent.r alarm1 = true ∧
    (alarm sent.g sent.r alarm1.key.time_ns stop).state = senderState rewound.g rewound.r
  data : Received rewound received arrive1 markedData1 firstData ack1
  progress : Replied received acknowledged reply1 ack1 firstAck firstCounts 60000
  second : Ticked acknowledged lastSent tick2 data2 lastData tickCounts 80000
  tailPacket : Received lastSent lastReceived arrive2 markedData2 lastData ack2
  finish : Replied lastReceived complete reply2 ack2 lastAck finalCounts 80000

theorem applies : Realized captured :=
  ⟨rfl, capture_replayed, opening.1, opening.2.1, admitted, ⟨prefix_bill, budget⟩,
    checkpoints, first_tick,
    ⟨expired.1, expired.2.1⟩, first_data, first_reply, last_tick, last_data, last_reply⟩

end RoceProof.Witness
