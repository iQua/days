import Proof.Accept.CardRows
import Proof.Dispatch.OnSpec.NsccPackets
import Proof.Roce.Admission

/-! # The checks of a pair with NSCC and of a saved ACK

`validate_roce_generator` looks up the two halves of the sender and the
receiver with its counter. `validate_roce_packets` uses these same records
when it calls `selective::packet`. Here the inventory names the results of
the lookups in `FlowIndex`. The stage gate and stop come from the image. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective
open DispatchProof.Start (Image Packet)
open HostArm (controlFor receivedFor)

/-- The receiver returned by `HostState::selective_receiver`. -/
def ReceiverAt (h : image.HostState) (flow : event.FlowId) (p : RoceSelectiveReceiverState) : Prop :=
  ∃ table, h.roce_selective = some table ∧ p ∈ table.receivers.val ∧ p.flow = flow

/-- An ACK present in the initial table passed the selective check with
    a peer and the byte count for its flow. -/
def AckPackets (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, HostArm.nsccAck true q.kind = true →
    ∃ h ∈ im.host_states.val, ∃ p bytes, ReceiverAt h q.flow p ∧ receivedFor h.roce_selective q.flow = some bytes ∧
      ∃ g s trim first queued, validate.selective.packet q g s p trim first (some (bytes, queued)) = ok (.Ok ())

/-- The two validator calls, including the reads of the sender and receiver.
    Every packet checked with the pair uses that sender's actual high ordinal. -/
def NsccCalls (im : Image) (h : image.HostState) (j : Nat) (g : image.FlowGeneratorState) (r : image.RoceGenerator) : Prop :=
  ∃ s n, scalar.selective.find_sender h.roce_selective g.flow = ok (some s) ∧ controlFor h.roce_selective g.flow = some n ∧
    ∃ target ∈ im.host_states.val, ∃ p bytes, ReceiverAt target g.flow p ∧ receivedFor target.roce_selective g.flow = some bytes ∧
      (∃ (i : RoceProof.Inventory RoceSelectiveReceiverState) (rate : U64), i.gated = gated (stageAt h.stages.val j) ∧
        i.stop = im.stop_time_ns ∧ i.peer = some p ∧
        validate.selective.validate_sender (reads i.ticks) (reads i.timers) g r s i.gated i.stop i.first i.resident () ()
          i.reverse i.peer (some (n, bytes, rate)) = ok (.Ok ())) ∧
      ∀ q ∈ im.initial_packets.val, q.flow = g.flow → OnSpec.Nscc.Watched q.kind →
        ∃ trim first ack, validate.selective.packet q g s p trim first ack = ok (.Ok ())

/-- The controller lookup of `validate_roce_generator`. A selective pair
    with another controller uses the plain schedule. -/
def NsccRows (im : Image) : Prop :=
  ∀ h ∈ im.host_states.val, ∀ x ∈ h.generators.val.zipIdx,
    match x.1.kind with
    | .Roce r => match r.congestion_control with
      | .Nscc => NsccCalls im h x.2 x.1 r
      | _ => controlFor h.roce_selective x.1.flow = none
    | _ => True

end DispatchProof.Accept
