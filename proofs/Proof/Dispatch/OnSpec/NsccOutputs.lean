import Proof.Dispatch.OnSpec.NsccRows

/-! # The selected sender's specification and concrete outputs -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
variable {stop now budget at_ : Nat} {H : Nscc.Sent} {q : NsccSpec.Sender}
    {r : image.RoceGenerator} {s : RoceSelectiveSenderState} {n : nscc.NsccSender}
    {packet : image.PacketDescriptor} {o : Reaction} {order : Shipment} {link : image.LinkDescriptor}
/-- The concrete generator and both entries in the host table after this
    step implement precisely the indicated new specification state. -/
def Installed (p : Pair) (stop : Nat) (u : MachineState Rows) (gens : List image.FlowGeneratorState)
    (stages : Records) (new : Renewal) (H : Nscc.Sent) (budget at_ : Nat) (q : NsccSpec.Sender) : Prop :=
  Sender p stop u (.active H budget at_ q) new.selective (gens.set p.place new.generator) stages

def Ticked (p : Pair) (stop now : Nat) (u : MachineState Rows) (gens : List image.FlowGeneratorState)
    (stages : Records) (new : Renewal) (H : Nscc.Sent) (budget at_ : Nat) (q : NsccSpec.Sender) : Prop :=
  let q' := NsccSpec.tick p.conf p.control now stop q
  Installed p stop u gens stages new H budget (max at_ now) q' ∧ new.tick.map (·.val) = q'.recovery.pacer.due

def Expired (p : Pair) (stop now : Nat) (u : MachineState Rows) (gens : List image.FlowGeneratorState)
    (stages : Records) (new : Renewal) (H : Nscc.Sent) (at_ generation : Nat) (q : NsccSpec.Sender) : Prop :=
  ∃ budget' q', Installed p stop u gens stages new H budget' (max at_ now) q' ∧
    NsccProof.onClock (NsccSpec.timeout p.conf p.control now stop generation q) = (q', ⟨none, new.deadline.map (·.val)⟩) ∧
    new.tick.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer

/-- An ACK and a NACK use different words from the packet. In either
    case the superseded timer, deadline and pacing tick are the ones
    returned by the rule for those very words. -/
inductive Feedback (p : Pair) (stop now : Nat) (H : Nscc.Sent) (r : image.RoceGenerator)
    (packet : image.PacketDescriptor) (o : Reaction) (q q' : NsccSpec.Sender) : Prop where
  | ack {trip left hdr reply}
      (arrival : AckArrives p.conf H r.pacer.mtu_bytes r.pacer.total_bytes packet now stop trip left hdr reply)
      (step : NsccSpec.ack p.conf p.control now stop (trip.packet left) q =
        some (q', ⟨o.superseded.map (·.val), o.deadline.map (·.val)⟩)) : Feedback p stop now H r packet o q q'
  | nack {hdr} (kind : packet.kind = .RoceSelectiveNack hdr) (trimmed : hdr.reason ≠ .Missing)
      (arrival : NackArrives p.conf H hdr now stop)
      (step : (NsccSpec.nack p.conf p.control now stop (reason hdr) hdr.retransmission (SelectiveProof.nackOf r hdr) q).map
        NsccProof.onClock = some (q', ⟨o.superseded.map (·.val), o.deadline.map (·.val)⟩)) : Feedback p stop now H r packet o q q'

def Replied (p : Pair) (stop now : Nat) (u : MachineState Rows) (gens : List image.FlowGeneratorState)
    (stages : Records) (packet : image.PacketDescriptor) (o : Reaction) (H : Nscc.Sent) (at_ : Nat)
    (r : image.RoceGenerator) (q : NsccSpec.Sender) : Prop :=
  ∃ budget' q', Installed p stop u gens stages o.toRenewal H budget' (max at_ now) q' ∧
    Feedback p stop now H r packet o q q' ∧ o.tick.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer

/-- The actual data descriptor, serialization end and timers of the
    selected turn, together with the new history. -/
def Issued (p : Pair) (stop : Nat) (now : U64) (u : MachineState Rows) (gens : List image.FlowGeneratorState)
    (stages : Records) (link : image.LinkDescriptor) (o : Shipment) (H : Nscc.Sent) (budget at_ : Nat)
    (q : NsccSpec.Sender) : Prop :=
  Serves q at_ now.val stop ∧
  ∃ (ord : Nat) (packet : roce.RoceEmission) (end_ : Nat) (q' : NsccSpec.Sender),
    Installed p stop u gens stages o.new ((ord, now.val) :: H) (budget + packet.bytes.val) end_ q' ∧
    NsccSpec.frame p.conf p.control now.val end_ stop q = some (q', RoceProof.emission packet, o.new.deadline.map (·.val)) ∧
    o.packet = ⟨packet.payload, p.flow, packet.bytes, false, .RoceData ⟨packet.psn, now, packet.retransmission⟩⟩ ∧
    Names p.conf ((ord, now.val) :: H) packet.psn.val now.val packet.retransmission ∧
    end_ = now.val + serializationTimeNs packet.bytes.val link.rate_bps.val ∧
    o.new.tick.map (·.val) = q'.recovery.pacer.due

end DispatchProof.OnSpec.Nscc
