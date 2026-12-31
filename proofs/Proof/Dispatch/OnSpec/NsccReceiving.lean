import Proof.Dispatch.OnSpec.NsccDelivery
import Proof.Dispatch.OnSpec.StageRun

/-! # Delivery by both choices of the host handler -/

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
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}
open RustTime.roce_selective (RoceSelectiveReceiverState)
open SelectiveProof (receiverState)

variable {table : HostSelectiveRoceState} {i : Usize} {r : RoceSelectiveReceiverState}
    {packet : image.PacketDescriptor} {hdr : image.RoceDataHeader}
variable {swift : Bool}

private theorem takes (branch : handler arm = (NodeKind.host, EventProof.kind a.kind))
    (call : Start.ranBodies swift run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (remote : a.kind = .RemoteArrival) (brought : Brings run.values.content a packet)
    (plain : dated packet.kind = false) (otherKind : falconPacket packet.kind = false) {k : HostArm.Kind} (right : ∀ hpcc, k.takes hpcc packet input.privateState.rest.state) :
    ∃ hpcc plan timer, k.replies hpcc run.values.content run.values.carried .host input a plan timer ∧
      Follows input a mark seq.val plan res timer := by
  have is : arm = .HostRemoteArrival := by
    rw [remote] at branch
    cases arm <;> first | rfl | cases branch
  subst arm
  have serves : ∃ hpcc plan timer, hostReplies hpcc run.values.content run.values.carried .host input a plan timer ∧
      Follows input a mark seq.val plan res timer := by
    cases swift with
    | false =>
      obtain ⟨⟨_, _, _, _, _, _, plan, timer, answer⟩, _⟩ := call
      exact ⟨_, plan, timer, answer.does, answered_follows answer⟩
    | true =>
      obtain ⟨⟨_, _, _, _, _, _, plan, timer, answer⟩, _⟩ := call
      obtain ⟨other, came, does⟩ := answer.does
      obtain rfl := brought.once came
      refine ⟨false, plan, timer, ?_, answered_follows answer⟩
      cases eq : packet.kind <;> rw [eq] at does plain otherKind <;> first | exact does | (cases plain; done) | cases otherKind
  obtain ⟨hpcc, plan, timer, ⟨got, does⟩, follows⟩ := serves
  obtain ⟨_, came, pick⟩ := Kind.brings does
  obtain rfl := brought.once came
  obtain rfl := Kind.takes_once (right hpcc) pick
  exact ⟨_, _, _, does, follows⟩

structure ReceiverSteps (run : Setting HeapT M A Y) (p : Pair) (h : Book) (a : Raw) (mark : Bool) (seq : U64)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  data : ∀ {packet hdr table i r}, a.kind = .RemoteArrival → Brings run.values.content a packet → packet.flow = p.flow →
    packet.kind = .RoceData hdr → input.privateState.rest.state.roce_selective = some table → Selects table packet.flow i r →
    Delivered p h.copies a input res.nextState table i r packet hdr
  trimmed : ∀ {packet hdr}, a.kind = .RemoteArrival → Brings run.values.content a packet → packet.flow = p.flow →
    packet.kind = .RoceTrimmed hdr →
    Names p.conf h.copies hdr.psn.val hdr.sent_time_ns.val hdr.retransmission ∧
    TrimmedSegment run.net run.values.content a mark seq.val input res ∧
    res.nextState.privateState.rest.state.roce_selective = input.privateState.rest.state.roce_selective

theorem AtCall.receiving (c : AtCall run p m u h id slot a mark input res)
    (branch : handler arm = (NodeKind.host, EventProof.kind a.kind))
    (call : Start.ranBodies swift run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    ReceiverSteps run p h a mark seq input res where
  data := by
    intro d hdr table i r remote came own kind has picked
    obtain ⟨_, _, _, does, fired⟩ := takes (k := .selectiveData) branch call remote came (by rw [kind]; rfl) (by rw [kind]; rfl)
      (fun _ => ⟨⟨_, kind⟩, table, i, r, has, picked⟩)
    exact c.delivered remote came own kind has picked does fired
  trimmed := by
    intro d hdr remote came own kind
    obtain ⟨_, _, _, does, fired⟩ := takes (k := .header) branch call remote came (by rw [kind]; rfl) (by rw [kind]; rfl) (fun _ => ⟨_, kind⟩)
    have names := c.arrived remote came own
    rw [kind] at names
    refine ⟨names, trimmed_segment c.now does fired, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    rw [fired.state]; rfl

end DispatchProof.OnSpec.Nscc
