import Proof.Dispatch.OnSpec.Senders
import Proof.Dispatch.RoceFeedback

/-! # An acknowledgment or a NACK at a Go-back-N sender

`roce_ack` says that the step is the one of the specification: the rate controller applies its instants up to now, the
window of the pair moves or the pair goes back, the timer and the pacer are armed again, and an echo of a CE mark cuts
the rate. The link of the host then takes the answer of the pair. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **An acknowledgment or a NACK at a Go-back-N sender.** `AckedOnSpec` is the step of the specification. No packet
    joins the queue, and no other sender changes. -/
def RoceAck (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ (packet : image.PacketDescriptor) (header : image.RoceAckHeader) (nack : Bool) (cls : U8) (position : Usize)
    (g : image.FlowGeneratorState) (r : image.RoceGenerator) (out : Reaction) (plan : Plan HostArm.Kept),
    Brings content a packet ∧ Says packet.kind header nack ∧ input.privateState.rest.state.generators.val[position.val]? = some g ∧
    g.flow = packet.flow ∧ g.kind = .Roce r ∧ Bare input.privateState.rest.state.roce_selective g.flow ∧ scalar.image_flow_priority net packet.flow = ok (.Ok cls) ∧
    AckedOnSpec net.stop_time_ns cls header nack input.privateState.rest.state.pfc position g r a out ∧
    plan = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                generators := input.privateState.rest.state.generators.set position out.generator, pfc := out.pfc } }
             wake := input.privateState.wake, waiting := input.privateState.waiting, join := ⟨false, [], [], [], input.serviceQueue⟩
             ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns, ends := some .Feedback } ∧
    Follows input a mark seq plan res (out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩)

/-- **Each acknowledgment and each NACK at a Go-back-N sender is a step of the specification**, in a run without stages. -/
theorem roce_ack {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {id slot : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (flat : Unstaged net) (separate : Edges.Separate net) (now : OccursAt net slot input.privateState.rest)
    (told : Told net content a) (all : Senders net ⟨id, .host, slot⟩ input)
    (does : roceReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) : RoceAck net content a mark seq input res := by
  obtain ⟨packet, header, nack, cls, position, i, g, out, c, ms, first, brought, spoken, index, finds, at', class', step, rfl, starts,
    rfl, rfl⟩ := does
  have same := now.occurs.image
  have flow : g.flow = packet.flow := now.occurs.named index finds at'
  have plain := told.cumulative separate brought (n := header.acknowledgment.val)
    (by rw [spoken]; cases nack <;> rfl) (by unfold edgeOf; rw [spoken]; cases nack <;> rfl)
  have ⟨r, _, _, _, _, kind, _⟩ := step
  have good := all.good now (List.mem_of_getElem? at') kind (flow ▸ now.bare _ plain)
  obtain ⟨spec, _⟩ := good.reacts kind step
  obtain ⟨rfl, rfl⟩ := unstaged_follows (now.unstaged flat) rfl starts
  rw [withStarts_quiet index rfl] at follows
  rw [same] at spec class'
  exact ⟨packet, header, nack, cls, position, g, r, out, _, brought, spoken, at', flow, kind, flow ▸ now.bare _ plain, class', spec, rfl, follows⟩

end DispatchProof.OnSpec
