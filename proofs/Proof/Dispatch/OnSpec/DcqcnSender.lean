import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.ArrivalLaws
import Proof.Dispatch.Paces

/-! # The two steps of a DCQCN source

The source is the reaction point of DCQCN. A notification cuts its rate, and its tick raises the rate and sends a packet
when the credit allows it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **A notification at a DCQCN source.** `FeedbackRefines` is the step of the specification. Nothing else changes. -/
def DcqcnCnp (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ (packet : image.PacketDescriptor) (header : image.DcqcnCnpHeader) (position : Usize) (g g' : image.FlowGeneratorState)
    (d : image.DcqcnGenerator) (trace : Option dcqcn.DcqcnTransitionRecord),
    Brings content a packet ∧ packet.kind = .DcqcnCnp header ∧
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧ g.kind = .Dcqcn d ∧
    DcqcnProof.FeedbackRefines a a.target packet.flow g d (.Ok trace) g' ∧
    Follows input a mark seq (quietly input (resend input.privateState.rest position g')) res

/-- **Each notification at a DCQCN source is a step of the specification**, in a run without stages. -/
theorem dcqcn_cnp {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {id slot : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (now : OccursAt net slot input.privateState.rest) (all : Senders net ⟨id, .host, slot⟩ input)
    (does : cnpReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) : DcqcnCnp content a mark seq input res := by
  obtain ⟨header, packet, i, position, g, g', trace, brought, kind, index, finds, at', step, rfl, rfl⟩ := does
  obtain ⟨d, is⟩ := noticed step
  obtain ⟨limit, _, admitted⟩ := all.fed now (List.mem_of_getElem? at') is
  exact ⟨packet, header, position, g, g', d, trace, brought, kind, at', now.occurs.named index finds at', is, cnp_spec admitted step,
    follows⟩

/-- **A tick of a DCQCN source.** `Refined` is the tick of the specification: the controller takes its instants up to now,
    the source gets the credit of one interval, and it sends the packet that the timer names if the credit pays for it. The
    new state names the next tick. -/
def DcqcnTick (net : image.SimulationImage) (timed : Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) :
    Prop :=
  let k := input.privateState.rest
  ∃ (u : Content) (position : Usize) (g g' : image.FlowGeneratorState) (s : image.DcqcnGenerator) (count next sourced : U64)
    (t : scalar.dcqcn.Tick) (own : Option image.PacketDescriptor) (b : Born),
    timed a.payload.val = some u ∧ k.state.generators.val[position.val]? = some g ∧ g.kind = .Dcqcn s ∧ DcqcnProof.TickDue g s a ∧
    count.val = net.nodes.val.length ∧
    DcqcnProof.Refined a.target count net.stop_time_ns false a u.2 g s k.state.next_payload_seq k.state.sourced_packets none t g' next
      sourced none ∧
    own = (if t.emitted then some u.2 else none) ∧
    b = ⟨{ k.state with generators := k.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced },
      k.segments, [], t.fresh.toList.map (·.id.val), (SourceTick.next a.target t.next).toList ++ readyOps a (idle input) own⟩ ∧
    Follows input a mark seq (takes input a own b) res

/-- **Each tick of a DCQCN source is a step of the specification.** -/
theorem dcqcn_tick {net : image.SimulationImage} {a : Raw} {mark : Bool} {seq : Nat} {id slot : Nat} {input : RoleState Rows .host}
    {res : TransitionResult Rows .host} {u : Content} {position : Usize} {g g' : image.FlowGeneratorState}
    {o : SourceTick.Decision} {next sourced : U64} {timed : Nat → Option Content} (known : timed a.payload.val = some u) (now : OccursAt net slot input.privateState.rest)
    (all : Senders net ⟨id, .host, slot⟩ input) (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (at' : input.privateState.rest.state.generators.val[position.val]? = some g)
    (step : SourceSteps input.privateState.rest.net a u.2 g input.privateState.rest.state.next_payload_seq
      input.privateState.rest.state.sourced_packets o g' next sourced .Dcqcn)
    (follows : Follows input a mark seq (takes input a (if o.1 then some u.2 else none)
      ⟨{ input.privateState.rest.state with
          generators := input.privateState.rest.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced },
        input.privateState.rest.segments, [], o.2.2.1.toList.map (·.id.val),
        (SourceTick.next a.target o.2.1).toList ++ readyOps a (idle input) (if o.1 then some u.2 else none)⟩) res) :
    DcqcnTick net timed a mark seq input res := by
  obtain ⟨count, t, size, run, rfl⟩ := step
  rw [now.occurs.image] at size run
  obtain ⟨s, is⟩ := due run
  have admitted := (all.fed now (List.mem_of_getElem? at') is.1).now (by rw [is.2.2.2]; exact time)
  obtain ⟨_, _, _, _, _, run', spec⟩ := DcqcnProof.tick_refines a.target count net.stop_time_ns false a u.2 g s
    input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets none is admitted
  have eq := same (run.symm.trans run')
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  exact ⟨u, position, g, g', s, count, next, sourced, t, _, _, known, at', is.1, is, size, spec, rfl, rfl, follows⟩

end DispatchProof.OnSpec
