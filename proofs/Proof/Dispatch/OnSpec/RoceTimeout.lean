import Proof.Dispatch.OnSpec.Senders
import Proof.Dispatch.TcpTimeoutArm

/-! # The retransmission timeout of a Go-back-N sender -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **A timeout of a Go-back-N sender.** `TimedOutOnSpec` is the step of the specification: the pair goes back to its
    oldest unacknowledged byte. A parked pair that waits for nothing leaves the list of the link (`released`). Nothing
    else changes. -/
def RoceTimeout (net : image.SimulationImage) (a : Raw) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (flow : event.FlowId) (position : Usize) (g : image.FlowGeneratorState) (r r' : image.RoceGenerator) (new : Renewal)
    (cls : U8) (parked : Option Usize),
    k.state.generators.val[position.val]? = some g ∧ g.flow = flow ∧ g.kind = .Roce r ∧
    scalar.image_flow_priority net flow = ok (.Ok cls) ∧ TimedOutOnSpec net.stop_time_ns g r a new ∧
    new.generator.kind = .Roce r' ∧ HostArm.released k.state.pfc cls parked = ok new.pfc ∧
    res.nextState.privateState.rest = { k with state := { k.state with
      generators := k.state.generators.set position new.generator, pfc := new.pfc } } ∧
    res.nextState.serviceQueue = input.serviceQueue ∧ res.children = Alarm.sends a seq (Alarm.timers new.tick new.deadline)

/-- **A pair whose timer is out of date** ignores it. -/
def Expired (im : SimulationImage Rows) (a : Raw) (input : RoleState Rows .host) : Prop :=
  ∃ (position : Usize) (g : image.FlowGeneratorState) (r : image.RoceGenerator),
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow.val = tokenFlow im a ∧
    g.kind = .Roce r ∧ RoceProof.expires g r a = false

/-- **Each timer of a Go-back-N sender is a timeout of the specification**, or it is out of date and nothing changes. The
    other queue pairs have rows of their own. -/
theorem roce_timeout {net : image.SimulationImage} {image : SimulationImage Rows} {h : model.TransitionHandler} {a : Raw} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host}
    {res : TransitionResult Rows .host} (now : OccursAt net slot input.privateState.rest) (all : Senders net ⟨id, .host, slot⟩ input)
    (call : Alarm.Alarms image (Renews (tokenFlow image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    RoceTimeout net a seq input res ∨ Expired image a input ∧ res.nextState.privateState.rest = input.privateState.rest ∨
      OtherPair input.privateState.rest (tokenFlow image a) := by
  obtain ⟨_, _, kind, _, _, _, _, _, _, rest, ops, last, out, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨flow, position, i, g, new, carried, index, first, at', step, how⟩ := renews
  have own : g.flow = flow := now.occurs.named index first at'
  have token : g.flow.val = tokenFlow image a := by rw [own]; exact carried
  have mem := List.mem_of_getElem? at'
  rcases step with ⟨none', step⟩ | step | step | step
  · have bare : Bare input.privateState.rest.state.roce_selective g.flow := by
      rw [own]
      unfold Bare scalar.selective.find_sender_mut
      cases is : input.privateState.rest.state.roce_selective with
      | none => exact ⟨_, rfl⟩
      | some s => dsimp only; rw [none' s is, bind_ok]; exact ⟨_, rfl⟩
    have ⟨r, is, how'⟩ := step
    cases new with
    | none =>
      obtain ⟨rfl, rfl⟩ := how
      rw [RoceProof.live_timeout_refines, ok.injEq] at how'
      exact .inr (.inl ⟨⟨position, g, r, at', token, is, how'⟩, rfl⟩)
    | some new =>
      obtain ⟨rfl, rfl⟩ := how
      obtain ⟨spec, r', is', _⟩ := (all.good now mem is bare).expires is own step
      obtain ⟨_, cls, _, _, _, _, _, parked, _, class', _, _, _, free, kept, _⟩ := how'
      refine .inl ⟨flow, position, g, r, r', new, cls, parked, at', own, is, now.occurs.image ▸ class', now.occurs.image ▸ spec, is', free, ?_, rfl, rfl⟩
      exact congrArg (fun s => ({ input.privateState.rest with state := { input.privateState.rest.state with
        generators := input.privateState.rest.state.generators.set position new.generator, pfc := new.pfc, roce_selective := s } } :
        HostArm.Kept)) kept
  · obtain ⟨r, s, back, is, found, _⟩ := step
    refine .inr (.inr ⟨g, mem, token, fun ⟨_, _, bare⟩ => ?_⟩)
    obtain ⟨back', bare⟩ := bare
    rw [own] at bare
    have := same (found.symm.trans bare)
    simp at this
  all_goals
    obtain ⟨_, is, _⟩ := step
    exact .inr (.inr ⟨g, mem, token, fun ⟨_, other, _⟩ => by cases is.symm.trans other⟩)

end DispatchProof.OnSpec
