import Proof.Dispatch.OnSpec.FalconSupports

/-! # One step of the prefix invariant

A stage start can follow an endpoint update in the same call. We
require the pending event only for an arm that is visible at the end
of the call. The final lookup follows from the fixed sender table. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}


open Protocols
variable {tx tx' : falcon.FalconSender} {ends ends' : Option image.SwiftHostReceivers}
  {k stop : Nat} {h' : image.FalconHandle} {f : event.FlowId} {time : U64}
  {owner : NodeDescriptor} {node : event.NodeId}

structure AtHost (run : Setting HeapT M A Y) (m u : MachineState Rows) (id slot : Nat) (a : Raw) (mark : Bool)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  p : Premises run
  basis : Attempts.Basis run
  pins : FalconPins run.net run.values.loaded
  step : Crossing run m (hostFrame id slot a mark input res) u
  least : IsLeastEligible (FelSpec.Eligible run.image.stopTimeNs run.d.cut) (wire a mark) m.pending
  action : TimerAction run.image ⟨id, .host, slot⟩ (wire a mark) input res
  current : Input run slot a input
  old : Host run m id input.privateState.rest.state
  valid : senderTimersValid run.image ⟨id, .host, slot⟩ input = true
  one : (input.privateState.rest.state.generators.val.map (·.flow)).Nodup

/-- The lookup that must still be visible if a sender's carrier is to be kept. -/
def Armed (r : Setting HeapT M A Y) (id slot : Nat) (res : TransitionResult Rows .host)
    (g : image.FlowGeneratorState) (h : image.FalconHandle) : Prop :=
  r.image.armedTimer ⟨id, .host, slot⟩ res.nextState g.flow.val = falconArm h.pacing_timer_payload h.timer_ns

def Updated (r : Setting HeapT M A Y) (u : MachineState Rows) (id slot : Nat)
    (res : TransitionResult Rows .host) (gs : List image.FlowGeneratorState) (ends : Option image.SwiftHostReceivers) : Prop :=
  ∀ {i : Nat} {g}, gs[i]? = some g → ∀ {h}, g.kind = .Falcon h → Armed r id slot res g h →
    ∃ tx, senderAt ends g.flow = some tx ∧ Sender u id r.net.stop_time_ns.val g h tx

theorem Updated.beside (first : Updated run u id slot res gs ends)
    (beside : Beside now gs hs stages stages') : Updated run u id slot res hs ends := by
  intro j g at' h tag armed
  rcases beside j g h at' tag with ⟨was, _⟩ | ⟨g₀, h₀, was, kind, _, _, rfl⟩
  · exact first was tag armed
  · cases image.FlowGeneratorKind.Falcon.inj tag
    obtain ⟨tx, read, good⟩ := first was kind armed
    exact ⟨tx, read, good.stream, good.bound, nofun, good.clock, good.alarm⟩

def Safe (id : Nat) (a : Raw) (mark : Bool) (h : image.FalconHandle) : Prop :=
  ∀ time, h.timer_ns = some time → ¬Carrier id h.pacing_timer_payload.val time.val (wire a mark)

theorem Safe.other (off : a.kind ≠ .RetransmissionTimeout) : Safe id a mark h := by
  intro time eq hit
  exact off (kind_injective hit.2.1)

namespace AtHost

variable (c : AtHost run m u id slot a mark input res)
include c

theorem owns (changes : Attempts.Origin input.privateState.rest.state.generators.val
    res.nextState.privateState.rest.state.generators.val res.nextState.privateState.waiting) :
    Attempts.Own run.image run.net res.nextState.privateState.rest.state.generators.val := by
  obtain ⟨x, sync⟩ := c.step.result
  have eq : u.localState ⟨id, .host, slot⟩ = res.nextState := c.step.here
  rw [← eq] at changes ⊢
  intro f p held
  exact Attempts.Own.next c.old.owns c.basis sync c.step.member changes held

theorem finish (changes : Attempts.Origin input.privateState.rest.state.generators.val
    res.nextState.privateState.rest.state.generators.val res.nextState.privateState.waiting)
    (send : Updated run u id slot res res.nextState.privateState.rest.state.generators.val
      res.nextState.privateState.rest.state.swift_receivers)
    (rx : Receivers run.net id res.nextState.privateState.rest.state.swift_receivers) :
    Host run u id res.nextState.privateState.rest.state := by
  have next : Attempts.Own run.image run.net res.nextState.privateState.rest.state.generators.val := c.owns changes
  obtain ⟨x, sync⟩ := c.step.result
  have mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes := c.step.member
  have eq : u.localState ⟨id, .host, slot⟩ = res.nextState := c.step.here
  have there := occurs sync mem
  rw [eq] at there
  have named := c.basis.named c.p.one mem there next
  exact ⟨next, fun {_ _} pos {_} kind => send pos kind (lookup c.basis named.single pos kind), rx⟩

theorem pin (at' : input.privateState.rest.state.generators.val[i]? = some g) (tag : g.kind = .Falcon h) :
    FalconOwner run.image id g.flow h.pacing_timer_payload ∧
    ∃ d, run.values.loaded h.pacing_timer_payload.val = some d ∧ d.2.kind = .FalconPacingTimer := by
  have now := c.current.now
  obtain ⟨s, first⟩ := now.host
  obtain ⟨g₀, before, fixed⟩ := now.fixed_at first at'
  obtain ⟨h₀, kind⟩ := fixed_falcon fixed tag
  have eq : h₀.pacing_timer_payload = h.pacing_timer_payload := by
    simp only [fixedOf, tag, kind, Prod.mk.injEq, Transport.falcon.injEq] at fixed
    exact fixed.2.1
  refine ⟨owner_of c.p c.basis c.step.member now (List.mem_of_getElem? at') tag, ?_⟩
  rw [← eq]
  exact c.pins _ (List.mem_of_getElem? first) _ (List.mem_of_getElem? before) _ kind

theorem safe (off : OtherTimer run a) (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (tag : g.kind = .Falcon h) : Safe id a mark h := by
  intro t _ hit
  obtain ⟨who, loaded⟩ := c.pin at' tag
  have same : a.payload.val = h.pacing_timer_payload.val := hit.2.2.1
  apply off.1 (kind_injective hit.2.1)
  unfold TimedBy HostArm.Ticks
  rw [same]
  exact ⟨who.kind, loaded⟩

theorem stays (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (tag : g.kind = .Falcon h) (off : Safe id a mark h) (endpoints : senderAt ends g.flow =
      senderAt input.privateState.rest.state.swift_receivers g.flow)
    (post : Armed run id slot res g h) :
    ∃ tx, senderAt ends g.flow = some tx ∧ Sender u id run.net.stop_time_ns.val g h tx := by
  obtain ⟨tx, found, old⟩ := c.old.sends at' tag
  have clock : Deadline tx h.timer_ns a.key.time_ns.val run.net.stop_time_ns.val :=
    old.deadline (earlier c.least) c.step.live rfl
  refine ⟨tx, endpoints.trans found, old.stream, old.bound, old.covered, ⟨_, c.step.later, clock⟩, ?_⟩
  intro d same
  have before := lookup (id := id) (slot := slot) c.basis c.one at' tag
  unfold Armed at post
  rw [same] at before post
  exact Ringing.kept (frame := hostFrame id slot a mark input res) (f := g.flow.val) (old.alarm _ same)
    c.step c.action c.valid before post (off d same)

theorem apart (off : OtherTimer run a)
    (effect : Apart a.key.time_ns input.privateState.rest.state res.nextState.privateState.rest.state q
      res.nextState.privateState.waiting) : Host run u id res.nextState.privateState.rest.state := by
  refine c.finish effect.timers (Updated.beside ?_ effect.beside) ?_
  · intro j g at' h kind post
    exact c.stays at' kind (c.safe off at' kind) (by unfold senderAt; rw [effect.ends]) post
  · intro f r here
    apply c.old.receives f r
    unfold receiverAt at here ⊢
    rwa [effect.ends] at here

end AtHost

end DispatchProof.OnSpec.Falcon
