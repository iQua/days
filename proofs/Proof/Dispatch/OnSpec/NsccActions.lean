import Proof.Dispatch.OnSpec.NsccTurn
import Proof.Dispatch.OnSpec.NsccTimer

/-! # The sender action of each typed host row -/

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
/-- The sender at the start of the action is the very one in the shared
    history. The action determines its concrete new rows and timers. -/
def Acts (p : Pair) (stop : Nat) (m : MachineState Rows) (h : Book) (k : HostArm.Kept) (g : image.FlowGeneratorState)
    (action : Nscc.Sent → Nat → Nat → NsccSpec.Sender → image.RoceGenerator → RoceSelectiveSenderState → Prop) : Prop :=
  ∃ H budget at_ q r s n, h = .active H budget at_ q ∧ Current p stop m k.state.roce_selective g r s n H budget at_ q ∧
    action H budget at_ q r s

/-- These are the sender rows of `OnSpec` and `SwiftOnSpec`. The tick
    and timeout rows include the stage guard. For a turn or a reply the
    guard follows from the choice of the card or the arriving packet. -/
structure SenderSteps (run : Setting HeapT M A Y) (p : Pair) (m u : MachineState Rows) (h : Book)
    (a : Raw) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  turn : ∀ {write seq i cls link g count token o port hop target},
    SenderTurn run write a seq input res i cls link g count token o port hop target →
    Left g.flow input.privateState.rest.state.roce_selective o.new → g.flow = p.flow →
    Acts p run.net.stop_time_ns.val m h input.privateState.rest g fun H budget at_ q _ _ =>
      Issued p run.net.stop_time_ns.val a.key.time_ns u input.privateState.rest.state.generators.val
        input.privateState.rest.state.stages.val link o H budget at_ q
  tick : ∀ {i : Nat} {g cls new}, input.privateState.rest.state.generators.val[i]? = some g → g.flow = p.flow →
    PairTicks (tickContext run.net g.flow a cls) input.privateState.rest.state.roce_selective g new →
    Left g.flow input.privateState.rest.state.roce_selective new → ¬OnSpec.Dormant input.privateState.rest.state.stages.val i →
    Acts p run.net.stop_time_ns.val m h input.privateState.rest g fun H budget at_ q _ _ =>
      Ticked p run.net.stop_time_ns.val a.key.time_ns.val u input.privateState.rest.state.generators.val
        input.privateState.rest.state.stages.val new H budget at_ q
  timeout : ∀ {i : Nat} {g new}, input.privateState.rest.state.generators.val[i]? = some g → g.flow = p.flow →
    PairExpires run.net.stop_time_ns input.privateState.rest.state.roce_selective g a new →
    Left g.flow input.privateState.rest.state.roce_selective new → ¬OnSpec.Dormant input.privateState.rest.state.stages.val i →
    Acts p run.net.stop_time_ns.val m h input.privateState.rest g fun H _ at_ q _ s =>
      Expired p run.net.stop_time_ns.val a.key.time_ns.val u input.privateState.rest.state.generators.val
        input.privateState.rest.state.stages.val new H at_ s.timer_generation.val q
  reply : ∀ {i : Nat} {g packet hops o}, a.kind = .RemoteArrival → Brings run.values.content a packet →
    input.privateState.rest.state.generators.val[i]? = some g → g.flow = packet.flow → g.flow = p.flow →
    PairAnswers run.net packet hops input.privateState.rest.state.roce_selective input.privateState.rest.state.pfc g a o →
    Left g.flow input.privateState.rest.state.roce_selective o.toRenewal →
    Acts p run.net.stop_time_ns.val m h input.privateState.rest g fun H _ at_ q r _ =>
      Replied p run.net.stop_time_ns.val a.key.time_ns.val u input.privateState.rest.state.generators.val
        input.privateState.rest.state.stages.val packet o H at_ r q

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem acts {i : Nat} {action}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (own : g.flow = p.flow)
    (awake : ¬OnSpec.Dormant input.privateState.rest.state.stages.val i)
    (does : ∀ {H budget at_ q r s n}, h = .active H budget at_ q →
      Current p run.net.stop_time_ns.val m input.privateState.rest.state.roce_selective g r s n H budget at_ q →
      (⟨id, .host, slot⟩ : NodeDescriptor) = p.source →
      input.privateState.rest.state.generators.val[p.place]? = some g →
      ¬OnSpec.Dormant input.privateState.rest.state.stages.val p.place → action H budget at_ q r s) :
    Acts p run.net.stop_time_ns.val m h input.privateState.rest g action := by
  obtain ⟨home, rfl, _⟩ := c.loc.unique at' own
  obtain ⟨_, _, _, _, _, _, _, eq, prev⟩ := (c.old.sender home).current at' awake
  exact ⟨_, _, _, _, _, _, _, eq, prev, does eq prev home at' awake⟩

theorem actions : SenderSteps run p m u h a input res where
  turn := by
    intro write seq i cls link g count token o port hop target turn left own
    obtain rfl := Option.some.inj (turn.egress.symm.trans (via_link turn.path))
    have seats := c.now.attended
    rw [← c.now.occurs.image] at seats
    have awake := c.stands.senders.awake turn.sender (taken_waits seats turn.taken turn.sender)
      (fun _ kind => (Sourced.falcon (g := g) kind).other (c.loc.unique turn.sender own).2.2)
    refine c.acts turn.sender own awake fun _ old home at' on =>
      old.frame c.step (c := asking input.privateState.rest.net count a.target a g.flow cls false)
        rfl (by rw [c.now.occurs.image]; rfl) rfl home turn.state.1 at' on turn.frame left ?_
    obtain ⟨mid, due, dest, next, ends, _, children⟩ := turn.children
    let work : ServiceProof.Service := ⟨a, link, o.packet.id, target, o.packet.size_bytes, mid, 0, false⟩
    have finish : (work.done due).wire ∈ res.children := by
      rw [children]; exact List.mem_append_right _ List.mem_cons_self
    rw [← home]
    exact .service c.step finish rfl c.step.owner ends
  tick := by
    intro i g cls new at' own does left awake
    exact c.acts at' own awake fun _ old _ was on => old.tick c.step rfl was on does left
  timeout := by
    intro i g new at' own does left awake
    exact c.acts at' own awake fun _ old _ was on => old.expires c.step rfl was on does left
  reply := by
    intro i g packet hops o remote brought at' same own does left
    have awake := c.heeds.quiet remote _ brought (answers_feedback does) _ _ at' same (answers_pair does)
    exact c.acts at' own awake fun eq old _ was on =>
      old.answers c.step rfl was on same (by have was := c.arrived remote brought; rw [eq] at was; exact was) does left

end AtCall

end DispatchProof.OnSpec.Nscc
