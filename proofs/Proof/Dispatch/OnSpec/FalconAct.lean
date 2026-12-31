import Proof.Dispatch.OnSpec.FalconAtCall

/-! # What a call at the source proves about its concrete inputs and outputs -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}
variable {id slot i : Nat} {b b' : Book} {x x' : Phase} {l l' : Listening}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {f : event.FlowId} {d : image.PacketDescriptor}
  {s s' : image.HostState} {k : HostArm.Kept} {owner : NodeDescriptor} {now : U64}

/-- The action starts at the live sender in this cut of the history.
    The two clocks justify the step and its transmission budget. -/
def Acts (run : Setting HeapT M A Y) (p : Pair) (m : MachineState Rows) (b : Book)
    (k : HostArm.Kept) (g : image.FlowGeneratorState) (h : image.FalconHandle)
    (action : Nat → Nat → FalconSpec.Sender → falcon.FalconSender → Prop) : Prop :=
  ∃ T at_ s tx, b.source = .active T at_ s ∧ senderAt k.state.swift_receivers g.flow = some tx ∧
    ¬OnSpec.Dormant k.state.stages.val p.place ∧ Running p run.net.stop_time_ns.val m g h tx T at_ s ∧
    action T at_ s tx

/-- The generator and table after a call, with the next active state
    of the specification and the step that reached it. -/
def SentBy (p : Pair) (stop : Nat) (u : MachineState Rows) (x : Phase) (time : Nat)
    (g : image.FlowGeneratorState) (ends : Option image.SwiftHostReceivers) : Prop :=
  ∃ last s h tx, SendRule p stop time x (.active time last s) ∧ g.flow = p.flow ∧ senderAt ends p.flow = some tx ∧
    Running p stop u g h tx time last s

theorem sent_by {last : Nat}
    (rule : SendRule p stop T x (.active T last sender)) (flow : g.flow = p.flow)
    (moved : FalconProof.Moved g h g' h') (put : FalconProof.PutSender g.flow tx' ends ends')
    (known : Known T stop last g' h' tx' p.config p.power sender) (since : Since u T)
    (busy : Occupied u p.source.id last) : SentBy p stop u x T g' ends' :=
  ⟨_, _, h', tx', rule, by rw [moved.generator]; exact flow,
    by rw [put.senders, flow, if_pos rfl], known, since, busy⟩

theorem SentBy.row (new : SentBy p stop u x T g' ends)
    (place : gs[p.place]? = some g) (live : ¬OnSpec.Dormant stages p.place) :
    ∃ y, SendRule p stop T x y ∧ Sending p stop u y (gs.set p.place g') stages ends := by
  obtain ⟨last, s, h, tx, step, flow, read, post⟩ := new
  exact ⟨_, step, _, _, _, List.getElem?_set_self (List.getElem?_eq_some_iff.mp place).1,
    flow, post.known.stands.kind, read, .active live post⟩

theorem other_place (loc : Located p owner gs) (here : owner = p.source)
    (at' : gs[i]? = some g) (other : g.flow ≠ p.flow) : i ≠ p.place := by
  intro eq
  obtain ⟨z, _, get, own, _⟩ := loc.has here
  rw [eq, get] at at'
  cases at'
  exact other own

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem acts {action : Nat → Nat → FalconSpec.Sender → falcon.FalconSender → Prop}
    (get : input.privateState.rest.state.generators.val[i]? = some g) (flow : g.flow = p.flow) (kind : g.kind = .Falcon h)
    (on : b.source.awake ∨ ¬OnSpec.Dormant input.privateState.rest.state.stages.val i ∨
      h.pacer_armed = true ∨ h.timer_ns.isSome = true)
    (does : ∀ {T at_ s tx}, b.source = .active T at_ s →
      (⟨id, .host, slot⟩ : NodeDescriptor) = p.source →
      senderAt input.privateState.rest.state.swift_receivers g.flow = some tx →
      Running p run.net.stop_time_ns.val m g h tx T at_ s → action T at_ s tx) :
    Acts run p m b input.privateState.rest g h action := by
  obtain ⟨home, rfl⟩ := c.loc.unique get flow
  obtain ⟨_, _, _, _, eq, read, live, current⟩ := (c.old.sending home).active get kind on
  rw [← flow] at read
  exact ⟨_, _, _, _, eq, read, live, current, does eq home read current⟩

theorem sent {gs' stages'}
    (get : input.privateState.rest.state.generators.val[i]? = some g) (flow : g.flow = p.flow)
    (live : ¬OnSpec.Dormant input.privateState.rest.state.stages.val p.place)
    (new : SentBy p run.net.stop_time_ns.val u b.source a.key.time_ns.val g' ends)
    (loc : Located p ⟨id, .host, slot⟩ gs')
    (batch : Beside a.key.time_ns (input.privateState.rest.state.generators.val.set i g') gs'
      input.privateState.rest.state.stages.val stages') :
    ∃ y, SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source y ∧
      Sending p run.net.stop_time_ns.val u y gs' stages' ends := by
  obtain ⟨home, rfl⟩ := c.loc.unique get flow
  obtain ⟨_, step, current⟩ := new.row get live
  obtain ⟨_, last, post⟩ := current.batch loc home c.step.early c.step.later batch.pair rfl
  exact ⟨_, last.follows step, post⟩

end AtCall

end DispatchProof.OnSpec.Falcon
