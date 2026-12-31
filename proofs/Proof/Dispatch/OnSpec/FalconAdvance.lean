import Proof.Dispatch.OnSpec.FalconReplace

/-! # The common sender update of a reply, tick, timeout or frame -/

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

structure After (run : Setting HeapT M A Y) (u : MachineState Rows) (id slot : Nat)
    (res : TransitionResult Rows .host) (gs hs : List image.FlowGeneratorState)
    (ends : Option image.SwiftHostReceivers) (q : List Seen) : Prop where
  timers : Attempts.Origin gs hs q
  updated : Updated run u id slot res hs ends
  receiver : Receivers run.net id ends

theorem knows_same (here : senderAt ends f = some tx) : FalconProof.PutSender f tx ends ends where
  senders flow := by split <;> first | rfl | (subst flow; exact here)
  receivers _ := rfl
  swift := rfl

namespace AtHost

variable (c : AtHost run m u id slot a mark input res)
include c

theorem after (post : After run u id slot res input.privateState.rest.state.generators.val
    res.nextState.privateState.rest.state.generators.val res.nextState.privateState.rest.state.swift_receivers
    res.nextState.privateState.waiting) : Host run u id res.nextState.privateState.rest.state :=
  c.finish post.timers post.updated post.receiver

theorem unchanged (off : a.kind ≠ .RetransmissionTimeout)
    (same : ∀ f, senderAt ends f = senderAt input.privateState.rest.state.swift_receivers f)
    (rx : Receivers run.net id ends) :
    After run u id slot res input.privateState.rest.state.generators.val
      input.privateState.rest.state.generators.val ends q :=
  ⟨.same _ _, fun {_ _} at' {_} kind => c.stays at' kind (.other off) (same _), rx⟩

theorem quiet (off : a.kind ≠ .RetransmissionTimeout)
    (gens : res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators)
    (same : res.nextState.privateState.rest.state.swift_receivers = input.privateState.rest.state.swift_receivers) :
    Host run u id res.nextState.privateState.rest.state := by
  apply c.after
  rw [gens, same]
  exact c.unchanged off (fun _ => rfl) c.old.receives

theorem advance {before : image.FalconHandle} {t : scalar.qp.Timers}
    (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (kind : g.kind = .Falcon h) (old : Sender m id run.net.stop_time_ns.val g h tx)
    (hit : Hits run a g)
    (put : FalconProof.PutSender g.flow tx' input.privateState.rest.state.swift_receivers ends)
    (settled : FalconSettled g'' before tx' a.key.time_ns run.net.stop_time_ns t g' h')
    (token : before.pacing_timer_payload = h.pacing_timer_payload)
    (initial : before.timer_ns = none ∨ (before.timer_ns = h.timer_ns ∧ Safe id a mark h))
    (flow : g''.flow = g.flow) (stream : SameStream h' tx') (bound : Window.Bounded tx' k)
    (idle : Idle g'' → FalconCovered tx') (children : Posted id res h.pacing_timer_payload t.timer_ns) :
    After run u id slot res input.privateState.rest.state.generators.val
      (input.privateState.rest.state.generators.val.set i g') ends q := by
  refine ⟨.set at' (.no fun _ tcp => nomatch settled.kind.symm.trans tcp),
    c.replace at' hit settled.kind ?_ ?_ (c.installed at' kind old settled token initial flow stream bound idle children),
    ?_⟩
  · rw [settled.flow, flow, put.senders, ite_eq_left rfl]
  · intro f ne
    rw [put.senders, ite_eq_right ne]
  · intro f r here
    rw [put.receivers] at here
    exact c.old.receives f r here

theorem early : a.key.time_ns.val ≤ input.privateState.rest.net.stop_time_ns.val := by
  rw [c.current.now.occurs.image]
  exact c.step.early

theorem start (at' : input.privateState.rest.state.generators.val[i]? = some g) (tag : g.kind = .Falcon h)
    (read : senderAt input.privateState.rest.state.swift_receivers g.flow = some tx) :
    Sender m id run.net.stop_time_ns.val g h tx := by
  obtain ⟨_, found, good⟩ := c.old.sends at' tag
  cases read.symm.trans found
  exact good

theorem stale (at' : input.privateState.rest.state.generators.val[i]? = some g) (tag : g.kind = .Falcon h)
    (hit : Hits run a g) (off : ¬OnTime a h)
    (rest : res.nextState.privateState.rest = input.privateState.rest) :
    Host run u id res.nextState.privateState.rest.state := by
  apply c.after
  rw [rest]
  refine ⟨.same _ _, ?_, c.old.receives⟩
  intro j gen atG handle kind post
  refine c.stays atG kind ?_ rfl post
  by_cases eq : j = i
  · subst j
    cases atG.symm.trans at'
    cases kind.symm.trans tag
    intro t active carrier
    apply off
    have same : a.key.time_ns = t := UScalar.eq_of_val_eq carrier.2.2.2
    exact ⟨same.symm ▸ active, (UScalar.eq_of_val_eq carrier.2.2.1).symm⟩
  · exact c.safe_ne hit at' atG eq kind

end AtHost

end DispatchProof.OnSpec.Falcon
