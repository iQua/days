import Proof.Dispatch.OnSpec.FalconAdvance

/-! # The pacing tick, stale timeout and expiry in the host invariant -/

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

namespace AtHost

variable (c : AtHost run m u id slot a mark input res)
include c

theorem pacing {class' : U8} {t : scalar.qp.Timers}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (kind : g.kind = .Falcon h)
    (pace : a.kind = .PacingTimer)
    (tick : scalar.host.pair.tick (tickContext input.privateState.rest.net g.flow a class') g
      (input.privateState.rest.state.roce_selective, input.privateState.rest.state.swift_receivers)
      ⟨none, none⟩ = ok (.Ok t, g', (input.privateState.rest.state.roce_selective,
        input.privateState.rest.state.swift_receivers), ⟨none, none⟩)) :
    After run u id slot res input.privateState.rest.state.generators.val
      (input.privateState.rest.state.generators.val.set i g') input.privateState.rest.state.swift_receivers q := by
  obtain ⟨_, _, _, _, _, _, tx, h', here, settled⟩ := tick_endpoint kind c.early tick
  have old := c.start at' kind here
  change FalconSettled _ _ _ a.key.time_ns input.privateState.rest.net.stop_time_ns _ _ _ at settled
  rw [c.current.now.occurs.image] at settled
  have clock : Deadline tx h.timer_ns a.key.time_ns.val run.net.stop_time_ns.val :=
    old.deadline (earlier c.least) c.least.1 rfl
  have quiet := (Deadline.kept (h := {h with pacer_armed := false}) clock settled).2.2
  obtain ⟨_, bound⟩ := old.bound
  refine c.advance at' kind old (.other (by simp [pace])) (knows_same here) settled rfl
    (.inr ⟨rfl, .other (by simp [pace])⟩) rfl ?_ bound nofun ?_
  · rw [settled.handle]; exact old.stream
  · intro d eq
    cases quiet.symm.trans eq

theorem expiry {t : scalar.qp.Timers}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (kind : g.kind = .Falcon h)
    (hit : Hits run a g) (due : OnTime a h)
    (put : PutTx g.flow tx tx' input.privateState.rest.state.swift_receivers ends)
    (step : falcon.on_timer tx a.key.time_ns = ok tx')
    (settle : scalar.host.falcon.settle g { h with timer_ns := none } tx' a.key.time_ns a.key.time_ns
      input.privateState.rest.net.stop_time_ns = ok (.Ok t, g'))
    (posted : Posted id res a.payload t.timer_ns) :
    After run u id slot res input.privateState.rest.state.generators.val
      (input.privateState.rest.state.generators.val.set i g') ends q := by
  have old := c.start at' kind put.changed.1
  obtain ⟨_, bound⟩ := old.bound
  obtain ⟨h', settled⟩ := settled_of c.early settle
  rw [c.current.now.occurs.image] at settled
  refine c.advance at' kind old hit put.changed.2 settled rfl (.inl rfl) rfl ?_ (bound.timer step)
    (fun idle => timer_covered step (old.covered idle)) ?_
  · rw [settled.handle]
    exact (congrArg Prod.fst (timer_keeps step)).trans old.stream
  · rw [due.2]; exact posted

theorem alarm (call : FalconRings run.image arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Host run u id res.nextState.privateState.rest.state := by
  obtain ⟨_, owner, _, _, _, _, _, _, _, rest, ops, token, _, _, step, _, _, _, _, result⟩ := call
  have out : res.nextState.privateState.rest = rest := by rw [result]; rfl
  have emits' : ∀ e ∈ Alarm.sends a seq.val ops, e ∈ res.children := by
    rw [result]; exact fun _ mem => List.mem_append_left _ mem
  obtain ⟨flow, pos, index, g, h, change, named, _, _, at', own, kind, how, placed⟩ := step
  have hit : Hits run a g := fun _ => (congrArg UScalar.val own).trans named
  cases how with
  | stale _ off =>
    obtain ⟨rfl, _⟩ := placed
    exact c.stale at' kind hit off out
  | tick pace _ tick _ =>
    obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := placed
    apply c.after
    rw [out]
    simp only [alloc.vec.Vec.set_val_eq]
    exact c.pacing at' kind pace tick
  | expire _ due put step settle _ =>
    obtain ⟨rfl, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := placed
    apply c.after
    rw [out]
    simp only [alloc.vec.Vec.set_val_eq]
    exact c.expiry at' kind hit due put step settle (.alarm owner.symm emits')

end AtHost

end DispatchProof.OnSpec.Falcon
