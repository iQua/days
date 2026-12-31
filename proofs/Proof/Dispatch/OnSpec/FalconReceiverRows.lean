import Proof.Dispatch.OnSpec.FalconAdvance

/-! # What authorizes the next delayed ACK

A packet still on the wire at the cut is a possible source. A packet
sent later comes from a sender which was not finished at the cut. The
ACK timer only retains or removes an existing obligation. -/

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

variable {rx rx' : falcon.FalconReceiver}

theorem ack_source (told : Told net content a) (brings : Brings content a d) {header}
    (kind : d.kind = .FalconData header) : AckSource net d.flow := by
  have arrived := told _ brings
  have shape : (factsOf d).kind = .data := by change kindOf d.kind = _; rw [kind]; rfl
  have tag : (factsOf d).falcon = true := by change falconPacket d.kind = _; rw [kind]; rfl
  rw [Facts.intact (by rw [shape]; decide)] at arrived
  rcases arrived with ⟨⟨p, mem, eq⟩, _⟩ | ⟨_, _, fits⟩
  · refine .inr ⟨p, mem, (Facts.original_flow net _).symm.trans (congrArg Facts.flow eq), ?_, ?_⟩
    · have data := (congrArg Facts.kind eq).trans shape
      rw [Facts.original_kind] at data
      unfold forward
      apply decide_eq_true
      split at data
      · exact .inr ‹_›
      · exact .inl data
    · have falcon := (congrArg Facts.falcon eq).trans tag
      unfold Facts.original at falcon
      split at falcon <;> exact falcon
  · dsimp only at fits
    rw [shape] at fits
    obtain ⟨s, mem, g, gen, flow, on, _, _, _, falcon⟩ := fits
    exact .inl ⟨s, mem, g, gen, flow, .inl on, falcon.trans tag⟩

open Sizes in
private theorem acknowledged :
    Holds (falcon.acknowledge rx false) fun t => t.2.ack_due_ns = none := by
  unfold falcon.acknowledge
  refine Holds.bind fun _ _ => ?_
  refine Holds.pair ?_
  follow
  all_goals rfl

open Sizes in
theorem ack_keeps {out} (call : falcon.on_ack_timer rx now = ok (out, rx')) :
    rx'.ack_due_ns = rx.ack_due_ns ∨ rx'.ack_due_ns = none := by
  have ran : Holds (falcon.on_ack_timer rx now)
      (fun t => t.2.ack_due_ns = rx.ack_due_ns ∨ t.2.ack_due_ns = none) := by
    unfold falcon.on_ack_timer
    follow
    all_goals first | exact .inl rfl | exact .inr (acknowledged _ ‹falcon.acknowledge _ _ = ok _›)
  exact ran _ call

/-- The last write of the receiver arm changes just its armed bit. -/
theorem rx_update (put : RxUpdate f stop rx rx' ends ends') :
    receiverAt ends f = some rx ∧ FalconProof.PutReceiver f (armedReceiver rx' stop) ends ends' := by
  obtain ⟨_, one, two⟩ := put
  refine ⟨one.changed.1, fun g => ?_, fun g => ?_, two.changed.2.swift.trans one.changed.2.swift⟩
  · rw [two.changed.2.receivers, one.changed.2.receivers]
    split <;> rfl
  · exact (two.changed.2.senders g).trans (one.changed.2.senders g)

abbrev Planned (run : Setting HeapT M A Y) (u : MachineState Rows) (id slot : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) (plan : Plan HostArm.Kept) : Prop :=
  After run u id slot res input.privateState.rest.state.generators.val plan.rest.state.generators.val
    plan.rest.state.swift_receivers plan.waiting

theorem Planned.fed {sel side flow step} {index : stage_index.HostStageSlot} {board : Board} {ms : List Begun}
    (first : Planned run u id slot input res plan)
    (starts : Feeds net node now sel side flow step (tablesOf (boardAfter input plan index)) ms (tablesOf board)) :
    Planned run u id slot input res (withStarts plan index board ms) :=
  ⟨Attempts.starts first.timers starts, Updated.beside first.updated (beside_feeds starts).1, first.receiver⟩

namespace AtHost

variable (c : AtHost run m u id slot a mark input res)
include c

theorem follows (call : Follows input a mark seq plan res timer)
    (after : Planned run u id slot input res plan) : Host run u id res.nextState.privateState.rest.state := by
  apply c.after
  rw [call.rest, call.waiting]
  exact after

theorem receive (off : a.kind ≠ .RetransmissionTimeout)
    (put : RxUpdate f stop rx rx' input.privateState.rest.state.swift_receivers ends)
    (why : AckSource run.net f ∨ (rx'.ack_due_ns = rx.ack_due_ns ∨ rx'.ack_due_ns = none)) :
    After run u id slot res input.privateState.rest.state.generators.val
      input.privateState.rest.state.generators.val ends q := by
  obtain ⟨here, update⟩ := rx_update put
  refine c.unchanged off update.senders ?_
  intro g r found
  rw [update.receivers] at found
  split at found
  · rename_i same
    subst g
    cases found
    obtain ⟨home, support⟩ := c.old.receives _ _ here
    refine ⟨home, ?_⟩
    intro d mem due
    have eq : (armedReceiver rx' stop).ack_due_ns = rx'.ack_due_ns := by unfold armedReceiver; split <;> rfl
    rw [eq] at mem
    rcases why with source | keep | none'
    · exact source
    · exact support d (keep ▸ mem) due
    · rw [none'] at mem; cases mem
  · exact c.old.receives g r found

theorem held_ack (time : a.kind = .PacingTimer) (does : falconAck run.image .host input a plan)
    (call : Follows input a mark seq plan res) : Host run u id res.nextState.privateState.rest.state := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, put, _, _, tick, _, rfl, rfl⟩, rfl⟩ := does
  exact c.follows call (c.receive (by simp [time]) put (.inr (ack_keeps tick)))

theorem arrived {label} (remote : a.kind = .RemoteArrival)
    (does : falconDataReplies run.values.content label .host input a plan timer)
    (call : Follows input a mark seq plan res timer) : Host run u id res.nextState.privateState.rest.state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, came, kind, put, _, _, _, _, index, made, arrived, rfl, _⟩ := does
  rw [c.current.now.occurs.image] at arrived
  have source := ack_source (c.current.heeds.told remote) came kind
  have feeds := arrived.feeds (hosted_after c.current.now c.p.one c.p.first.stages.joined index
    (by rw [made]; rfl) (by rw [made]; rfl)) (by rw [made]; exact c.current.stands.senders) rfl
  apply c.follows call
  apply Planned.fed _ feeds
  rw [made]
  exact c.receive (by simp [remote]) put (.inl source)

end AtHost

end DispatchProof.OnSpec.Falcon
