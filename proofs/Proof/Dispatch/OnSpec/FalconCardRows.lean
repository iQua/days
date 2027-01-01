import Proof.Dispatch.OnSpec.FalconAdvance

/-! # The card either takes a queued packet or lets one sender build a frame -/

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

open ServiceProof
variable {o : Shipment} {link : image.LinkDescriptor} {place : Usize} {token : event.PayloadId}
  {class' : U8} {count : U64} {port : Option image.HostPfcState} {model : SimulationImage Rows}
  {write : U64 → image.PacketDescriptor → image.PacketDescriptor} {marks : Mark}
  {target front due dest next : U64}

namespace AtHost

variable (c : AtHost run m u id slot a mark input res)
include c

theorem frame_sent {hop : TimeProof.Hop}
    (turn : SenderTurn run write a seq input res place class' link g count token o port hop target)
    (kind : g.kind = .Falcon h) :
    After run u id slot res input.privateState.rest.state.generators.val
      (input.privateState.rest.state.generators.val.set place.val o.new.generator) o.ends q := by
  obtain ⟨_, call⟩ := turn.builds
  have frame := frame_endpoint (o := o) kind c.early call
  obtain ⟨tx, tx', sent, h', loaded, put, step, packet, flow, _, status, settled⟩ := frame.emits
  have old := c.start turn.sender kind put.changed.1
  obtain ⟨_, bounded⟩ := old.bound
  have bound := (bounded.frame step).1
  have tokenEq := turn.owned
  simp only [scalar.card.token, kind, ok.injEq, Option.some.injEq] at tokenEq
  have post : Posted id res token o.new.deadline := by
    obtain ⟨_, _, _, _, _, _, children⟩ := turn.children
    refine Posted.asks (a := a) (seq := seq.val) (tick := o.new.tick) c.step.owner ?_
    rw [children]
    exact fun _ mem => List.mem_append_left _ mem
  have early : a.kind ≠ .RetransmissionTimeout := by simp [turn.ready]
  have eq : (untraced (asking input.privateState.rest.net count a.target a g.flow class' false)).stop_time_ns =
      run.net.stop_time_ns := congrArg image.SimulationImage.stop_time_ns c.current.now.occurs.image
  rw [eq] at settled
  refine c.advance turn.sender kind old (.other early) put.changed.2 settled rfl
    (.inr ⟨rfl, .other early⟩) flow ?_ bound ?_ ?_
  · rw [settled.handle]
    exact (frame_bytes step).1.trans old.stream
  · intro idle
    cases status.symm.trans idle
  · rw [tokenEq]
    exact post

theorem turn (turn : HostTurns run stamped a seq input res) : Host run u id res.nextState.privateState.rest.state := by
  obtain ⟨place, _, _, g, _, _, o, _, _, _, turn, effect⟩ := turn
  cases effect with
  | ordinary other left same =>
    have plain := pair_other left.stands.pair
    apply c.apart (q := input.privateState.waiting) (by simp [OtherTimer, turn.ready])
    rw [turn.state.2]
    exact Apart.set turn.sender plain.1 (.no plain.2) (by simp [HostArm.Kept.sends]) rfl
      (congrArg FalconProof.endsOf same.2) (.refl _)
  | falcon kind =>
    apply c.after
    rw [turn.state.2]
    simp only [HostArm.Kept.sends, alloc.vec.Vec.set_val_eq]
    exact c.frame_sent turn kind

theorem wake (call : Wakes run.image stamped (pathsOf run.values.chosen) (writing stamped run.port) arm
    (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Host run u id res.nextState.privateState.rest.state := by
  rcases call with ⟨_, call⟩ | ⟨_, call⟩
  · exact c.turn (turns_of stamped_writes c.current.now (fun pos => c.current.stands.senders.waits pos) call)
  have one := serves_host call
  obtain ⟨priv, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one one).mp call
  change priv.layout = none at one
  simp only [idleFrame, Private.spend, one] at pick
  have off : a.kind ≠ .RetransmissionTimeout := by simp [ready]
  split at pick
  · obtain ⟨_, rfl⟩ := pick
    exact c.quiet off rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
    exact c.quiet off rfl rfl

end AtHost

end DispatchProof.OnSpec.Falcon
