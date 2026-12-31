import Proof.Dispatch.OnSpec.FalconReceiverRows
import Proof.Dispatch.OnSpec.FalconCardRows
import Proof.Dispatch.OnSpec.FalconAlarmRows

/-! # A Falcon reply and the stages it can release -/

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

theorem heard {nodes spray bits hops sel link pos out}
    (remote : a.kind = .RemoteArrival)
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (own : g.flow = d.flow)
    (step : falconHears nodes spray bits input.privateState.rest.state.swift_receivers ends
      run.net d hops sel link pos g a out) (post : Posted id res out.token out.deadline) :
    After run u id slot res input.privateState.rest.state.generators.val
      (input.privateState.rest.state.generators.val.set i out.generator) ends q := by
  obtain ⟨_, _, _, h, _, tx, _, _, tx', _, _, _, _, _, kind, _, put, note, reply, settle, _, rfl⟩ := step
  rw [← own] at put
  have old := c.start at' kind put.changed.1
  obtain ⟨_, bounded⟩ := old.bound
  obtain ⟨n, rfl, _⟩ := RoceProof.note_spec note
  obtain ⟨h', settled⟩ := settled_of c.step.early settle
  obtain ⟨stream, keep⟩ := reply_keeps reply
  have off : a.kind ≠ .RetransmissionTimeout := by simp [remote]
  refine c.advance at' kind old (.other off) put.changed.2 settled rfl (.inr ⟨rfl, .other off⟩)
    rfl ?_ (bounded.replied reply).1 ?_ post
  · rw [settled.handle]; exact stream.trans old.stream
  · intro idle
    have covered := old.covered idle
    rw [keep covered]; exact covered

theorem replies {nodes spray}
    (remote : a.kind = .RemoteArrival)
    (does : heardBy run.values.content run.values.carried (falconHears nodes spray) .host input a plan timer)
    (call : Follows input a mark seq plan res timer) : Host run u id res.nextState.privateState.rest.state := by
  obtain ⟨packet, place, i, g, out, ends, after, token, board, ms, first, _, index, finds, at', heard,
    ⟨_, _, port, _, _, seat, rfl⟩, _, made, starts, rfl, _⟩ := does
  have now := c.current.now
  rw [now.occurs.image] at heard starts
  have posted : Posted id res out.token out.deadline := by
    refine Posted.asks (a := a) (seq := seq.val) (tick := out.tick) c.step.owner ?_
    intro e mem
    rw [call.sends]
    change _ ∈ emits _ _ (first.ops ++ _)
    rw [emits_append]
    apply List.mem_append_left
    rw [made]
    change _ ∈ emits _ _ (reactionOps _ _ _)
    rw [reactionOps, emits_append]
    exact List.mem_append_left _ mem
  have mid : Planned run u id slot input res first := by
    subst made
    simp only [Planned, alloc.vec.Vec.set_val_eq]
    exact c.heard remote at' (now.occurs.named index finds at') heard posted
  obtain ⟨flow, ⟨_, kind⟩, sel, link⟩ := falcon_heard_fields c.step.early heard
  have stands := c.current.stands.senders.others (.set at' (.falcon kind))
  apply c.follows call
  rcases follows_feeds now c.p.one c.p.first.stages.joined index finds at' flow
      (fun _ is => by cases is.symm.trans kind) (by rw [made]) (by rw [made])
      c.current.stands.within stands starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
  · rw [withStarts_quiet (by rw [made]; exact index) (by rw [made])]
    exact mid
  · exact mid.fed feeds

theorem next (step : Interaction run id slot a mark seq input res) :
    Host run u id res.nextState.privateState.rest.state := by
  cases step with
  | beside off _ effect => exact c.apart off effect.1
  | source _ kind does call =>
    apply c.apart (q := incoming input a (run.values.marks a) run.brings) (by simp [OtherTimer, kind])
    rw [call.rest, call.waiting]
    exact injects c.current.now.occurs does
  | wake does => exact c.wake does
  | endpoint _ step =>
    cases step with
    | ack time _ does call => exact c.held_ack time does call
    | alarm _ _ alarm => exact c.alarm alarm
    | packet remote does call =>
      rcases does with data | feedback
      · exact c.arrived remote data call
      · exact c.replies remote feedback call

end AtHost

end DispatchProof.OnSpec.Falcon
