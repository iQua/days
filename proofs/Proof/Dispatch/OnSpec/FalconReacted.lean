import Proof.Dispatch.OnSpec.FalconReact
import Proof.Dispatch.OnSpec.FalconSource
import Proof.Dispatch.OnSpec.FalconTurn
import Proof.Dispatch.OnSpec.FalconRung
import Proof.Dispatch.OnSpec.FalconAnswered

/-! # A reply through all resulting stage starts, then all cases at a host -/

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

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem replies (no : NoTraffic run res) (remote : a.kind = .RemoteArrival)
    (does : heardBy run.values.content run.values.carried (falconHears run.image.nodes run.SPRAY)
      .host input a plan timer)
    (call : Follows input a mark seq plan res timer) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨packet, place, j, g, out, ends, after, token, board, ms, first, came, index, finds, get, heard,
    ⟨_, _, port, _, _, seat, rfl⟩, _, made, starts, rfl, _⟩ := does
  have now := c.localFacts.now
  rw [now.occurs.image] at heard starts
  have own := now.occurs.named index finds get
  obtain ⟨flow, ⟨_, kind⟩, _, _⟩ := falcon_heard_fields c.step.early heard
  have stands := c.localFacts.stands.senders.others (.set get (.falcon kind))
  have batch : Beside a.key.time_ns first.rest.state.generators.val board.senders.val
      first.rest.state.stages.val board.stages.val ∧ Preserved first.waiting board.port.queue.2 := by
    rcases follows_feeds now c.pr.one c.pr.first.stages.joined index finds get flow
        (fun _ is => by cases is.symm.trans kind) (by rw [made]) (by rw [made])
        c.localFacts.stands.within stands starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
    · exact ⟨.same, .refl _⟩
    · exact beside_feeds feeds
  obtain ⟨beside, kept⟩ := batch
  subst made
  simp only [alloc.vec.Vec.set_val_eq] at beside
  have old := heard
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, put, _⟩ := old
  rw [← own] at put
  apply c.follows no call
  · intro loc home
    by_cases hit : g.flow = p.flow
    · obtain ⟨live, new⟩ := c.reply_sent remote came get own hit heard
      exact c.sent get hit live new loc beside
    · exact c.beside loc (.other (other_place c.loc home get hit) beside)
        ((put.changed.2.senders _).trans (if_neg (Ne.symm hit))) home
  · exact c.unaltered (.notPacing (by change EventProof.kind a.kind ≠ _; rw [remote]; decide))
      (put.changed.2.receivers _)
  · exact c.waiting.subset kept

theorem handles (options : run.TRIM = true) (step : Interaction run id slot a mark seq input res) :
    Handled run p u b id slot a mark input res := by
  cases step with
  | beside off no effect =>
    exact c.unchanged (.plain off) (c.silent no) effect.1
      (by rw [effect.2]; exact c.waiting.subset effect.1.queue)
  | source no kind does call => exact c.source no kind does call
  | wake does => exact c.wake options does
  | endpoint no step =>
    cases step with
    | ack _ _ does call => exact c.pulse no does call
    | alarm _ tag call => exact c.alarm no tag call
    | packet remote does call =>
      rcases does with data | feedback
      · exact c.data no remote data call
      · exact c.replies no remote feedback call

end AtCall

end DispatchProof.OnSpec.Falcon
