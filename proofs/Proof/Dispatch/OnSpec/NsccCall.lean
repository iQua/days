import Proof.Dispatch.OnSpec.NsccLaunch
import Proof.Dispatch.OnSpec.NsccFrame

/-! # The NSCC facts available to a host handler -/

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
abbrev hostFrame (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) :
    Frame Rows := ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

/-- The cut of a host event in the run. -/
structure AtCall (run : Setting HeapT M A Y) (p : Pair) (m u : MachineState Rows) (h : Book)
    (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  step : Crossing run m (hostFrame id slot a mark input res) u
  before : (history run p).At m h
  position : PlacedPair run p
  listed : Listed run.image run.values.identity
  joined : Joined run.net
  controlled : Controlled run.net
  staffed : Staffed run.net
  stands : HostStands run.net input.privateState.rest
  heeds : Heeds run a input.privateState.rest

/-- Part of a frame with no outgoing NSCC packet. -/
abbrev MovedTo (run : Setting HeapT M A Y) (p : Pair) (u : MachineState Rows) (h : Book)
    (id slot : Nat) (a : Raw) (k : HostArm.Kept) (w : List Seen) : Prop :=
  Progress p run.net.stop_time_ns.val a.key.time_ns.val u ⟨id, .host, slot⟩ h k.state.roce_selective
    k.state.generators.val k.state.stages.val w

def NoPacket (run : Setting HeapT M A Y) (res : TransitionResult Rows .host) : Prop :=
  ∀ e ∈ res.children, e.kind = .remoteArrival → ¬Carrying (run.image.packetIdentity e.payload).kind

theorem NoPacket.joins {from' to' q busy marks j}
    (joins : Model.Joins run.image (⟨id, .host, slot⟩ : NodeDescriptor) a mark from' to' q busy marks j rows)
    (sent : res.children = rows.map Recorded.wire) : NoPacket run res := by
  intro c mem remote carries
  rw [sent] at mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  change kind x.event.kind = _ at remote
  rcases joins.children x inside with ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ | leaves
  any_goals (rw [k] at remote; cases remote)
  change Carrying (run.image.packetIdentity x.event.payload.val).kind at carries
  rw [leaves.carries, leaves.notice] at carries
  simp [Carrying] at carries

abbrev Handled (run : Setting HeapT M A Y) (p : Pair) (u : MachineState Rows) (h : Book)
    (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ h', (history run p).Advances u h (hostFrame id slot a mark input res) h'

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem now : OccursAt run.net slot input.privateState.rest := by
  obtain ⟨_, sync⟩ := c.step.source
  have eq : input = m.localState ⟨id, .host, slot⟩ := c.step.input
  rw [eq]; exact occurs sync c.step.member

theorem old : AtHost p run.net.stop_time_ns.val m h ⟨id, .host, slot⟩ input := c.before.input c.step

theorem loc : Located p ⟨id, .host, slot⟩ input.privateState.rest.state.generators.val :=
  (c.position.around c.step).1

theorem post : Located p ⟨id, .host, slot⟩ res.nextState.privateState.rest.state.generators.val :=
  (c.position.around c.step).2

theorem arrived {packet : image.PacketDescriptor} (remote : a.kind = .RemoteArrival)
    (came : Brings run.values.content a packet) : Travels p h.copies packet :=
  c.before.arrives c.step.live remote came

theorem quiet : MovedTo run p u h id slot a input.privateState.rest input.privateState.waiting :=
  ⟨_, .still, fun eq => (c.old.sender eq).moves c.step, c.old.receiver, c.old.queue.later c.step (List.suffix_refl _)⟩

theorem finish (none' : NoPacket run res)
    (after : MovedTo run p u h id slot a res.nextState.privateState.rest res.nextState.privateState.waiting) :
    Handled run p u h id slot a mark input res := by
  obtain ⟨h', change, sender, peer, queue⟩ := after
  have here : AtHost p run.net.stop_time_ns.val u h' ⟨id, .host, slot⟩ res.nextState := ⟨sender, peer, queue⟩
  refine ⟨_, change, here, fun e child remote packet carried => ?_⟩
  have same := (c.step.identity c.listed child remote carried).2
  exact fun _ => irrelevant fun watched => none' e child remote (same.mpr watched.carrying)

theorem follows (none' : NoPacket run res) {cursor : Nat} (fired : Follows input a mark cursor plan res timer)
    (after : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val → MovedTo run p u h id slot a plan.rest plan.waiting) :
    Handled run p u h id slot a mark input res := by
  have loc := c.post
  rw [fired.rest] at loc
  exact c.finish none' (by rw [fired.rest, fired.waiting]; exact after loc)

theorem others {k : HostArm.Kept} {w : List Seen}
    (loc : Located p ⟨id, .host, slot⟩ k.state.generators.val)
    (path : Path Sourced input.privateState.rest.state.generators.val k.state.generators.val)
    (stages : k.state.stages = input.privateState.rest.state.stages)
    (sel : k.state.roce_selective = input.privateState.rest.state.roce_selective)
    (queue : Queued p u h.copies w) : MovedTo run p u h id slot a k w := by
  unfold MovedTo
  rw [sel, stages]
  exact ⟨_, .still, fun here => ((c.old.sender here).sourced path (loc.pair here)).moves c.step, c.old.receiver, queue⟩

theorem fed {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {b : Board} {ms : List Begun} {side flow action}
    (loc : Located p ⟨id, .host, slot⟩ (withStarts first i b ms).rest.state.generators.val)
    (feeds : Feeds run.net a.target a.key.time_ns sel side flow action (tablesOf (boardAfter input first i)) ms (tablesOf b))
    (mid : Located p ⟨id, .host, slot⟩ first.rest.state.generators.val → MovedTo run p u h id slot a first.rest first.waiting) :
    MovedTo run p u h id slot a (withStarts first i b ms).rest (withStarts first i b ms).waiting := by
  have prev := Located.fed (t' := tablesOf b) loc feeds
  exact Progress.fed (t := tablesOf (boardAfter input first i)) (t' := tablesOf b) (mid prev) c.step.later loc feeds

end AtCall

end DispatchProof.OnSpec.Nscc
