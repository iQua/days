import Proof.Dispatch.OnSpec.FalconActions
import Proof.Dispatch.OnSpec.FalconSwitch
import Proof.Dispatch.OnSpec

/-! # One common history of a Falcon flow along the whole list of calls -/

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

variable {before after : MachineState Rows} {frames : List (Frame Rows)}

theorem PlacedPair.active (pos : PlacedPair run p) : Active run.net := by
  obtain ⟨s, g, h, _, atHost, atGen, _, kind, _⟩ := pos.initial
  exact ⟨s, List.mem_of_getElem? atHost, g, List.mem_of_getElem? atGen, h, kind⟩

theorem Premises.along (pr : Premises run) (start : Resting run before)
    (calls : Through (Pass run) before frames after) :
    ∀ f ∈ frames, ∃ s t, Pass run s f t ∧ Resting run s := by
  induction calls with
  | done => simp
  | next head _ ih =>
    intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, _, head, start⟩
    · exact ih (pr.resting head start) f mem

structure FollowsSpec (run : Setting HeapT M A Y) (p : Pair) (before : MachineState Rows) (first : Book)
    (frames : List (Frame Rows)) (after : MachineState Rows) : Prop where
  trace : ∃ result, (history run p).Trace before first frames after result
  actions : ∀ f ∈ frames, ∀ {m u b}, Crossing run m f u → (history run p).At m b → Numbered (Actions run p m b) f

/-- At a repeated frame, the host facts come from its input. The clocks,
    packet history and specification states come from the supplied cut. -/
theorem follow (pr : Premises run) (boot : Boot run.net)
    (small : ∀ n ∈ run.image.nodes, n.id < run.image.nodes.length) (options : run.TRIM = true)
    (start : Resting run before) (calls : Through (Pass run) before frames after)
    (pos : PlacedPair run p) (initial : (history run p).At before b) :
    FollowsSpec run p before b frames after := by
  suffices advances : ∀ f ∈ frames, ∀ {m u book}, Crossing run m f u → (history run p).At m book →
      (∃ b', (history run p).Advances u book f b') ∧ Numbered (Actions run p m book) f from
    ⟨History.follow pr.stop calls initial (fun f mem _ _ _ step old => (advances f mem step old).1),
      fun f mem _ _ _ step old => (advances f mem step old).2⟩
  intro f mem m u book step old
  obtain ⟨s, t, pass, rest⟩ := pr.along start calls f mem
  obtain ⟨a, mark, _, parent, returned⟩ := pass.step.2.2.1.2.2.2.1
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at parent
  subst parent
  obtain ⟨call, number⟩ := returned.called
  have branch := (handler_iff ..).mp returned.selected
  rw [role_round_trip] at branch
  cases role with
  | host =>
    have facts := pr.localFacts (crossing pr.stop pass) rest
    have c : AtCall run p m u book id slot a mark input res :=
      ⟨step, old, pos, pr, boot, small _ step.member, facts⟩
    have law := interaction pr facts branch call
    exact ⟨c.handles options law, _, number, c.actions law⟩
  | switch =>
    obtain ⟨port, links⟩ := AtPort.step (p := p) (awake := book.source.awake) step (old.input step)
      old.links pr.listed options (swift_at_switch call)
    have change : Change run p ⟨⟨id, .switch, slot⟩, wire a mark, input, res⟩ book book :=
      ⟨.still, .still, fun _ => rfl, fun off => ⟨rfl, pos.other pr step off⟩⟩
    exact ⟨⟨book, change, port, links⟩, _, number, .switch⟩

end DispatchProof.OnSpec.Falcon
