import Proof.Dispatch.OnSpec.NsccSwift
import Proof.Dispatch.OnSpec.NsccSwitch
import Proof.Dispatch.OnSpec.NsccActions
import Proof.Dispatch.OnSpec.NsccReceiving

/-! # Every event preserves one common NSCC history -/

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
open FelProof
open Start (ranBodies)

variable {swift : Bool} {q last : Queue HeapT M} {y : Y} {final : Rust} {before after : MachineState Rows}
    {frames : List (Frame Rows)} {mode : scalar.ObservationMode} {t : DispatchProof.Tables run.d run.image}

theorem AtCall.covers (c : AtCall run p m u h id slot a mark input res) {s : MachineState Rows}
    (old : Resting run s) (eq : input = s.localState ⟨id, .host, slot⟩) : AllFound input.privateState.rest := by
  obtain ⟨s₀, first⟩ := c.now.host
  have finds := (old.hosts c.step.member first).2.1
  rw [← eq] at finds
  intro l is i g at'
  obtain ⟨g₀, at₀, same, _⟩ := c.now.before first at'
  rw [← same]
  exact finds l is g₀ (List.mem_of_getElem? at₀)

theorem walks_for (swift : Bool) (run : Setting HeapT M A Y) (sources : swift = true → FalconSources run.net) : Walks run (ranBodies swift run) := by
  cases swift
  · exact walks _
  · exact swift_walks _ (sources rfl)

/-- A row for this flow in addition to the transport-independent
    dispatcher row. Its source and time are those of the frame. -/
inductive Actions (run : Setting HeapT M A Y) (p : Pair) (m u : MachineState Rows) (h : Book) (seq : U64) :
    Frame Rows → Prop where
  | host {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
      (sender : SenderSteps run p m u h a input res)
      (receiver : ReceiverSteps run p h a mark seq input res) : Actions run p m u h seq (hostFrame id slot a mark input res)
  | switch {id slot : Nat} {parent : DaysExecutor.Event} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} : Actions run p m u h seq ⟨⟨id, .switch, slot⟩, parent, input, res⟩

/-- Consecutive cuts share one book. The action law holds at every such
    cut, including repeated occurrences of a frame with the same fields. -/
structure FollowsSpec (run : Setting HeapT M A Y) (p : Pair) (before : MachineState Rows) (first : Book) (frames : List (Frame Rows))
    (after : MachineState Rows) : Prop where
  trace : ∃ result, (history run p).Trace before first frames after result
  actions : ∀ f ∈ frames, ∀ {m u h}, Crossing run m f u → (history run p).At m h → Numbered (Actions run p m u h) f

/-- The two cuts of each actual invocation and the rows of the protocol
    between them. Both choices of the Swift flag use this same induction. -/
theorem follow [Ord M] {via : Wiring.Choices}
    (sources : swift = true → FalconSources run.net)
    (valid : Start.Passed run.net via) (bound : Start.Bound run.net) (first : HostsStart run.net)
    (nodes : run.image.nodes = run.net.nodes.val.map descriptor)
    (events : run.image.initialEvents = run.net.initial_events.val.map (project (Start.bitOf run.net)))
    (stop : run.image.stopTimeNs = run.net.stop_time_ns.val) (fits : run.fits = Edges.Fits run.net)
    (machine : Machine run) (listed : HostArm.Listed run.image run.values.identity) (mapped : Mapped run t)
    (start : Start.Starts run.net mode run.x₀) (init : InitialMachine run.image before)
    (exec : Execution run.c run.d run.image (pinned (Dispatched (ranBodies swift run)) origin) run.shape q before run.x₀ y last final run.log frames after)
    (calls : Through (Across run.image (pinned (Dispatched (ranBodies swift run)) origin) run.shape run.d.cut) before frames after)
    (position : PlacedPair run p) (on : selectiveOn run.net = true) (early : run.net.stop_time_ns.val ≤ NsccProof.maxTimeNs)
    (initial : (history run p).At before h) :
    FollowsSpec run p before h frames after := by
  have W := walks_for swift run sources
  have rests := resting W valid bound first rfl nodes events stop fits machine listed mapped start exec init
  suffices advances : ∀ f ∈ frames, ∀ {m u book}, Crossing run m f u → (history run p).At m book →
      (∃ h', (history run p).Advances u book f h') ∧ Numbered (Actions run p m u book) f from
    ⟨History.follow stop calls initial (fun f mem _ _ _ step old => (advances f mem step old).1),
      fun f mem _ _ _ step old => (advances f mem step old).2⟩
  intro f mem m u book step old
  obtain ⟨member, arm, a, mark, seq, rows, req, parent, branch, called, number⟩ := exec.loop.called f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at parent called member branch number
  subst parent
  cases role with
  | host =>
    obtain ⟨s, resting', _, live, eq⟩ := rests _ mem
    obtain ⟨x, sync⟩ := step.source
    obtain ⟨stands, heeds⟩ := resting'.heeds listed valid.single first.constants first.uncut first.silent fits
      member sync live step.live eq step.input step.early step.owner.symm
    have c : AtCall run p m u book id slot a mark input res :=
      ⟨step, old, position, listed, first.stages.joined, bound.controlled, first.stages.staffed, stands, heeds⟩
    refine ⟨?_, seq, number, .host c.actions (c.receiving branch called)⟩
    cases swift with
    | false => exact c.common machine mapped (c.covers resting' eq) on early called
    | true => exact c.swift machine mapped (c.covers resting' eq) on early called
  | switch =>
    refine ⟨⟨book, at_switch (arm := arm) (seq := seq) (rows := rows) (req := req) step old listed ?_⟩, seq, number, .switch⟩
    cases swift with
    | false => exact called
    | true => exact swift_at_switch (h := arm) called

end DispatchProof.OnSpec.Nscc
