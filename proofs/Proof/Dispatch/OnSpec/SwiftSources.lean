import Proof.Dispatch.OnSpec.SwiftCalls
import Proof.Dispatch.OnSpec.Checked

/-! # The constant and the rate sources in every state of a run with Swift

A Swift step writes only Swift senders, and the other steps are those of a run without Swift. So each source stays where its
specification says, as in `emitters_steady` and `meters_steady`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {res : TransitionResult Rows .host}

/-- A Swift step does not write a sender of another kind. -/
theorem SwiftMoved.other {k : HostArm.Kept} {g g' : image.FlowGeneratorState} (move : SwiftMoved k a g g')
    (other : ∀ q, g.kind ≠ .Swift q) : Moved false k a g g' := by
  cases move with
  | shared move => exact move
  | heard step => obtain ⟨_, _, _, _, _, _, kind, _⟩ := step; exact absurd kind (other _)
  | revived kind _ => exact absurd kind (other _)

/-- **Each step of a host in a run with Swift keeps its constant and rate sources to their specification.** -/
theorem sources_step (check : Constants r.net) (one : OneSender r.net) (flat : Unstaged r.net) (hpcc : r.HPCC = false)
    (now : OccursAt r.net slot input.privateState.rest)
    (sized : a.kind = .PacketArrival → ∀ packet, Brings r.values.content a packet →
      kindOf packet.kind = .data ∧ (Given r.net (factsOf packet) ∨ Edges.Fits r.net (factsOf packet)))
    (silent : a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.kind ≠ .StageNotify)
    (branch : handler h = (.host, EventProof.kind a.kind)) (call : SwiftCall r h id slot a mark input seq rows req res)
    (old : Emitters r.net ⟨id, .host, slot⟩ input ∧ Meters r.net ⟨id, .host, slot⟩ input) :
    Emitters r.net ⟨id, .host, slot⟩ res.nextState ∧ Meters r.net ⟨id, .host, slot⟩ res.nextState := by
  have untimed (other : a.kind ≠ .PacketArrival) (still : a.kind ≠ .PacingTimer) :
      Emitters r.net ⟨id, .host, slot⟩ res.nextState ∧ Meters r.net ⟨id, .host, slot⟩ res.nextState := by
    have path := swift_moves hpcc (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call
    have alone := now.unstaged flat
    have same := now.occurs.image
    refine ⟨fun s₀ first => kept_senders (fun {g₀ g g'} steady move c is => ?_) (old.1 s₀ first) path,
      fun s₀ first => kept_senders (fun {g₀ g g'} steady move r₀ is => ?_) (old.2 s₀ first) path⟩
    · exact (steady.moved (move.other fun q kind => by cases (steady c is).1.symm.trans kind) alone other still) c is
    · have move := move.other fun q kind => by obtain ⟨_, kind', _⟩ := steady r₀ is; cases kind'.symm.trans kind
      rw [← same] at steady ⊢
      exact (steady.moved move alone still) r₀ is
  have kept (same : res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators) :
      Emitters r.net ⟨id, .host, slot⟩ res.nextState ∧ Meters r.net ⟨id, .host, slot⟩ res.nextState :=
    ⟨fun s₀ first => by rw [same]; exact old.1 s₀ first, fun s₀ first => by rw [same]; exact old.2 s₀ first⟩
  cases call with
  | common call => exact ⟨Emitters.step check one flat now sized silent branch call old.1, Meters.step flat now silent branch call old.2⟩
  | sends call =>
    obtain ⟨_, _, _, _, _, ready, _⟩ := call
    exact untimed (by simp [ready]) (by simp [ready])
  | data remote | feedback remote | reopens remote => exact untimed (by simp [remote]) (by simp [remote])
  | drain _ does follows =>
    refine kept ?_
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    rfl
  | alarm kind => exact untimed (by simp [kind]) (by simp [kind])

/-- **In each state of a run with Swift and without stages, each constant and rate source is where its specification says.** -/
theorem swift_sources {im : image.SimulationImage} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (checks : Checked im) (one : OneSender im) (flat : Unstaged im) (own : r.net = im) (hpcc : r.HPCC = false)
    (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Emitters im f.node f.input ∧ Meters im f.node f.input := by
  subst own
  refine (run.loop.always (fun n st => Emitters r.net n st ∧ Meters r.net n st) (fun n mem =>
    ⟨Emitters.start checks.constants flat start run n mem, Meters.start checks.rates.rates flat start run n mem⟩) ?_).1
  intro f mem old
  obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent branch called pending eq old
  subst parent eq
  cases role with
  | switch => trivial
  | host =>
    exact sources_step checks.constants one flat hpcc (occurs sync member)
      (fun kind packet brings => ⟨brought_data listed sync pending kind brings, told fits sync pending (.inr (congrArg EventProof.kind kind)) packet brings⟩)
      (fun kind carries u known => unnoticed fits checks.silent flat sync pending kind carries known) branch (swift_call hpcc called) old

end DispatchProof.OnSpec
