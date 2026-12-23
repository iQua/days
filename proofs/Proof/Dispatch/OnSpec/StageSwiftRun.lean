import Proof.Dispatch.OnSpec.StageSwift
import Proof.Dispatch.OnSpec.StageRate

/-! # The hosts of a shipped run with stages and Swift

`swift_resting`, `swift_sided` and `swift_meters` are `shipped_resting`, `shipped_sided` and `shipped_meters` for the run with Swift. The rows of
a host need no more than these states. `StageSwiftWitness` has a compiled image with stages and a Swift sender. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (SwiftApproved Driven)

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {slot id : Nat} {a : Raw} {input : RoleState Rows .host} {h : model.TransitionHandler}
  {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}

/-- A Swift step does not write a sender of another kind. -/
theorem SwiftMoved.other {k : HostArm.Kept} {g g' : image.FlowGeneratorState} (move : SwiftMoved k a g g')
    (other : ∀ q, g.kind ≠ .Swift q) : Moved false k a g g' := by
  cases move with
  | shared move => exact move
  | heard step => obtain ⟨_, _, _, _, _, _, kind, _⟩ := step; exact absurd kind (other _)
  | revived kind _ => exact absurd kind (other _)

/-- **Each step of a host in a run with Swift keeps its rate sources to their specification**, with stages. -/
theorem Meters.swift (hpcc : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net)
    (staffed : Staffed r.net) (within : Within input.privateState.rest.state.stages.val) (branch : handler h = (.host, EventProof.kind a.kind))
    (call : SwiftCall r h id slot a mark input seq rows req res) (old : Meters r.net ⟨id, .host, slot⟩ input) :
    Meters r.net ⟨id, .host, slot⟩ res.nextState := by
  have untimed (still : a.kind ≠ .PacingTimer) : Meters r.net ⟨id, .host, slot⟩ res.nextState := by
    have path := swift_moves hpcc (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call
    have same := now.occurs.image
    refine fun s₀ first => kept_senders (fun {g₀ g g'} steady move r₀ is => ?_) (old s₀ first) path
    have move := move.other fun q kind => by obtain ⟨_, kind', _⟩ := steady r₀ is; cases kind'.symm.trans kind
    rw [← same] at steady ⊢
    exact (RateSound.staged_moved move still steady) r₀ is
  cases call with
  | common call _ _ => exact Meters.staged now one joined staffed within branch call old
  | sends call =>
    obtain ⟨_, _, _, _, _, ready, _⟩ := call
    exact untimed (by simp [ready])
  | data remote | feedback remote | reopens remote => exact untimed (by simp [remote])
  | drain _ _ does follows =>
    intro s₀ first
    have old := old s₀ first
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact old
  | alarm kind => exact untimed (by simp [kind])

end

variable {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage}
  {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState Rows}
  {y : Y} {frames : List (Frame Rows)}

/-- **No state of a shipped run with Swift has a packet of a pair whose stage has not started**, in a queue or on a link. -/
theorem swift_resting (p : SwiftApproved im) (recovery : Recovery im) (stages : Startable im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (o : Driven (Start.first false false c d sides im x log).setting t)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, ∃ s, Resting (Start.first false false c d sides im x log).setting s ∧
      f.node ∈ (Start.first false false c d sides im x log).setting.image.nodes ∧ f.parent ∈ s.pending ∧ f.input = s.localState f.node := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := Start.first false false c d sides im x log) (p.toScreened.passed start o) start inner
  exact resting (swift_walks rfl) (r := (Start.first false false c d sides im x log).setting) p.toPassed p.bound recovery p.separate stages rfl rfl rfl
    machine Start.Launch.listed (Start.Decoding.mapped (l := Start.first false false c d sides im x log) inner p.toPassed.placed) start run

/-- **Each step of a host starts from a valid state of its senders, stages and records**, with Swift. -/
theorem swift_sided (p : SwiftApproved im) (recovery : Recovery im) (stages : Startable im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (o : Driven (Start.first false false c d sides im x log).setting t)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames →
        ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest := by
  intro id slot e input res mem
  obtain ⟨s, rests, member, _, eq⟩ := swift_resting p recovery stages start o run _ mem
  obtain ⟨_, _, sync, _, _⟩ := run.shown _ mem
  simp only at eq member
  have now := occurs (r := (Start.first false false c d sides im x log).setting) sync member
  have ⟨_, _, still, there, _⟩ := now
  obtain ⟨s₀, first, _⟩ := still.host_at there
  exact ⟨s₀, first, eq ▸ (rests.hosts member first).1⟩

/-- **In each state of a shipped run with Swift each rate source is where its specification says.** -/
theorem swift_meters (p : SwiftApproved im) (recovery : Recovery im) (stages : Startable im) (rates : RatesAll im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (o : Driven (Start.first false false c d sides im x log).setting t)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Meters im f.node f.input := by
  refine (run.loop.always (Meters im) (Meters.begins rates start run) ?_).1
  intro f mem old
  obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called⟩ := run.loop.called f mem
  obtain ⟨_, _, sync, _, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent branch called eq
  subst parent
  cases role with
  | switch => trivial
  | host =>
    obtain ⟨s₀, _, sided⟩ := swift_sided p recovery stages start o run mem
    exact Meters.swift (r := (Start.first false false c d sides im x log).setting) rfl (eq ▸ occurs sync member) p.single stages.joined stages.staffed
      sided.within branch (swift_call rfl called.1) old

end DispatchProof.OnSpec
