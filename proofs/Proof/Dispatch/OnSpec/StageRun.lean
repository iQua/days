import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.WholeRun

/-! # The hosts of a shipped run with stages

`shipped_resting` is `resting` for the run of the shipped driver: its premises about the tables follow from `Driven`. `shipped_sided` is the
part of it that the rows of a host use. `StageWitness` has two compiled images that meet the premises. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (Approved Driven)

variable {HeapT M A Y : Type} [Ord M] {HPCC SPRAY : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)}

/-- **No state of a shipped run has a packet of a pair whose stage has not started**, in a queue or on a link. -/
theorem shipped_resting (p : Approved HPCC SPRAY im) (recovery : Recovery im) (stages : Startable im) {mode : scalar.ObservationMode}
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, ∃ s, Resting (Start.first HPCC SPRAY c d sides im x log).setting s ∧
      f.node ∈ (Start.first HPCC SPRAY c d sides im x log).setting.image.nodes ∧ f.parent ∈ s.pending ∧ f.input = s.localState f.node := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := Start.first HPCC SPRAY c d sides im x log) (p.toScreened.passed start o) start inner
  exact resting (walks _) (r := (Start.first HPCC SPRAY c d sides im x log).setting) p.toPassed p.bound recovery p.separate stages rfl rfl rfl machine
    Start.Launch.listed (Start.Decoding.mapped (l := Start.first HPCC SPRAY c d sides im x log) inner p.toPassed.placed) start run

/-- **Each step of a host starts from a valid state of its senders, stages and records.** -/
theorem shipped_sided (p : Approved HPCC SPRAY im) (recovery : Recovery im) (stages : Startable im) {mode : scalar.ObservationMode}
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames →
        ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest := by
  intro id slot e input res mem
  obtain ⟨s, rests, member, _, eq⟩ := shipped_resting p recovery stages start o run _ mem
  obtain ⟨_, _, sync, _, eq'⟩ := run.shown _ mem
  simp only at eq eq' member
  have now := occurs (r := (Start.first HPCC SPRAY c d sides im x log).setting) sync member
  have ⟨_, _, still, there, _⟩ := now
  obtain ⟨s₀, first, _⟩ := still.host_at there
  refine ⟨s₀, first, ?_⟩
  rw [eq]
  exact (rests.hosts member first).1

end DispatchProof.OnSpec
