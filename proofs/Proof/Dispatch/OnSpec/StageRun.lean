import Proof.Dispatch.OnSpec.StageSwift
import Proof.Dispatch.WholeRun

/-! # The hosts of a shipped run

`shipped_stands` and `swift_stands` are `stands_in` for the runs of the shipped driver, without and with Swift: its premises about the
tables follow from `Driven`. Before each step of a host its senders, its stages and its receivers are in a state that their
specifications allow, and the run gives the event what the step needs. The rows of a host use both. `StageWitness` and
`StageSwiftWitness` have compiled images that meet the premises. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (Approved SwiftApproved Driven)

variable {HeapT M A Y : Type} [Ord M] {HPCC SPRAY TRIM : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M}
  {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}

/-- **Each step of a host starts from a valid state**, in a run without Swift. -/
theorem shipped_stands (p : Approved HPCC SPRAY im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after)
    {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (mem : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames) :
    HostStands im input.privateState.rest ∧ Heeds (Start.first HPCC SPRAY TRIM c d sides im x log).setting a input.privateState.rest := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := (Start.first HPCC SPRAY TRIM c d sides im x log)) (p.toScreened.passed start o) start inner Start.first_whole
  exact stands_in (walks _) (r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting) p.toPassed p.bound first rfl rfl rfl rfl rfl machine
    Start.Launch.listed (Start.Decoding.mapped (l := (Start.first HPCC SPRAY TRIM c d sides im x log)) inner p.toPassed.placed) start run init mem

/-- **Each step of a host starts from a valid state**, in a run with Swift. -/
theorem swift_stands (p : SwiftApproved SPRAY im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first false SPRAY TRIM c d sides im x log).setting.image before)
    (o : Driven (Start.first false SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first false SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    (mem : (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames) :
    HostStands im input.privateState.rest ∧ Heeds (Start.first false SPRAY TRIM c d sides im x log).setting a input.privateState.rest := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := (Start.first false SPRAY TRIM c d sides im x log)) (p.toScreened.passed start o) start inner Start.first_whole
  exact stands_in (swift_walks _ p.sources) (r := (Start.first false SPRAY TRIM c d sides im x log).setting) p.toPassed p.bound first rfl rfl rfl rfl rfl machine
    Start.Launch.listed (Start.Decoding.mapped (l := (Start.first false SPRAY TRIM c d sides im x log)) inner p.toPassed.placed) start run init mem

end DispatchProof.OnSpec
