import Proof.Dispatch.OnSpec
import Proof.Dispatch.OnSpec.StageRate
import Proof.Dispatch.WholeRun

/-! # The steps of the shipped run, for an accepted image

`whole_run` gives the execution. `steps_on_spec` speaks of its steps. What it needs of the image is what the validator
accepts, and that the state `x` is the one that the engine starts with (`Starts`). [RenoRun.lean](../../Accept/RenoRun.lean) is a
run that meets every premise. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

variable {HeapT M A Y : Type} {HPCC SPRAY : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)}

/-- **Every step of the shipped run without Swift is the step of its specification, or it is listed in `Unlinked`.** -/
theorem run_on_spec [Ord M] (p : Approved HPCC SPRAY im) (checks : Checked im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)} (init : InitialMachine (Start.first HPCC SPRAY c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSpec (Start.first HPCC SPRAY c d sides im x log).setting f ∨ Unlinked (Start.first HPCC SPRAY c d sides im x log).setting f :=
  steps_on_spec (r := (Start.first HPCC SPRAY c d sides im x log).setting) p.toPassed p.bound checks p.separate rfl p.flag runImage_listed rfl rfl start run
    (fun mem => ⟨checks.stages.joined, checks.stages.staffed, shipped_meters p checks.recovery checks.stages checks.rates start o run _ mem,
      shipped_sided p checks.recovery checks.stages start o run mem⟩)
    (shipped_sourcing p checks.recovery checks.stages checks.constants checks.silent checks.numbered start o init run)

end DispatchProof.OnSpec
