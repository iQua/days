import Proof.Accept.Checked
import Proof.Accept.Run
import Proof.Dispatch.OnSpec.Run
import Proof.Dispatch.OnSpec.HoleResent
import Proof.Dispatch.OnSpec.SwiftRun

/-! # Each step in the run of an accepted image is the step of its specification

`accepted_on_spec` and `accepted_swift_on_spec` are `run_on_spec` and `swift_run_on_spec` for an image that the validator accepted
(`Accepted`). `accepted_hole_resent` and `accepted_swift_hole_resent` say what a TCP sender queues when an acknowledgment uncovers a hole
below the recovery point: this hole, or with SACK the segments that its scoreboard selects. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly

variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- **Every step of a run without Swift of an accepted image is the step of its specification.** The states of the senders, receivers and stages
    at the start come from `Accepted` and `Starts` alone. For an ACK, a timeout or a departure event of a TCP sender with BBR, `OnSpec` names the
    extracted step of BBR. `accepted_bbr_on_spec` says that this step is the one of the specification of BBR.
    For an adaptive arrival, `SwitchStep.ports` names the output of the extracted `adaptive_choice`. It checks the queue,
    discipline, wire marks and unchanged neighbours against their specifications. `accepted_adaptive_on_spec` compares the
    choice itself with `AdaptiveSpec.Switch.step`. -/
theorem accepted_on_spec (a : Accepted HPCC SPRAY false TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) {q last : Queue HeapT M}
    {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSpec.Numbered (OnSpec.OnSpec (Start.first HPCC SPRAY TRIM c d sides im x log).setting) f :=
  OnSpec.run_on_spec a.premises.1 a.checked start o init run

/-- **Every step of a run with Swift of an accepted image is the step of its specification.**
    For an adaptive arrival the row identifies the port by the extracted `adaptive_choice` and checks the queue,
    discipline, wire marks and unchanged neighbours against their specifications. `accepted_adaptive_on_spec` compares
    the port choice with `AdaptiveSpec.Switch.step`. -/
theorem accepted_swift_on_spec (a : Accepted HPCC SPRAY true TRIM im last') (start : Start.Starts im mode x)
    {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) {q last : Queue HeapT M}
    {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSpec.Numbered (OnSpec.SwiftOnSpec (Start.first HPCC SPRAY TRIM c d sides im x log).setting) f := by
  obtain ⟨rfl, p⟩ := a.premises.1
  exact OnSpec.swift_run_on_spec p a.checked start o init run

/-- **Below the recovery point, a TCP sender without SACK sends each hole that an acknowledgment uncovers again at once**, in a run without
    Swift. A sender with SACK may have sent this hole again before, so it queues what its scoreboard selects for this acknowledgment. The
    recovery point is the end of the data that was sent when the sender last found a loss, by three duplicates or by its timer. The theorem
    says nothing about a sender with BBR (`HoleResent`): it sends a lost segment when its pacing rate allows it (`accepted_bbr_on_spec`). -/
theorem accepted_hole_resent (a : Accepted HPCC SPRAY false TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) {q last : Queue HeapT M}
    {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSpec.HoleResent (Start.first HPCC SPRAY TRIM c d sides im x log).setting.values.content f := by
  intro f mem
  obtain ⟨_, _, row⟩ := accepted_on_spec a start o init run f mem
  exact OnSpec.row_resends row a.premises.1.single (OnSpec.occurs_in run mem)

/-- The same for a run with Swift, in which TCP flows may run beside Swift flows. It leaves out a sender with BBR too. -/
theorem accepted_swift_hole_resent (a : Accepted HPCC SPRAY true TRIM im last') (start : Start.Starts im mode x)
    {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) {q last : Queue HeapT M}
    {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, OnSpec.HoleResent (Start.first HPCC SPRAY TRIM c d sides im x log).setting.values.content f := by
  intro f mem
  obtain ⟨_, _, row⟩ := accepted_swift_on_spec a start o init run f mem
  exact OnSpec.swift_row_resends row a.premises.1.2.single (OnSpec.occurs_in run mem)

end DispatchProof.Accept
