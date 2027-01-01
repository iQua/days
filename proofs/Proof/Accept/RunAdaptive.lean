import Proof.Accept.SprayOnSpec
import Proof.Dispatch.OnSpec.AdaptiveDriver

/-! # Adaptive routing in a run of an accepted image

Every arrival uses its actual input port states and switch memory.
Newly sent packets get the rank law at every comparison without any
premise on the past. For a saved packet the second theorem takes its
history at the cut. Both use exactly the execution of accepted_run. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly
open OnSpec.Adaptive (Whole AtCut History)

variable {H M A Y : Type} [Ord M] {HPCC SWIFT TRIM : Bool} {c : Containers H M A}
    {d : Driver A State Y} {sides : Sides} {im : Image} {x : State} {log : List (Visit H M State)}
    {mode : scalar.ObservationMode} {last' : Notes} {plan : spray.SprayImage}
    (a : Accepted HPCC true SWIFT TRIM im last')
    (made : scalar.TransitionState.new im mode = ok (.Ok x))
    {t : Tables d (Start.first HPCC true TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC true TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM)
    {q last : Queue H M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC true TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC true TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (has : im.spray = some plan) (active : plan.config.mode = .Adaptive)

include a made o tables ops init run has active

private theorem adaptive_run {includeRank : event.PayloadId → Prop}
    (cut : ∀ p, includeRank p → AtCut (Start.first HPCC true TRIM c d sides im x log).setting plan p) :
    Whole (Start.first HPCC true TRIM c d sides im x log).setting plan SWIFT frames final includeRank := by
  have watching : Watching im t.channels.controls.owners := by
    rcases tables.owners with ⟨plain, eq⟩ | ⟨plain, eq⟩ <;> rw [eq]
    · exact a.watching.1 plain
    · exact a.watching.2 plain
  obtain ⟨_, present, rows⟩ := accepted_spraying_on_spec a made ops init run
  cases present.symm.trans has
  refine OnSpec.Adaptive.whole_on_spec a.premises.1 a.checked made o ops tables.used a.walks a.optioned
    a.shortened watching tables.channels (tables.marked ▸ a.premises.2) init run has active ?_ ?_ cut
  · simpa using ((plan_fits_iff _ _).mp (a.fits has)).2
  · intro i v row
    obtain ⟨call, choices⟩ := rows i v row
    exact ⟨call, fun p k found => (choices p k found).1⟩

/-- **The switch rule, route, frame conditions and reply rule for the
    whole run.** In `accepted_on_spec` and `accepted_swift_on_spec` the arrival row identifies the output of
    `adaptive_choice` and checks the queue, discipline, wire marks and neighbours. Here `Rule` also compares that
    choice and the new memory with `AdaptiveSpec.Switch.step` on the actual loads. No history is needed.
    Only the refinement of ranks supplied by the image needs the history in the next theorem. -/
theorem accepted_adaptive_on_spec :
    Whole (Start.first HPCC true TRIM c d sides im x log).setting plan SWIFT frames final
      (fun p => ∀ row ∈ plan.packet_choices.val, row.payload ≠ p) :=
  adaptive_run a made o tables ops init run has active fun _ fresh => AtCut.fresh fresh

/-- **The same conclusion including the rank law for packets already
    under way.** Only ranks supplied at this cut need their history. -/
theorem accepted_adaptive_with_history
    (cut : History (Start.first HPCC true TRIM c d sides im x log).setting plan) :
    Whole (Start.first HPCC true TRIM c d sides im x log).setting plan SWIFT frames final (fun _ => True) :=
  adaptive_run a made o tables ops init run has active fun p _ => cut p

end DispatchProof.Accept
