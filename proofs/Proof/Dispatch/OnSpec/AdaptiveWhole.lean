import Proof.Dispatch.OnSpec.AdaptivePath
import Proof.Dispatch.OnSpec.PfcRun
import Proof.Dispatch.OnSpec.Run
import Proof.Dispatch.OnSpec.SwiftRun

/-! # Adaptive routing through the last state of the driver

The input of an arrival is the state after all earlier dispatches,
including earlier arrivals at the same time. Each admission is on
the chosen link. Each waiting or in-flight packet has the prefix
that its past decisions have fixed. The rank law for entries already
present at a saved cut uses their history. In a PFC image all switch
steps satisfy the combined specification, including those entries. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open Start (ranBodies)

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {swift : Bool} {includeRank : event.PayloadId → Prop}
    {q last : Queue H M} {before after : MachineState Rows} {y : Y} {final : Rust}
    {mode : scalar.ObservationMode}

/-- One log supplies the pre-decision queues, the chosen port and
    memory, the resulting path and the service of that very port. -/
structure Whole (r : Setting H M A Y) (plan : spray.SprayImage) (swift : Bool)
    (frames : List (Frame Rows)) (final : Rust) (includeRank : event.PayloadId → Prop) : Prop where
  checked : AdaptiveProof.Initial.Passed r.net plan
  loaded : memories r.x₀ = some plan.switches
  endState : StartsAt r.d r.x₀ r.log r.log.length final
  order : Ordered r
  paths : Paths r
  origins : Origins r plan
  choices : Choices r plan frames includeRank
  effects : Effects r plan swift frames
  each : ∀ f ∈ frames, Numbered (if swift then SwiftOnSpec r else OnSpec r) f
  /-- On an image with PFC every switch visit, including a visit to
      an unmonitored output, is a step of the combined specification. -/
  pause : Pause.Enabled r.net → Pause.Steps r plan frames

/-- The part already provided by the theorem about spraying. -/
def Spraying (r : Setting H M A Y) (plan : spray.SprayImage) (swift : Bool) (frames : List (Frame Rows)) : Prop :=
  ∀ i v, r.log[i]? = some v →
    (∃ x n h f, frames[i]? = some f ∧ StartsAt r.d r.x₀ r.log i x ∧ SprayCall swift r.d r.net plan x v n h f) ∧
    ∀ p k, drawnFor v.shown p = some k → ChoiceOf r.d r.net plan r.x₀ r.log (i+1) p k

theorem whole_of (net : Network r plan)
    (ops : r.d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false true swift r.TRIM)
    (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (made : scalar.TransitionState.new r.net mode = ok (.Ok r.x₀))
    (tallied : Start.Tallied r.net) (raised : Start.Raised r.net)
    (bound : Start.Bound r.net) (off : r.HPCC = false)
    (routes : Pause.Routes r) (checked : Pause.Enabled r.net → Pause.Setup r)
    (exec : Execution r.c r.d r.image (pinned (Dispatched (ranBodies swift r)) origin)
      r.shape q before r.x₀ y last final r.log frames after)
    (across : Through (Across r.image (pinned (Dispatched (ranBodies swift r)) origin) r.shape r.d.cut) before frames after)
    (spraying : Spraying r plan swift frames)
    (each : ∀ f ∈ frames, Numbered (if swift then SwiftOnSpec r else OnSpec r) f)
    (cut : ∀ p, includeRank p → AtCut r plan p) : Whole r plan swift frames final includeRank := by
  have sub : SwitchBodies r (ranBodies swift r) := by
    cases swift with
    | false => exact fun call => call
    | true => exact swift_at_switch
  have charged := balances net.switching sub (Start.new_starts made) tallied raised exec
  have origin := net.origins few made fun i v row => (spraying i v row).2
  have trail : Trail r plan swift frames :=
    ⟨net, ordered net.machine exec across, logged net exec across charged,
      fun i v row => (spraying i v row).1, fun i _ x _ => origin i x⟩
  obtain ⟨_, rt, built, loaded⟩ := new_runtime net.checked.present made
  refine ⟨net.checked, by rw [memories, loaded, Option.map_some, AdaptiveProof.Initial.load_rows.1 built],
    at_end exec.calls, trail.ordered, trail.paths exec, origin, trail.choices cut,
    trail.effects ops exec, each, ?_⟩
  intro enabled
  have setup := checked enabled
  exact Pause.steps trail setup routes off sub exec charged
    (single_totals net.switching net.on off sub (Start.new_starts made) tallied raised exec)
    (sound_ports net.switching sub (Start.new_starts made) bound off setup.classes exec)

end DispatchProof.OnSpec.Adaptive
