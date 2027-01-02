import Proof.Dispatch.OnSpec.AdaptiveWhole
import Proof.Dispatch.OnSpec.Prefix

/-! # Supplying the two sides of every callback of an adaptive run -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open Start (Admissible Driven ranBodies)

variable {H M A Y : Type} {HPCC SWIFT TRIM : Bool} {c : Containers H M A} {d : Driver A Rust Y}
    {sides : Start.Sides} {im : image.SimulationImage} {x final : Rust} {log : List (Visit H M Rust)}
    {mode : scalar.ObservationMode} {q last : Queue H M} {y : Y}
    {before after : MachineState Rows} {frames : List (Frame Rows)}
    {plan : spray.SprayImage} {includeRank : event.PayloadId → Prop}

theorem whole_on_spec [Ord M] (a : Admissible HPCC true SWIFT im) (checks : Checked im)
    (made : scalar.TransitionState.new im mode = ok (.Ok x))
    {t : DispatchProof.Tables d (Start.first HPCC true TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC true TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Start.Optioned TRIM im) (short : 0 < Start.headerSize im → Wiring.Shortened n notes im (Start.headerSize im))
    (watching : Start.Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Start.Staging im t.channels.notifies.marked)
    (init : InitialMachine (Start.first HPCC true TRIM c d sides im x log).setting.image before)
    (exec : let r := (Start.first HPCC true TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (has : im.spray = some plan) (active : plan.config.mode = .Adaptive)
    (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (spraying : Spraying (Start.first HPCC true TRIM c d sides im x log).setting plan SWIFT frames)
    (cut : ∀ p, includeRank p → AtCut (Start.first HPCC true TRIM c d sides im x log).setting plan p) :
    Whole (Start.first HPCC true TRIM c d sides im x log).setting plan SWIFT frames final includeRank := by
  have valid : Start.Screened HPCC true im := by
    cases SWIFT with
    | false => exact a.toScreened
    | true => obtain ⟨rfl, a⟩ := a; exact a.toScreened
  have start := Start.new_starts made
  have net := network valid checks start o has active
  have machine := net.machine
  have linking := valid.linking watching
  have off : HPCC = false := Bool.eq_false_iff.mpr fun on => by cases valid.alone on
  let launch := Start.first HPCC true TRIM c d sides im x log
  refine whole_of net ?_ few made (valid.tallied net.on) valid.stands.raised valid.bound off
    (Pause.routes_of (l := launch) valid.spraying)
    (fun enabled => ⟨machine.static, net.switching, net.on, enabled, options.choosing,
      valid.routed.classed, Start.Launch.rooted (l := launch) linking⟩) exec ?_ spraying ?_ cut
  · rw [off] at ops
    exact ops
  · cases SWIFT with
    | false =>
      have arms := a.arms start o ops ledger walks options short linking channels staging machine
      exact Assembly.through machine (arms.proves before) exec
    | true =>
      obtain ⟨rfl, a⟩ := a
      have arms := a.arms start o ops ledger walks options short linking channels staging machine
      exact Assembly.Guarded.through (arms.proves before) init exec
  · cases SWIFT with
    | false => exact run_on_spec a checks start o init exec
    | true => obtain ⟨rfl, a⟩ := a; exact swift_run_on_spec a checks start o init exec

end DispatchProof.OnSpec.Adaptive
