import Proof.Dispatch.OnSpec.BbrRun
import Proof.Dispatch.OnSpec.NsccWhole

/-! # All the steps of a flow with BBR in a shipped execution

One theorem covers runs with and without Swift. The flag for the options of the ports is on, because each port of an image with SACK has the
option for its blocks. -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (Admissible Driven ranBodies)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {b : Book} {before after : MachineState Rows} {frames : List (Frame Rows)}
  {HPCC SPRAY SWIFT : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage} {x final : Rust}
  {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M} {y : Y}

/-- **The step `f` of the run is a step of the specification.** `(if swift then …)` is what the general theorem says of each step. The rest is
    about this flow: at the cut before the step its rows are the state `b` of the specification, `Change` names the event of the specification
    and the segments that it sends, and at the cut after the step the rows are the state `b'`. -/
def Step (run : Setting HeapT M A Y) (swift : Bool) (p : Flow) (seq : U64) (f : Frame Rows) : Prop :=
  (if swift then SwiftOnSpec run seq f else OnSpec run seq f) ∧
    ∃ m u b b', (history run p).At m b ∧ Crossing run m f u ∧ Change run p f b b' ∧ (history run p).At u b'

/-- **The run follows the specification of the flow**: one history from the first state to the last, and each step is one of it. -/
structure Whole (run : Setting HeapT M A Y) (swift : Bool) (p : Flow) (before : MachineState Rows) (first : Book) (frames : List (Frame Rows))
    (after : MachineState Rows) : Prop where
  trace : ∃ last, (history run p).Trace before first frames after last
  each : ∀ f ∈ frames, Numbered (Step run swift p) f

theorem whole_of (trace : ∃ last, (history run p).Trace before b frames after last)
    (rows : ∀ f ∈ frames, Numbered (if SWIFT then SwiftOnSpec run else OnSpec run) f) : Whole run SWIFT p before b frames after := by
  refine ⟨trace, fun f mem => ?_⟩
  obtain ⟨_, trace⟩ := trace
  obtain ⟨m, u, b, b', old, crossing, change, kept⟩ := trace.each f mem
  obtain ⟨seq, number, row⟩ := rows f mem
  exact ⟨seq, number, by cases SWIFT <;> exact row, m, u, b, b', old, crossing, change.record, kept⟩

/-- **Every step of a flow with BBR agrees with its specification.** `position` and `initial` say where the flow is and what it has at the
    first cut. -/
theorem whole_on_spec [Ord M] (a : Admissible HPCC SPRAY SWIFT im) (checks : Checked im)
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY true c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY true c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT true)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Start.Optioned true im) (short : 0 < Start.headerSize im → Wiring.Shortened n notes im (Start.headerSize im))
    (watching : Start.Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Start.Staging im t.channels.notifies.marked)
    (init : InitialMachine (Start.first HPCC SPRAY true c d sides im x log).setting.image before)
    (exec : let r := (Start.first HPCC SPRAY true c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (position : Placed (Start.first HPCC SPRAY true c d sides im x log).setting p)
    (initial : (history (Start.first HPCC SPRAY true c d sides im x log).setting p).At before b) :
    Whole (Start.first HPCC SPRAY true c d sides im x log).setting SWIFT p before b frames after := by
  have valid : Start.Screened HPCC SPRAY im := by
    cases SWIFT with
    | false => exact a.toScreened
    | true => obtain ⟨rfl, a⟩ := a; exact a.toScreened
  have inner := valid.decoding start o
  have machine := Start.Passed.machine (l := Start.first HPCC SPRAY true c d sides im x log)
    (valid.passed start o) start inner Start.first_whole
  have linking := valid.linking watching
  have mapped := Start.Decoding.mapped (l := Start.first HPCC SPRAY true c d sides im x log) inner valid.toPassed.placed
  have accepted := Start.Passed.accepted (l := Start.first HPCC SPRAY true c d sides im x log) valid.toPassed start Start.first_whole
    valid.toPassed.single
  refine whole_of (follow (swift := SWIFT) (by
    rintro rfl; obtain ⟨rfl, a⟩ := a; exact a.sources) valid.toPassed valid.bound checks.toHostsStart rfl rfl rfl rfl machine
    Start.Launch.listed mapped start init exec ?_ accepted.small rfl ?_ position initial) ?_
  · cases SWIFT with
    | false =>
      have arms := a.arms start o ops ledger walks options short linking channels staging machine
      exact Assembly.through machine (arms.proves before) exec
    | true =>
      obtain ⟨rfl, a⟩ := a
      have arms := a.arms start o ops ledger walks options short linking channels staging machine
      exact Assembly.Guarded.through (arms.proves before) init exec
  · cases SWIFT with
    | false => exact listens valid.bound rfl rfl start exec
    | true =>
      obtain ⟨rfl, a⟩ := a
      intro f mem
      have good := healthy valid.bound checks.rings rfl rfl rfl start exec f mem
      obtain ⟨⟨_, role, _⟩, _, _, _⟩ := f
      cases role with
      | host => exact good.2
      | switch => trivial
  · cases SWIFT with
    | false => exact run_on_spec a checks start o init exec
    | true => obtain ⟨rfl, a⟩ := a; exact swift_run_on_spec a checks start o init exec

end DispatchProof.OnSpec.Bbr
