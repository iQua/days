import Proof.Dispatch.OnSpec.NsccRun
import Proof.Dispatch.OnSpec.Run

/-! # All the NSCC steps of a shipped execution -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}

open FelProof
open Start (Admissible Driven ranBodies)
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M}
  {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}
/-- The original protocol row, now with the state at its own two cuts.
    The turn, both sorts of timer, both replies, data and header rows
    have their additional NSCC conclusions in `Actions`. -/
def Step (run : Setting HeapT M A Y) (swift : Bool) (p : Pair) (seq : U64) (f : Frame Rows) : Prop :=
  (if swift then SwiftOnSpec run seq f else OnSpec run seq f) ∧
    ∃ m u h h', (history run p).At m h ∧ Crossing run m f u ∧ Actions run p m u h seq f ∧
      (history run p).Advances u h f h' ∧ (history run p).At u h'

/-- Each step agrees with the specification. The trace gives a single
    history for the entire list, including its initial and final states. -/
structure Whole (run : Setting HeapT M A Y) (swift : Bool) (p : Pair) (before : MachineState Rows) (first : Book)
    (frames : List (Frame Rows)) (after : MachineState Rows) : Prop extends FollowsSpec run p before first frames after where
  each : ∀ f ∈ frames, Numbered (Step run swift p) f

theorem FollowsSpec.whole (tr : FollowsSpec run p before h frames after)
    (rows : ∀ f ∈ frames, Numbered (if SWIFT then SwiftOnSpec run else OnSpec run) f) :
    Whole run SWIFT p before h frames after := by
  refine ⟨tr, ?_⟩
  obtain ⟨_, trace⟩ := tr.trace
  intro f mem
  obtain ⟨m, u, h, h', old, crossing, change, kept⟩ := trace.each f mem
  obtain ⟨seq, number, act⟩ := tr.actions f mem crossing old
  obtain ⟨other, next, row⟩ := rows f mem
  cases UScalar.eq_of_val_eq (number.trans next.symm)
  exact ⟨seq, number, by cases SWIFT <;> exact row, m, u, h, h', old, crossing, act, change, kept⟩

/-- `whole_run` supplies all the driver premises. The only additional
    input here is the initial state of this pair and its packets. -/
theorem whole_on_spec [Ord M] (a : Admissible HPCC SPRAY SWIFT im) (checks : Checked im)
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Start.Optioned TRIM im) (short : 0 < Start.headerSize im → Wiring.Shortened n notes im (Start.headerSize im))
    (watching : Start.Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Start.Staging im t.channels.notifies.marked)
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (exec : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (position : PlacedPair (Start.first HPCC SPRAY TRIM c d sides im x log).setting p)
    (on : selectiveOn im = true) (early : im.stop_time_ns.val ≤ NsccProof.maxTimeNs)
    (initial : (history (Start.first HPCC SPRAY TRIM c d sides im x log).setting p).At before h) :
    Whole (Start.first HPCC SPRAY TRIM c d sides im x log).setting SWIFT p before h frames after := by
  have valid : Start.Screened HPCC SPRAY im := by
    cases SWIFT with
    | false => exact a.toScreened
    | true => obtain ⟨rfl, a⟩ := a; exact a.toScreened
  have inner := valid.decoding start o
  have machine := Start.Passed.machine (l := Start.first HPCC SPRAY TRIM c d sides im x log)
    (valid.passed start o) start inner Start.first_whole
  have linking := valid.linking watching
  have mapped := Start.Decoding.mapped (l := Start.first HPCC SPRAY TRIM c d sides im x log) inner valid.toPassed.placed
  refine FollowsSpec.whole (follow (swift := SWIFT) (by
    rintro rfl; obtain ⟨rfl, a⟩ := a; exact a.sources) valid.toPassed valid.bound checks.toHostsStart rfl rfl rfl rfl machine
    Start.Launch.listed mapped start init exec ?_ position on early initial) ?_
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

end DispatchProof.OnSpec.Nscc
