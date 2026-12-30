import Proof.Accept.Run
import Proof.Accept.NsccBegin
import Proof.Accept.NsccFresh

/-! # Each step of an accepted NSCC pair follows its specification

`accepted_nscc_on_spec` applies to a pair that has sent nothing. This
includes a pair whose stage has yet to start. For a saved image in which
the pair has already sent, `accepted_nscc_with_history` takes the history
at the cut. Both theorems use the execution and the tables of `accepted_run`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly
open OnSpec.Nscc (Whole history Book PlacedPair)

variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- The initial generator has a unique owner throughout this execution. -/
theorem Accepted.nscc_position (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (e : NsccSource im) {s n} :
    PlacedPair (Start.first HPCC SPRAY TRIM c d sides im x log).setting (e.pair s n) := by
  have valid : Screened HPCC SPRAY im := by
    have p := a.premises.1
    cases SWIFT with
    | false => exact p.toScreened
    | true => obtain ⟨rfl, p⟩ := p; exact p.toScreened
  have static := (Start.Passed.formed (l := Start.first HPCC SPRAY TRIM c d sides im x log)
    (valid.passed start o) start (valid.decoding start o) Start.first_whole).1
  exact ⟨List.mem_map_of_mem e.member, congrArg EventProof.role e.role,
    ⟨_, _, e.slot, e.atIndex, rfl, .inl ⟨_, e.kind⟩⟩,
    fun hi hj hp hq same => a.lone hi hj hp hq same, static.2.1⟩

/-- **A saved pair continues its history.** The supplied cut includes the
    sender's `Known`, receiver count and the origins of outstanding copies. -/
theorem accepted_nscc_with_history (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (e : NsccSource im) {s n} (rows : e.Found s n) {h : Book}
    (cut : (history (Start.first HPCC SPRAY TRIM c d sides im x log).setting (e.pair s n)).At before h) :
    Whole (Start.first HPCC SPRAY TRIM c d sides im x log).setting SWIFT (e.pair s n) before h frames after := by
  have watching : Watching im t.channels.controls.owners := by
    rcases tables.owners with ⟨plain, eq⟩ | ⟨plain, eq⟩ <;> rw [eq]
    · exact a.watching.1 plain
    · exact a.watching.2 plain
  obtain ⟨_, _, _, early, _⟩ := a.nscc_rows e
  exact OnSpec.Nscc.whole_on_spec a.premises.1 a.checked start o ops tables.used a.walks a.optioned a.shortened
    watching tables.channels (tables.marked ▸ a.premises.2) init run (a.nscc_position start o e) rows.enabled early cut

/-- **Every step of an NSCC pair is a step of its specification.** Its
    only additional initial condition is that this sender has sent no
    packets. One history relates every frame, both endpoints and every
    outstanding copy, through the last state of the execution. -/
theorem accepted_nscc_on_spec (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (e : NsccSource im) (silent : e.generator.packets_emitted.val = 0) :
    ∃ s n, e.Found s n ∧
      Whole (Start.first HPCC SPRAY TRIM c d sides im x log).setting SWIFT (e.pair s n) before (e.first s n) frames after := by
  obtain ⟨s, n, rows, _, ready⟩ := a.nscc_rows e
  exact ⟨s, n, rows, accepted_nscc_with_history a start o tables ops init run e rows
    ((ready silent).initial start run.began)⟩

end DispatchProof.Accept
