import Proof.Accept.Run
import Proof.Accept.BbrBegin

/-! # Each step of an accepted flow with BBR follows its specification

`accepted_bbr_on_spec` applies to a flow that has sent nothing. This includes a flow whose stage has yet to start. For a saved image in which
the flow has already sent, `accepted_bbr_with_history` takes the history at the cut. Both theorems use the execution and the tables of
`accepted_run`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly
open OnSpec.Bbr (Whole history Book Placed)

variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes}

omit [Ord M] in
/-- A host with rows of SACK selects the port paths that move the blocks of an ACK. -/
theorem Accepted.bbr_flag (a : Accepted HPCC SPRAY SWIFT TRIM im last') (e : BbrSource im) : TRIM = true := by
  cases is : TRIM with
  | true => rfl
  | false =>
    obtain ⟨_, _, _, scores, _, _⟩ := HostArm.paced_row.mp e.paced
    obtain ⟨table, mode, _⟩ := HostArm.scores_table.mp scores
    have off := (PortRows.plain ((flags_of a.driven a.unmixed).plain is)).2.2.1
    cases (PortRows.hosts_sack off).mpr ⟨e.host, e.hosted, table, mode⟩

/-- The place of the flow, the packet of its departure events and its one sender. -/
theorem Accepted.bbr_position (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (e : BbrSource im) {board row} (rows : e.Found board row) :
    Placed (Start.first HPCC SPRAY TRIM c d sides im x log).setting (e.flow row) := by
  have valid : Screened HPCC SPRAY im := by
    have p := a.premises.1
    cases SWIFT with
    | false => exact p.toScreened
    | true => obtain ⟨rfl, p⟩ := p; exact p.toScreened
  have static := (Start.Passed.formed (l := Start.first HPCC SPRAY TRIM c d sides im x log)
    (valid.passed start o) start (valid.decoding start o) Start.first_whole).1
  obtain ⟨_, passed⟩ := a.passed
  exact ⟨List.mem_map_of_mem e.member, congrArg EventProof.role e.role, ⟨_, _, _, e.slot, e.atIndex, rfl, e.kind⟩,
    fun hi hj hp hq same => a.lone hi hj hp hq same, static.2.1, static.1,
    rows.pin (l := Start.first HPCC SPRAY TRIM c d sides im x log) a start Start.first_whole, rows.alone a,
    (passed.pinned (l := Start.first HPCC SPRAY TRIM c d sides im x log)).departs e.host e.hosted _ rows.ticker⟩

/-- **A saved flow continues its history.** The state at the cut says what the rows of the sender and of the receiver, the packets on their way
    and the departure event are in the specification. -/
theorem accepted_bbr_with_history (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (e : BbrSource im) {board row} (rows : e.Found board row) {b : Book}
    (cut : (history (Start.first HPCC SPRAY TRIM c d sides im x log).setting (e.flow row)).At before b) :
    Whole (Start.first HPCC SPRAY TRIM c d sides im x log).setting SWIFT (e.flow row) before b frames after := by
  obtain rfl := a.bbr_flag e
  have watching : Watching im t.channels.controls.owners := by
    rcases tables.owners with ⟨plain, eq⟩ | ⟨plain, eq⟩ <;> rw [eq]
    · exact a.watching.1 plain
    · exact a.watching.2 plain
  exact OnSpec.Bbr.whole_on_spec a.premises.1 a.checked start o ops tables.used a.walks a.optioned a.shortened
    watching tables.channels (tables.marked ▸ a.premises.2) init run (a.bbr_position start o e rows) cut

/-- **Every step of a flow with BBR is a step of its specification.** Its only additional condition is that this flow has sent nothing. One
    history relates every frame, both endpoints, the packets on their way and the departure event, through the last state of the execution.

    The book `over` ends the history: the theorem says nothing after it. A run reaches it only by a step at one of these limits (`Leaves`): the
    time is above `2^52` ns (52 days), the delivery rate of an ACK is above `2^40` bytes per second (8.8 Tbit/s), the bound of the counters
    passes `2^57` (about three windows for each ACK), the window has `2^30` packets, or the next packet needs more than 52 days at the pacing rate. The Rust does not test these
    limits. It does not stop there, and goes on with the same 64-bit arithmetic. -/
theorem accepted_bbr_on_spec (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (e : BbrSource im) (fresh : e.Unsent) :
    ∃ board row, e.Found board row ∧
      Whole (Start.first HPCC SPRAY TRIM c d sides im x log).setting SWIFT (e.flow row) before .asleep frames after := by
  obtain ⟨board, row, rows⟩ := e.rows a
  exact ⟨board, row, rows, accepted_bbr_with_history a start o tables ops init run e rows
    (rows.initial (l := Start.first HPCC SPRAY TRIM c d sides im x log) a fresh start Start.first_whole init run.began)⟩

end DispatchProof.Accept
