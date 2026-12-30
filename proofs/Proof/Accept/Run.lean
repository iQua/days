import Proof.Accept.Optioned
import Proof.Accept.SenderKinds
import Proof.Dispatch.RoundExists

/-! # The run of an accepted image

`accepted_run` is `whole_run` for an image that the validator accepted (`Accepted`), and `accepted_rounds_exist` says that the run can be
executed in rounds. [RunOnSpec.lean](RunOnSpec.lean) says of the same run that each of its steps is the step of its specification. What
remains beside `Accepted` is about the driver, its tables, the event queue and the memory: [ASSUMPTIONS.md](ASSUMPTIONS.md) lists it. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly

variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- **The tables of the driver are those of the validator.** `owners`: the lanes are the ones that `monitors::pause` or
    `monitors::grants` claimed. `marked`: the notices are the flows of `is_notify_flow`. `used`: `validate_channels`
    read the notes and found a channel for each hop that needs one. -/
structure Tables' (last : Notes) (t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image) : Prop where
  channels : t.channels.channels = im.channels.deref
  owners : Creditless im ∧ t.channels.controls.owners = pauseClaims im ∨ Pauseless im ∧ t.channels.controls.owners = grantClaims im
  marked : t.channels.notifies.marked = marked im
  used : Wiring.Used t.channels (notebook.limit last) (notebook.needed last)

/-- **The run of the shipped driver for an accepted image.** -/
theorem accepted_run (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (ranBodies SWIFT r)) ∧
      ∃ frames after, Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log
        frames after ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) := by
  have watching : Watching im t.channels.controls.owners := by
    rcases tables.owners with ⟨plain, eq⟩ | ⟨plain, eq⟩ <;> rw [eq]
    · exact a.watching.1 plain
    · exact a.watching.2 plain
  exact whole_run a.premises.1 start o ops tables.used a.walks a.optioned a.shortened watching tables.channels (tables.marked ▸ a.premises.2) fallback startup calls memory

/-- **A run of an accepted image can be executed in rounds** with the horizon `min (S + 1, G + L)`: `Execution.rounds_exist` for the run of
    `accepted_run`, when the caller has not set an earlier stop. Nothing about channels is a premise. -/
theorem accepted_rounds_exist (a : Accepted HPCC SPRAY SWIFT TRIM im last') (start : Start.Starts im mode x)
    {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (full : ∀ cut, d.cut = some cut → im.stop_time_ns.val < cut) {q last : Queue HeapT M}
    {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (lawful : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (ranBodies SWIFT r)))
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after) :
    let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
    let step := graph (pinned (Dispatched (ranBodies SWIFT r)) origin)
    (∀ pre post mid, frames = pre ++ post → ExecutionInOrder r.image step before (pre.map Frame.parent) mid →
      ∃ drained finish, HorizonRound r.image step (barrier mid) drained finish ∧
        ((∃ e ∈ mid.pending, withinInclusiveStop r.image.stopTimeNs e) → drained ≠ [])) ∧
    ∃ finish, HorizonRounds r.image step (barrier before) finish ∧ StoppedThroughInclusiveStop r.image finish ∧
      SameMachineResult r.image after finish.machine := by
  have screened : Start.Screened HPCC SPRAY im := by
    have := a.premises.1
    cases SWIFT with
    | false => exact this.toScreened
    | true => obtain ⟨rfl, p⟩ := this; exact p.toScreened
  have static := (Start.Passed.formed (l := Start.first HPCC SPRAY TRIM c d sides im x log) (screened.passed start o) start (screened.decoding start o) Start.first_whole).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, positive, _, channels, _⟩ := static
  exact run.rounds_exist lawful full positive fun channel mem => (channels channel mem).choose_spec.2.2.2

end DispatchProof.Accept
