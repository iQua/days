import Proof.Dispatch.SwiftComplete

/-! # A run of the shipped Scalar engine, with and without Swift

`whole_run` joins `first_run` ([Complete.lean](Complete.lean)) and `first_swift_run`
([SwiftComplete.lean](SwiftComplete.lean)) in one statement. `HPCC`, `SPRAY`, `SWIFT` and `TRIM` are the
four flags that the driver takes from the image. HPCC has neither spraying nor Swift beside it (`Admissible`, `Screened.alone`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {HeapT M A Y : Type} [Ord M]

/-- **What the validator checked**, for the flags of the driver. `Optioned` has the checks of the fourth, `TRIM`. -/
def Admissible (HPCC SPRAY : Bool) : Bool → Image → Prop
  | false, im => Approved HPCC SPRAY im
  | true, im => HPCC = false ∧ SwiftApproved SPRAY im

/-- The bodies of the nine arms. -/
noncomputable def ranBodies (SWIFT : Bool) (r : Setting HeapT M A Y) : model.TransitionHandler → Body Rows :=
  if SWIFT then swiftBodies r else bodies r

variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

/-- **The run of the shipped driver**, for an accepted image. `first_run` says what the conclusion covers. -/
theorem whole_run (p : Admissible HPCC SPRAY SWIFT im)
    (start : Starts im mode x) {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Optioned TRIM im) (short : 0 < headerSize im → Wiring.Shortened n notes im (headerSize im))
    (watching : Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first HPCC SPRAY TRIM c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (ranBodies SWIFT r)) ∧
      ∃ frames after, Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log
        frames after ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) := by
  cases SWIFT with
  | false => exact first_run p start o ops ledger walks options short watching channels staging fallback startup calls memory
  | true =>
    obtain ⟨rfl, p⟩ := p
    exact first_swift_run p start o ops ledger walks options short watching channels staging fallback startup calls memory

end DispatchProof.Start
