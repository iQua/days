import Proof.Accept.Run
import Proof.Accept.FalconBegin
import Proof.Round.Setup.Ack

/-! # Every step of an accepted Falcon pair

An unsent flow needs no prehistory. A saved, active flow may resume with
the book of its steps and the origins of packets already in the network.
The driver, tables and execution are exactly those of `accepted_run`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof.Start Model Completion SwitchArm Assembly
open OnSpec.Falcon (Whole history Book PlacedPair)

variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} {last' : Notes} {e : FalconSource im}

omit [Ord M] in
/-- A sender needs the Swift handler. The receiver table also selects
    the port paths that move EACK bitmaps. -/
theorem Accepted.falcon_flags (a : Accepted HPCC SPRAY SWIFT TRIM im last') (z : e.Ends) :
    HPCC = false ∧ SWIFT = true ∧ TRIM = true := by
  have flags := flags_of a.driven a.unmixed
  have swift : SWIFT = true := by
    cases is : SWIFT with
    | true => rfl
    | false => exact (a.falcons.requires_swift (flags.swift.trans (congrArg ok is)) e.active).elim
  refine ⟨?_, swift, ?_⟩
  · cases is : HPCC with
    | false => rfl
    | true => exact (Bool.false_ne_true ((flags.alone is).2.symm.trans swift)).elim
  · cases is : TRIM with
    | true => rfl
    | false =>
      have off := (PortRows.plain (flags.plain is)).2.2.2
      have on := SetupProof.scans_acks (List.mem_of_getElem? z.slot) z.receiver
      cases Start.same (off.symm.trans on)

omit [Ord M] in
theorem FalconSource.Ends.position (z : e.Ends) (k : Nat) :
    PlacedPair (Start.first HPCC SPRAY TRIM c d sides im x log).setting (z.pair k) := by
  refine ⟨List.mem_map_of_mem e.member, congrArg EventProof.role e.role,
    ⟨_, _, _, _, e.slot, e.atIndex, rfl, e.kind, z.sender, rfl⟩,
    List.mem_map_of_mem z.member, congrArg EventProof.role z.role,
    ⟨_, z.flow, congrArg UScalar.val z.target.symm⟩, ?_⟩
  intro same
  have eq : e.node.id = z.node.id := UScalar.eq_of_val_eq (congrArg NodeDescriptor.id same)
  exact z.apart (z.source.trans (eq.trans z.target))

/-- **Continuation of a saved pair.** The cut relates both clocks, the
    two private rows, the ACK timer and every packet still in flight. -/
theorem accepted_falcon_with_history (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (z : e.Ends) {k : Nat} {b : Book}
    (cut : (history (Start.first HPCC SPRAY TRIM c d sides im x log).setting (z.pair k)).At before b) :
    Whole (Start.first HPCC SPRAY TRIM c d sides im x log).setting (z.pair k) before b frames after := by
  obtain ⟨rfl, rfl, rfl⟩ := a.falcon_flags z
  have watching : Watching im t.channels.controls.owners := by
    rcases tables.owners with ⟨plain, eq⟩ | ⟨plain, eq⟩ <;> rw [eq]
    · exact a.watching.1 plain
    · exact a.watching.2 plain
  exact OnSpec.Falcon.whole_on_spec a.premises.1.2 a.checked start o ops tables.used a.walks a.optioned a.shortened
    watching tables.channels (tables.marked ▸ a.premises.2) init run (z.position k) cut

/-- **Every step of a Falcon pair agrees with its specification.**
    The pair has not sent a frame at the first cut. It may still be
    waiting for a collective stage. The validator provides both rows,
    the initial book and the facts needed to start the induction. -/
theorem accepted_falcon_on_spec (a : Accepted HPCC SPRAY SWIFT TRIM im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (ranBodies SWIFT r)) origin) r.shape q before x y last final log frames after)
    (e : FalconSource im) (fresh : e.Unsent) :
    ∃ z : e.Ends, ∃ k,
      Whole (Start.first HPCC SPRAY TRIM c d sides im x log).setting (z.pair k) before z.first frames after := by
  obtain ⟨z⟩ := a.falcon_ends e
  let l := Start.first HPCC SPRAY TRIM c d sides im x log
  obtain ⟨k, initial⟩ := z.initial (r := l.setting) a fresh start run.began (z.pin (l := l) a start Start.first_whole)
  exact ⟨z, k, accepted_falcon_with_history a start o tables ops init run z initial⟩

end DispatchProof.Accept
