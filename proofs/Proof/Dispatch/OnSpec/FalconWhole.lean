import Proof.Dispatch.OnSpec.FalconRun
import Proof.Dispatch.OnSpec.SwiftRun

/-! # Every step of a Falcon pair in a shipped execution

The driver uses the Swift set of handlers and the port option for reply
rows when Falcon is present. The latter also carries the two EACK words.
The spray flag can have either value. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Pair} {b : Book}
  {before after : MachineState Rows} {frames : List (Frame Rows)}

def Step (run : Setting HeapT M A Y) (p : Pair) (seq : U64) (f : Frame Rows) : Prop :=
  SwiftOnSpec run seq f ∧
    ∃ m u b b', (history run p).At m b ∧ Crossing run m f u ∧ Actions run p m b seq f ∧
      (history run p).Advances u b f b' ∧ (history run p).At u b'

/-- A single history, and both the shared row and the pair's laws for
    each invocation at the cursor of that invocation. -/
structure Whole (run : Setting HeapT M A Y) (p : Pair) (before : MachineState Rows) (first : Book)
    (frames : List (Frame Rows)) (after : MachineState Rows) : Prop extends FollowsSpec run p before first frames after where
  each : ∀ f ∈ frames, Numbered (Step run p) f

theorem FollowsSpec.whole (tr : FollowsSpec run p before b frames after)
    (rows : ∀ f ∈ frames, Numbered (SwiftOnSpec run) f) : Whole run p before b frames after := by
  refine ⟨tr, ?_⟩
  obtain ⟨_, trace⟩ := tr.trace
  intro f mem
  obtain ⟨m, u, b, b', old, crossing, change, kept⟩ := trace.each f mem
  obtain ⟨seq, number, act⟩ := tr.actions f mem crossing old
  obtain ⟨other, next, row⟩ := rows f mem
  cases UScalar.eq_of_val_eq (number.trans next.symm)
  exact ⟨seq, number, row, m, u, b, b', old, crossing, act, change, kept⟩

variable {SPRAY : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)}
  {mode : scalar.ObservationMode} {q last : FelProof.Live.Queue HeapT M} {y : Y}

/-- **Every step of this pair agrees with Falcon.** The execution is the
    one supplied by the driver. The first cut is built from the accepted
    image for a fresh pair or supplied with a saved pair's history. -/
theorem whole_on_spec [Ord M] (a : Start.SwiftApproved SPRAY im) (checks : Checked im)
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first false SPRAY true c d sides im x log).setting.image}
    (o : Start.Driven (Start.first false SPRAY true c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false SPRAY true true)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Start.Optioned true im) (short : 0 < Start.headerSize im → Wiring.Shortened n notes im (Start.headerSize im))
    (watching : Start.Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Start.Staging im t.channels.notifies.marked)
    (init : InitialMachine (Start.first false SPRAY true c d sides im x log).setting.image before)
    (exec : let r := (Start.first false SPRAY true c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    (position : PlacedPair (Start.first false SPRAY true c d sides im x log).setting p)
    (initial : (history (Start.first false SPRAY true c d sides im x log).setting p).At before b) :
    Whole (Start.first false SPRAY true c d sides im x log).setting p before b frames after := by
  let l := Start.first false SPRAY true c d sides im x log
  have boot := a.boot position.active
  have inner := a.toScreened.decoding start o
  have machine := Start.Passed.machine (l := l) (a.toScreened.passed start o) start inner Start.first_whole
  have accepted := Start.Passed.accepted (l := l) a.toPassed start Start.first_whole a.toPassed.single
  have pr : Premises l.setting :=
    ⟨machine, Start.Launch.listed, ⟨t, Start.Decoding.mapped (l := l) inner a.toPassed.placed⟩, rfl, rfl,
      rfl, rfl, rfl, ⟨_, start⟩, accepted.one, a.bound, boot.hosts, a.separatePackets, a.sources⟩
  have arms := a.arms start o ops ledger walks options short (a.toScreened.linking watching) channels staging machine
  have calls := Assembly.Guarded.through (arms.proves before) init exec
  have rest := Resting.initial pr.first pr.bound.ascending pr.nodes pr.events pr.listed start exec.began init
  exact (follow pr boot accepted.small rfl rest calls position initial).whole (swift_run_on_spec a checks start o init exec)

end DispatchProof.OnSpec.Falcon
