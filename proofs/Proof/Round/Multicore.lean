import Proof.Accept.SwiftEnds
import Proof.Accept.SenderKinds
import Proof.Round.Accepted
import Proof.Round.Opens
import Proof.Round.Ahead

/-! # A run of the multicore engine on an accepted image

`accepted_multicore` joins the parts of this folder: the serial run of an accepted image (`accepted_shipped`), the workers at the start (`Opening.opens`), and the rounds
(`Shipped.multicore`). -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly
open Opening (Handed seated)
open LocalProof (Node)

variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT : Bool} {c : Containers HeapT M A} {d : Driver A Start.State Y} {sides : Sides} {im : Image} {x : Start.State}
  {log : List (Visit HeapT M Start.State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- An accepted image has what a run with Swift needs. -/
theorem swift_pairs (a : Accepted HPCC SPRAY SWIFT im last') (start : Start.Starts im mode x) : SwiftPairs (Start.first HPCC SPRAY c d sides im x log).setting :=
  ⟨a.swift_ends, fun _ mem _ sender _ is _ => a.swift_typed start mem sender is⟩

/-- **The multicore engine ends in the state of the serial engine**, for an accepted image.

    The serial engine starts with the state `x` that `new` returns, and it makes the calls `log` until its queue is `last` and its state `final`. For each LP `n`, `new_local` returns the state
    `y n` for the packets that the loader gives it (`Handed`), and the worker has the events of the image for `n`. The workers make rounds until `next_horizon` returns no further horizon, and
    then they have `w`. Then all workers together have the last state of the serial engine, with its pending events and its records.

    `full` says that the run goes to the stop time. -/
theorem accepted_multicore (a : Accepted HPCC SPRAY SWIFT im last')
    -- the serial engine
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {t : Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first HPCC SPRAY c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the workers at the start
    {T : Type} {src : Node → TcpProof.Bank.Next T Packet} {it : Node → T} {resident : Node → List Packet} {segments : Node → Slice Packet} {pin : Node → Nat → Prop} {y : Node → Start.State}
    (locals : ∀ n ∈ im.nodes.val, TcpProof.Bank.Reads (src n) (it n) (resident n) ∧
      scalar.TransitionState.new_local (src n) im n (it n) (segments n) mode = ok (.Ok (y n)))
    (handed : Handed im (Left (Start.first HPCC SPRAY c d sides im x log).setting) resident pin segments)
    -- the rounds
    (full : ∀ t ∈ d.cut, im.stop_time_ns.val < t) {delay : Option U64} {stop : U128} {w : Node → Seat}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1)
    (rounds : Rounds c.marks HPCC SPRAY im.nodes.val pin delay stop (seated c.marks (canonicalizeEvents (im.initial_events.val.map (project c.marks))) y) w) :
    let r := (Start.first HPCC SPRAY c d sides im x log).setting
    ∃ after, Point r last final final after [] ∧ Whole c.marks (Left r) pin (x, y) final after.pending [] w := by
  intro r
  have start : Start.Starts im mode x := new_starts new
  obtain ⟨before, init, P, E⟩ := accepted_shipped a start o tables ops startup calls memory
  obtain ⟨W, form, pinned⟩ := Opening.opens a new locals handed P init E
  have same : before.pending = canonicalizeEvents (im.initial_events.val.map (project c.marks)) := by
    rw [init.1, show c.marks = _ from E.machine.marks]
    exact congrArg canonicalizeEvents (List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)).symm
  rw [← same] at rounds
  exact E.multicore (fun _ => ⟨_, accepted_ahead a start⟩) full pinned (least.trans least_delay.symm) ends rounds P W form fun _ => swift_pairs a start

end RoundProof
