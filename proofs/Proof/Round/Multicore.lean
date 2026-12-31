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
variable {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A Start.State Y} {sides : Sides} {im : Image} {x : Start.State}
  {log : List (Visit HeapT M Start.State)} {mode : scalar.ObservationMode} {last' : Notes}

omit [Ord M] in
/-- An initial Falcon packet or sender identifies a receiver at the target.
    The receiver's table makes the worker use the Swift dispatcher. -/
theorem falcon_targets (a : Accepted HPCC SPRAY SWIFT TRIM im last') : FalconTargets im := by
  intro id active
  have pair : ∃ f rx, HostArm.flowOf im id = some f ∧ falconReceiver im f = some rx := by
    rcases active with ⟨s, ms, g, mg, rfl, tag⟩ | ⟨q, mq, rfl, tag⟩
    · obtain ⟨i, at'⟩ := List.getElem?_of_mem mg
      cases kind : g.kind <;> simp [HostArm.fixedOf, kind, HostArm.Transport.isFalcon] at tag
      obtain ⟨f, _, rx, look, _, read, _⟩ := a.falcons.pairs s ms i g at' _ kind
      exact ⟨f, rx, look, read⟩
    · obtain ⟨f, _, rx, look, _, read, _⟩ := a.falcons.packets q mq tag
      exact ⟨f, rx, look, read⟩
  obtain ⟨f, rx, look, read⟩ := pair
  obtain ⟨mf, id⟩ := Wiring.flow_known look
  obtain ⟨d, s, at', slot, found⟩ := FalconEnds.read read
  refine ⟨f, by simpa [slice_val] using mf, id, d, List.mem_of_getElem? at',
    UScalar.eq_of_val_eq (a.dense _ _ at'), s, slot, ?_⟩
  exact List.ne_nil_of_mem (OnSpec.Falcon.receiver_mem found)

omit [Ord M] in
/-- An accepted image has what a run with Swift needs. -/
theorem swift_pairs (a : Accepted HPCC SPRAY SWIFT TRIM im last') (start : Start.Starts im mode x) : SwiftPairs (Start.first HPCC SPRAY TRIM c d sides im x log).setting :=
  ⟨a.swift_ends, falcon_targets a, a.falcon_boot, fun _ mem _ sender _ is _ held k =>
    k.elim (fun swift => .inl (a.swift_typed start mem sender is held swift))
      (fun falcon => .inr (a.falcon_typed start mem sender is held falcon))⟩

/-- **Each table of SACK blocks in the image lists its replies in ascending order of the packet.** In Rust the table is a `BTreeMap`, which has no other order. Here
    it is a list, so a theorem about a run has to say it. -/
def SackOrdered (im : Image) : Prop :=
  (∀ h ∈ im.host_states.val, (LocalProof.hostRows h false).entries.Pairwise (·.1.val < ·.1.val)) ∧
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, (LocalProof.portRows q).entries.Pairwise (·.1.val < ·.1.val)

omit [Ord M] in
/-- **At the start no blocks and no telemetry records are on their way.** -/
theorem accepted_clear (a : Accepted HPCC SPRAY SWIFT TRIM im last') (start : Start.Starts im mode x) (ordered : SackOrdered im) : Clear HPCC x := by
  have match' {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {i : Nat} {b : β} (at' : ys[i]? = some b) : ∃ c ∈ xs, R c b := by
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
    exact ⟨xs[i]'(h.length_eq ▸ inside), List.getElem_mem _, List.forall₂_iff_get.mp h |>.2 i _ _⟩
  refine ⟨.start ⟨fun i s here => ?_, fun i s q here first => ?_⟩ start.whole, fun on => ⟨_, accepted_ahead a start⟩⟩
  · obtain ⟨h, inside, copy, _⟩ := match' start.hosts here
    rw [copy]
    intro bitmap
    cases bitmap with
    | false => exact ordered.1 h inside
    | true => exact a.bitmap_order h inside
  · obtain ⟨w, inside, _, queues⟩ := match' start.switches here
    obtain ⟨u, inside', copy, _⟩ := match' queues first
    have same' : LocalProof.portRows q = LocalProof.portRows u := by
      rw [copy]
      change SwitchArm.optionsOf (u.pfc.map _) = SwitchArm.optionsOf u.pfc
      rcases u.pfc with _ | _ | _ | _ | _ | _ <;> rfl
    rw [same']; exact ordered.2 w inside u inside'

/-- **The multicore engine ends in the state of the serial engine**, for an accepted image.

    The serial engine starts with the state `x` that `new` returns, and it makes the calls `log` until its queue is `last` and its state `final`. For each LP `n`, `new_local` returns the state
    `y n` for the packets that the loader gives it (`Handed`), and the worker has the events of the image for `n`. The workers make rounds until `next_horizon` returns no further horizon, and
    then they have `w`. Then all workers together have the last state of the serial engine, with its pending events and its records.

    `full` says that the run goes to the stop time. `ordered` is a fact about the type of a table of SACK blocks (`SackOrdered`). -/
theorem accepted_multicore (a : Accepted HPCC SPRAY SWIFT TRIM im last') (ordered : SackOrdered im)
    -- the serial engine
    (new : scalar.TransitionState.new im mode = ok (.Ok x)) {t : Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (startup : Startup c (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    -- the workers at the start
    {T : Type} {src : Node → TcpProof.Bank.Next T Packet} {it : Node → T} {resident : Node → List Packet} {segments : Node → Slice Packet} {pin : Node → Nat → Prop} {y : Node → Start.State}
    (locals : ∀ n ∈ im.nodes.val, TcpProof.Bank.Reads (src n) (it n) (resident n) ∧
      scalar.TransitionState.new_local (src n) im n (it n) (segments n) mode = ok (.Ok (y n)))
    (handed : Handed im (Left (Start.first HPCC SPRAY TRIM c d sides im x log).setting) resident pin segments)
    -- the rounds
    (full : ∀ t ∈ d.cut, im.stop_time_ns.val < t) {delay : Option U64} {stop : U128} {w : Node → Seat}
    (least : delay.map (·.val) = (im.channels.val.map (·.min_delay_ns.val)).min?) (ends : stop.val = im.stop_time_ns.val + 1)
    (rounds : Rounds c.marks HPCC SPRAY im.nodes.val pin delay stop (seated c.marks (canonicalizeEvents (im.initial_events.val.map (project c.marks))) y) w) :
    let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
    ∃ after, Point r last final final after [] ∧ Whole c.marks (Left r) pin (x, y) final after.pending [] w := by
  intro r
  have start : Start.Starts im mode x := new_starts new
  obtain ⟨before, init, P, E⟩ := accepted_shipped a start o tables ops startup calls memory
  obtain ⟨W, form, pinned⟩ := Opening.opens a new locals handed P init E
  have same : before.pending = canonicalizeEvents (im.initial_events.val.map (project c.marks)) := by
    rw [init.1, show c.marks = _ from E.machine.marks]
    exact congrArg canonicalizeEvents (List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)).symm
  rw [← same] at rounds
  exact E.multicore (accepted_clear a start ordered) full pinned (least.trans least_delay.symm) ends rounds P (E.initial_prior P init) W form fun _ => swift_pairs a start

end RoundProof
