import Proof.Dispatch.StartArms
import Proof.Dispatch.StartStages
import Proof.Dispatch.StartLanes
import Proof.Dispatch.StartPorts

/-! # A run of the shipped Scalar engine without spraying and Swift

`first_run` is the first theorem about a whole run. The validator accepted the image, `new`
returned the state `x`, and the driver returned from its loop. Then the run is an execution of
the model with the bodies of the nine arms, and these bodies are lawful, so F1 to F5
([Lawful.lean](Lawful.lean)) hold for it. `HPCC` is the flag of the driver
(`image_has_hpcc`), on or off. `first_swift_run` ([SwiftComplete.lean](SwiftComplete.lean)) is the
same theorem for a run with Swift.

The theorem covers all transports except Swift, collectives whose stages use any of them, TCP
included, the five disciplines, PFC and credits. It does not cover spraying and Swift, a driver
that returns an error, and termination.

The premises are in three groups. `Approved` has the checks of the validator, `Driven` and `ops` the
driver and its tables, and the rest is the contract of the event queue and of the memory. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf pathsOf)

variable {HeapT M A Y : Type} [Ord M]

/-- **The run of the first theorem**: without spraying, a new packet meets the channel check of
    the validator, and each switch port keeps `Ported`. -/
noncomputable def first (HPCC : Bool) (c : Containers HeapT M A) (d : Driver A State Y) (sides : Sides) (im : Image) (x : State)
    (log : List (Visit HeapT M State)) : Launch HeapT M A Y where
  c := c
  d := d
  sides := sides
  HPCC := HPCC
  SPRAY := false
  fits := Edges.Fits im
  good := SwitchReady.Ported HPCC (imageAt sides false (Edges.Fits im) im x log) im
  im := im
  x := x
  log := log

/-- **What the validator checked**, beside `Passed`, for a run with or without Swift. `separate` is
    about the pairs with selective records. A run with HPCC has no selective records (`apart`). -/
structure Screened (HPCC : Bool) (im : Image) : Prop extends Passed im fun _ => none where
  bound : Bound im
  paced : Paced im
  flowing : Flowing im
  separate : Edges.Separate im
  apart : HPCC = true → im.host_states.val.any (·.roce_selective.isSome) = false
  /-- The limit of the present theorems. -/
  unsprayed : im.spray = none

/-- **The checks for a run without Swift**: each timer token is one of RoCE, or of HPCC in a run with HPCC. -/
structure Approved (HPCC : Bool) (im : Image) : Prop extends Screened HPCC im where
  ticks : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token HPCC d.kind

variable {HPCC : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

/-- The validator's tables of links and channels, read as facts about the image of the run. -/
theorem Passed.facts {l : Launch HeapT M A Y} {t : Tables l.setting.d l.setting.image}
    (p : Passed l.im (pathsOf l.setting.values.chosen)) (start : Starts l.im mode l.x) (o : Driven l.setting t) :
    Facts l.setting.image t.links.val t.channels.channels.val t.channels.control t.channels.notify := by
  have formed := (p.formed start o).1.1
  have nodes := o.tabled.nodes
  have same := o.tabled.links
  obtain ⟨links, linked, ids, ends, table⟩ := t
  dsimp only at same ⊢
  subst same
  refine table.facts nodes formed linked fun k mem => ?_
  obtain ⟨j, low, rfl⟩ := List.getElem_of_mem mem
  exact links_loop_facts l.d.nodes _ _ 0#usize rfl ends j low (by simp)

/-- The checks of the validator, for the paths of a run without spraying. -/
theorem Screened.passed (p : Screened HPCC im) : Passed im (pathsOf (first HPCC c d sides im x log).setting.values.chosen) := by
  rw [show pathsOf (first HPCC c d sides im x log).setting.values.chosen = fun _ => none from
    funext (Launch.unsprayed (l := first HPCC c d sides im x log) rfl)]
  exact p.toPassed

/-- **The premises that the arms share**, with and without Swift. -/
theorem Screened.shared (p : Screened HPCC im)
    (start : Starts im mode x) {t : Tables d (first HPCC c d sides im x log).setting.image}
    (o : Driven (first HPCC c d sides im x log).setting t) {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last im)
    (linking : Linking HPCC im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) :
    Shared (Passed.machine (l := first HPCC c d sides im x log) p.passed start o) t :=
  have plain : Flat (first HPCC c d sides im x log).setting := ⟨rfl, p.apart⟩
  have passed := p.passed (c := c) (d := d) (sides := sides) (x := x) (log := log)
  { declared := Launch.declared
    mapped := Driven.mapped (l := first HPCC c d sides im x log) o p.toPassed.placed
    covered := Launch.covered (l := first HPCC c d sides im x log) rfl rfl o.tabled ledger walks
    listed := Launch.listed
    accepted := Passed.accepted (l := first HPCC c d sides im x log) p.toPassed start p.toPassed.single
    staffed := staging.staffed
    packetArrival := ⟨plain, p.toPassed.nonempty p.toPassed.single p.bound, fun _ fits => fits⟩
    remoteArrival := ⟨plain, runImage_armed, p.bound.controlled, p.toPassed.pinned (l := first HPCC c d sides im x log), p.separate, staging.timers,
      fun _ => Iff.rfl⟩
    switchReady := ⟨by change im.spray.isSome = false; rw [p.unsprayed]; rfl, rfl, frame_fits im⟩
    switchArrival := ⟨p.flowing.classed, Launch.rooted (l := first HPCC c d sides im x log) linking⟩
    timeout := ⟨plain, fun _ fits => fits⟩
    pacing := ⟨plain, Launch.ways (l := first HPCC c d sides im x log) passed o.tabled channels
      (Passed.formed (l := first HPCC c d sides im x log) passed start o).1.1
      (Passed.facts (l := first HPCC c d sides im x log) passed start o) staging start (fun _ fits => fits.noticed), staging.timers, fun _ fits => fits⟩ }

/-- **The premises of the nine arms**, for the run of the first theorem. -/
theorem Approved.arms (p : Approved HPCC im)
    (start : Starts im mode x) {t : Tables d (first HPCC c d sides im x log).setting.image}
    (o : Driven (first HPCC c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC false false)
    {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last im)
    (linking : Linking HPCC im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) :
    Open (Passed.machine (l := first HPCC c d sides im x log) p.passed start o) t :=
  { p.toScreened.shared start o ledger walks linking channels staging with
    enters := Into.enters ops
    tokens := Launch.loaded (l := first HPCC c d sides im x log) start rfl p.ticks }

/-- **The run of the shipped driver**, for an accepted image without spraying and Swift.

It is about the events and the state: hosts, switches, queues, packets and new events. It says
nothing about the engine's summary counters, retained descriptors and arrival, departure and
scheduler rows: seven bodies record nothing, and no arm compares its record with the one that Rust
wrote ([ASSUMPTIONS.md](ASSUMPTIONS.md)). For these fields, "the run's result" in F2, F3 and F5 is
the result of the model. -/
theorem first_run (p : Approved HPCC im)
    (start : Starts im mode x) {t : Tables d (first HPCC c d sides im x log).setting.image}
    (o : Driven (first HPCC c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC false false) {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (linking : Linking HPCC im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first HPCC c d sides im x log).setting.image q)
    (calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first HPCC c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Lawful r.image r.port.choice (Dispatched (bodies r)) ∧
      ∃ frames after, Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log
        frames after := by
  intro r
  obtain ⟨init, whole⟩ := Passed.whole (l := first HPCC c d sides im x log) p.passed start o p.paced p.flowing
    (Passed.ported (l := first HPCC c d sides im x log) p.passed start o linking channels) fallback startup calls memory
  exact ⟨_, init, (p.arms start o ops ledger walks linking channels staging).assembled whole⟩

end DispatchProof.Start
