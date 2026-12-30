import Proof.Dispatch.Marks
import Proof.Accept.Run

/-! # The serial engine as one call of `drive`

The theorems about the serial engine speak of the list of its calls (`Calls`), and the setting of the run reads the marks of the packets from this list. This file takes both away from
the premises. `run_scalar_event_loop_inner` (scalar.rs) makes three calls: `TransitionState::new`, `ScalarFutureEvents::load` and `drive`. If they return `Ok`, then there is a list of calls with all that the
theorems ask for (`looped`). -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly

variable {HeapT M A Y : Type}

/-! ## The tables of the validator -/

section
variable {S S' : StateFamily} {i : SimulationImage S} {i' : SimulationImage S'} {d : Driver A Start.State Y}
  {links : Slice RustTime.image.LinkDescriptor} {channels : Slice RustTime.image.RemoteChannel}

/-- What the tables of the validator read of the model image. -/
structure SameTables (i : SimulationImage S) (i' : SimulationImage S') : Prop where
  nodes : i'.nodes = i.nodes
  places : i'.physicalSwitch = i.physicalSwitch
  links : i'.links = i.links
  channels : i'.channels = i.channels
  notices : i'.notifyFlows = i.notifyFlows

theorem SameTables.place (same : SameTables i i') (n : NodeDescriptor) : DispatchProof.placeOf i' n = DispatchProof.placeOf i n := by unfold DispatchProof.placeOf; rw [same.places]

theorem SameTables.role (same : SameTables i i') {n : Nat} {k : NodeKind} (h : HasRole i n k) : HasRole i' n k := by
  unfold HasRole at h ⊢; rw [same.nodes]; exact h

def SameTables.control (same : SameTables i i') {l : List (Nat × Nat)} : Control i links channels l → Control i' links channels l
  | .pause hw table placed owners claims switches installed =>
    .pause hw table (fun n mem => (placed n (same.nodes ▸ mem)).trans (same.place n).symm) owners claims (fun m mem => same.role (switches m mem)) installed
  | .credit hw table placed owners claims switches granted =>
    .credit hw table (fun n mem => (placed n (same.nodes ▸ mem)).trans (same.place n).symm) owners claims (fun m mem => same.role (switches m mem)) granted

theorem SameTables.owners (same : SameTables i i') {l : List (Nat × Nat)} (k : Control i links channels l) : (same.control k).owners = k.owners := by cases k <;> rfl

def SameTables.notifies (same : SameTables i i') {l : List Nat} (k : Notifies d i links channels l) : Notifies d i' links channels l :=
  { k with decoded := by rw [same.notices]; exact k.decoded }

def SameTables.table (same : SameTables i i') (k : ChannelTable d i links) : ChannelTable d i' links :=
  { k with
    decoded := k.decoded.trans same.channels.symm
    controls := same.control k.controls
    notifies := same.notifies k.notifies }

/-- The tables of one image are those of the other. -/
def SameTables.tables (same : SameTables i i') (t : Tables d i) : Tables d i' :=
  { t with
    linked := t.linked.trans same.links.symm
    channels := same.table t.channels }

end

section
variable [Ord M] {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {sides : Sides} {im : Image} {x : Start.State} {mode : scalar.ObservationMode} {last' : Notes}

/-- **The arguments with which `run_scalar_event_loop_inner` calls `drive`**: the four handler flags, and the nodes and the stop of the image.
    The last flag enables trimming, marking at departure and SACK. PLB also enables it. -/
abbrev scalarDriver (HPCC SPRAY SWIFT TRIM hot : Bool) (copy : core.marker.Copy A) (callback : core.ops.function.FnMut Y (ObservationArgs Start.State) Unit) (im : Image) (horizon : Option U64) :
    Driver A Start.State Y where
  hot := hot
  copy := copy
  ops := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM
  callback := callback
  nodes := im.nodes.deref
  stop := im.stop_time_ns
  horizon := horizon

omit [Ord M] in
/-- No table of the validator depends on the log or on the marks. So a premise about the tables can take any log, and the theorems take the empty one. -/
theorem same_tables (c' : Containers HeapT M A) (d : Driver A Start.State Y) (log log' : List (Visit HeapT M Start.State)) :
    SameTables (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image (Start.first HPCC SPRAY TRIM c' d sides im x log').setting.image := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The marks of the run with this log. They are read from the first state that has the packet. -/
noncomputable def marksOf (SPRAY : Bool) (im : Image) (x : Start.State) (log : List (Visit HeapT M Start.State)) : Mark := (valuesAt SPRAY (Edges.Fits im) im x log).marks

omit [Ord M] in
/-- **A serial run that returned gives all that the theorems about its calls ask for.** The three calls of `run_scalar_event_loop_inner` returned `Ok`: `new` the state `x`, `load` the queue `q`, and `drive` the
    queue `last` and the state `final`. Then there is a list `log` of calls, and the premises of `accepted_shipped` hold for it, with the marks of this list. -/
theorem looped (a : Accepted HPCC SPRAY SWIFT TRIM im last') (start : Start.Starts im mode x) {hot : Bool} {copy : core.marker.Copy A}
    {callback : core.ops.function.FnMut Y (ObservationArgs Start.State) Unit} {horizon : Option U64} {q last : Queue HeapT M} {y₀ : Y} {final : Start.State}
    (load : fel.ScalarFutureEvents.load c.store.heap c.store.map copy c.alloc im.initial_events.deref c.env = ok (.Ok q))
    (loop : scalar.drive hot c.store.heap c.store.map c.search.ops (scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM) c.storage callback copy c.alloc q im.nodes.deref
      im.stop_time_ns horizon x y₀ c.env = ok (.Ok (), last, final))
    (memory : LiveStorage c (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) q x y₀ last final)
    {t : Tables (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) (Start.first HPCC SPRAY TRIM c (scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon) sides im x []).setting.image}
    (tables : Tables' last' t) (tabled : Wiring.Tabled _ _ im t) :
    let d := scalarDriver HPCC SPRAY SWIFT TRIM hot copy callback im horizon
    ∃ log, let c' := c.marked (marksOf SPRAY im x log)
      ∃ t : Tables d (Start.first HPCC SPRAY TRIM c' d sides im x log).setting.image, Start.Driven (Start.first HPCC SPRAY TRIM c' d sides im x log).setting t ∧ Tables' last' t ∧
        Nonempty (Startup c' (Start.first HPCC SPRAY TRIM c' d sides im x log).setting.image q) ∧
        DispatchProof.Calls c' d q x y₀ (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final ∧ ∀ visit ∈ log, StorageOK c' visit := by
  intro d
  obtain ⟨log, calls⟩ := driven_log (d := d) loop memory
  have same := same_tables (HPCC := HPCC) (SPRAY := SPRAY) (TRIM := TRIM) (sides := sides) (im := im) (x := x) (c := c) (c.marked (marksOf SPRAY im x log)) d [] log
  refine ⟨log, same.tables t, ?_, ?_, ⟨?_⟩, calls _⟩
  · exact
    { nodes := rfl
      stop := rfl
      valid := ⟨⟨a.nodeIds, a.events.some⟩⟩
      ops := ⟨SWIFT, rfl⟩
      tabled := ⟨tabled.nodes, tabled.links, tabled.flows, tabled.routes⟩
      marks := rfl }
  · exact ⟨tables.channels, by rw [show (same.tables t).channels.controls.owners = _ from same.owners _]; exact tables.owners, tables.marked, ⟨tables.used.bounds, tables.used.empty, tables.used.served⟩⟩
  · exact
    { events := im.initial_events.deref
      same := by
        rw [slice_val]
        exact List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)
      copy := copy
      load := load }

end

end RoundProof
