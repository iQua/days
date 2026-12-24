import Proof.Accept.Run
import Proof.Accept.RenoWhole
import Proof.Horizon.Accepted
import Proof.Round.Rounds

/-! # The rounds of an accepted image

`accepted_shipped` is `shipped_run` for an image that the validator accepted: what the theorems of this folder take from the serial run then follows from the acceptance, as in
`accepted_run`. The run of [RenoWhole.lean](../Accept/RenoWhole.lean) is a case for each theorem about the serial side. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof DispatchProof.Start DispatchProof.Accept Model Completion SwitchArm Assembly

section
variable {HeapT M A Y : Type} [Ord M]
variable {HPCC SPRAY SWIFT : Bool} {c : Containers HeapT M A} {d : Driver A Start.State Y} {sides : Sides} {im : Image} {x : Start.State}
  {log : List (Visit HeapT M Start.State)} {mode : scalar.ObservationMode} {last' : Notes}

/-- A state for an LP that the image does not have. The model needs some value there, and no theorem says anything about it. -/
def unused (im : Image) : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind := fun n => ⟨⟨false, 0, 0, [], [], match n.kind with
  | .host => ⟨⟨0#u64, ⟨[], 0⟩, none, false, alloc.vec.Vec.new _, alloc.vec.Vec.new _, Slice.new _, none, none, none, none, none, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩, none, [], im, fun _ => none⟩
  | .switch => ⟨0#u64, [], 0#u64, 0#u64, none, none, im, fun _ => none⟩⟩, [], [], []⟩

/-- **The run of the shipped driver on an accepted image**, with what the theorems about rounds need of it. The premises are those of `accepted_run`. -/
theorem accepted_shipped (a : Accepted HPCC SPRAY SWIFT im last')
    (start : Start.Starts im mode x) {t : Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) (tables : Tables' last' t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : Start.State}
    (startup : Startup c (Start.first HPCC SPRAY c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (Start.first HPCC SPRAY c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Point r last final x before log ∧ Shipped r t SWIFT := by
  have watching : Watching im t.channels.controls.owners := by
    rcases tables.owners with ⟨plain, eq⟩ | ⟨plain, eq⟩ <;> rw [eq]
    · exact a.watching.1 plain
    · exact a.watching.2 plain
  exact shipped_run a.premises.1 start o ops tables.used a.walks watching tables.channels (tables.marked ▸ a.premises.2) fallback startup calls memory

omit [Ord M] in
/-- The least delay that the code computes from the channels of the image is the one of the model. -/
theorem least_delay : minimumChannelDelay (Start.first HPCC SPRAY c d sides im x log).setting.image = (im.channels.val.map (·.min_delay_ns.val)).min? := by
  have same (control : List (Nat × Nat)) (notify : List Nat) : ((im.channels.val.mapIdx (channelAt control notify)).map (·.minDelayNs)) =
      im.channels.val.map (·.min_delay_ns.val) := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
    cases im.channels.val[i]? <;> rfl
  rw [HorizonProof.channel_delay]
  exact congrArg List.min? (same _ _)

end

/-! ## A concrete run -/

section
variable {HPCC SPRAY SWIFT : Bool} {im : Image} {horizon : U64} {last : Notes} {x : Start.State} {log : List (Visit L L Start.State)}

/-- The queue of the serial engine at the start of an evaluated run. -/
def started_up (start : Start.Starts im .Summary x) {q : Pending} (load : loaded im = ok q) :
    Startup (containers (marking (HPCC := HPCC) im x log)) (launch (HPCC := HPCC) (SPRAY := SPRAY) SWIFT im horizon x log).setting.image q where
  events := im.initial_events.deref
  same := by
    rw [slice_val]
    exact List.map_congr_left fun e mem => congrArg (EventProof.wire e) (start.bits mem)
  copy := Lists.copy
  load := by
    unfold loaded at load
    obtain ⟨r, load, same⟩ := success_bind load
    cases r with
    | Err => simp at same
    | Ok => cases ok_injective same; exact load

/-- An image of the witnesses of `Accept` whose run is evaluated meets the premises of `accepted_shipped`. -/
theorem evaluated (k : Checks im last) (a : Accepted HPCC false SWIFT im last) {q q' : Pending} {x' : Start.State} (new : Accept.started im = ok x) (load : loaded im = ok q)
    (run : ∀ marks, Ran (HPCC := HPCC) SWIFT im horizon marks q x (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) log q' x') :
    let r := (launch (HPCC := HPCC) SWIFT im horizon x log).setting
    Start.Starts im .Summary x ∧ ∃ t before, InitialMachine r.image before ∧ Point r q' x' x before log ∧ Shipped r t SWIFT := by
  have start : Start.Starts im .Summary x := by
    unfold Accept.started at new
    obtain ⟨r, new, same⟩ := success_bind new
    cases r with
    | Err => simp at same
    | Ok => cases ok_injective same; exact new_starts k.packets k.placed new
  have startup := started_up (HPCC := HPCC) (SPRAY := false) (SWIFT := SWIFT) (horizon := horizon) (log := log) start load
  obtain ⟨calls, memory⟩ := run (marking (HPCC := HPCC) im x log)
  let _ : Ord L := ⟨fun _ _ => .eq⟩
  obtain ⟨before, init, point, shipped⟩ := accepted_shipped a start (k.driven a) (k.agree a) rfl (k.fallback (HPCC := HPCC) (SPRAY := false) (SWIFT := SWIFT) (horizon := horizon) (x := x) (log := log)) startup calls memory
  exact ⟨start, _, before, init, point, shipped⟩

end

open DispatchProof.Accept.Reno.Whole in
/-- **The serial run of the accepted Reno image**: one flow over one switch, with its stop at 499 ns. The least delay of a channel is 1 ns, so the first horizon is 1. The
    steps before it start from the state of the image, there is at least one, and they meet all that a round needs of the serial run. So `accepted_shipped`,
    `Shipped.steps`, `Shipped.settled`, `Shipped.passes` and `Shipped.course` have a case. -/
theorem reno_serial :
    let r := (launch (HPCC := false) false Reno.Whole.compiled 500#u64 start.state log).setting
    ∃ (t : Tables r.d r.image) (before : MachineState Rows), InitialMachine r.image before ∧ Shipped r t false ∧ Point r two.out two.state start.state before log ∧
      ∃ (steps : List Step) (x : Start.State) (after : MachineState Rows) (rest : List (Visit L L Start.State)), steps ≠ [] ∧
        Serial r.c.marks false false false 1 start.state before.pending steps x after.pending ∧
        Course r.c.marks false (Left r) (Stands r false) 1 steps x after.pending ∧ Point r two.out two.state x after rest := by
  intro r
  obtain ⟨-, t, before, init, P, E⟩ := evaluated checks accepts start.state_eq start.out_eq ran
  have least : minimumChannelDelay r.image = some 1 := by
    refine least_delay.trans ?_
    rw [channels_is]; rfl
  obtain ⟨_, rest, steps, x, after, _, serial, course, P'⟩ := E.course P (horizon := 1) (fun t cut => by cases cut; decide) (by
    have stop : r.image.stopTimeNs = 499 := congrArg UScalar.val stop_is
    change 1 ≤ globalHorizon r.image before
    simp only [globalHorizon, least, stopExclusive, stop]
    generalize minimumLPFrontier r.image before = first
    cases first with
    | none => exact Nat.le_add_left 1 499
    | some S => exact Nat.le_min.mpr ⟨Nat.le_add_left 1 499, Nat.le_add_left 1 S⟩)
  refine ⟨t, before, init, E, P, steps, x, after, rest, ?_, serial, course, P'⟩
  rintro rfl
  have late : ∀ e ∈ before.pending, 1 ≤ e.key.timeNs := by
    generalize before.pending = es, after.pending = es' at serial
    cases serial with
    | over late => exact late
  let first : Raw := ⟨⟨0#u64, 0#u16, 0#u64, 0#u64⟩, 0#u64, .PacketArrival, 0#u64⟩
  have event : first ∈ Reno.Whole.compiled.initial_events.val := by rw [events_is]; exact List.mem_singleton.mpr rfl
  have pending : project (bitOf Reno.Whole.compiled) first ∈ before.pending := by rw [init.1]; exact (mem_insertEvents_iff ..).mpr (.inl (List.mem_map_of_mem event))
  exact absurd (late _ pending) (by simp [first, project, wire, key])

end RoundProof
