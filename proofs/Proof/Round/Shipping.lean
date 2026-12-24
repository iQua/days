import Proof.Round.Serial
import Proof.Dispatch.WholeRun
import Proof.Round.Straight

/-! # The run of the shipped serial engine, up to a horizon

`whole_run` ([WholeRun.lean](../Dispatch/WholeRun.lean)) says what the shipped engine does with an accepted image, from the first event to the last. A
round needs the states in between. `shipped_run` has the premises of `whole_run` and gives the parts from which it is proved: the arms (`Shipped`)
and the first point of the run (`Point`). `Shipped.steps` goes from a point to the first one that is not before a horizon. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Start hiding State
open DispatchProof.Assembly
open Model (family)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {arms : model.TransitionHandler → Body Rows} {choice : Choice Rows}

/-- The calls of this run are those of the model. -/
theorem bound (m : Machine r) (each : ∀ h, Proves m choice h (arms h)) :
    Binding r.c r.d r.image (pinned (Dispatched arms) Model.origin) r.shape := by
  have arm : ∀ h, Arm m.buffer r.image (arms h) r.c.marks h := fun h => by
    rw [m.marks]
    exact ⟨(each h).protocol, (each h).handles (Stage.inRun m.reuse m.nodes m.stop (each h).protocol m.owned
      m.distinct m.marks m.mode h)⟩
  exact Arms.binding_decoded m.buffer arm m.nodes m.stop m.static (Model.valid_decoded m.ids)

/-- **A host is the first LP of the packets that it sends.** `HostArm.Relayed.first` gives it for a run without spraying. -/
def First (r : Setting HeapT M A Y) : Prop :=
  ∀ {p t : Nat} {m : NodeDescriptor}, m ∈ r.image.nodes → m.kind = .host → Next r.course p m.id t → (r.course p).head? = some m.id

/-- A run with Swift has no sprayer. -/
theorem first_of {t : Tables r.d r.image} {m : Machine r} (o : SwiftOpen m t) : First r := fun declared host next => by
  rw [o.mapped.course] at next ⊢; exact o.relayed.first o.unsprayed declared host next

/-- **The shipped serial engine on an accepted image**: its nine arms, and what they take from the validator. -/
structure Shipped (r : Setting HeapT M A Y) (t : Tables r.d r.image) (SWIFT : Bool) : Prop where
  machine : Machine r
  shared : Shared machine t
  proves : ∀ h, Proves machine (HostArm.wakeChoice r.port) h (ranBodies SWIFT r h)
  nodes : r.d.nodes = r.net.nodes.deref
  ops : r.d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch r.HPCC r.SPRAY SWIFT
  /-- The packet of a timer that carries no packet for later is there from the start, and it goes nowhere. -/
  tokens : ∀ p, (r.image.packetIdentity p).kind = .rocePacingTimer → Spare r.image r.facts r.x₀ p ∧ r.course p = [] ∧
    ∃ u, SwitchArm.content r.x₀ p = some u ∧ if SWIFT then HostArm.SwiftToken u.2.kind else HostArm.Token r.HPCC u.2.kind
  /-- A run with Swift has no spraying. -/
  ends : SWIFT = true → r.SPRAY = false ∧ First r
  /-- The number of a flow is its place. -/
  dense : ∀ (i : Nat) w, r.net.flows.val[i]? = some w → w.id.val = i
  /-- A run with HPCC has no Swift, no spraying and no selective repeat. The validator refuses the others. -/
  single : r.HPCC = true → SWIFT = false ∧ r.SPRAY = false ∧ r.net.host_states.val.any (·.roce_selective.isSome) = false
  /-- In a run with HPCC no route comes back to an LP. -/
  straight : r.HPCC = true → Straight r.net

/-- **A point of the run** between two calls, with the state `x`, the state `s` of the model, and the calls that are left. -/
structure Point (r : Setting HeapT M A Y) (last : Queue HeapT M) (final x : State) (s : MachineState Rows) (rest : List (Visit HeapT M State)) : Prop where
  calls : ∃ q y old ts, DispatchProof.Calls r.c r.d q x y old ts rest last final ∧ Represents r.c r.image q s
  memory : ∀ visit ∈ rest, StorageOK r.c visit
  sync : Synced r.image r.shape x s

/-- A step of the shipped engine, and the step of the model. -/
abbrev Taken (r : Setting HeapT M A Y) (SWIFT : Bool) (s : Step) (before : MachineState Rows) (b : Reply) (f : Frame Rows) : Prop :=
  Backed r.c r.d r.image (pinned (Dispatched (ranBodies SWIFT r)) Model.origin) r.shape s before b f

/-- What no call changes. -/
theorem still_of {x : State} {s : MachineState Rows} (sync : Synced r.image r.shape x s) : HostArm.Still r.net x :=
  sync.valid.2.2.2.2.2.2.2.2.2.still

/-- **The steps before a horizon**, for the shipped engine: from a point of the run to another. The horizon is not behind the end of the run. -/
theorem Shipped.steps {t : Tables r.d r.image} {SWIFT : Bool} (E : Shipped r t SWIFT) {horizon : Nat}
    (within : ∀ t ∈ r.d.cut, horizon ≤ t) (stops : horizon ≤ r.image.stopTimeNs + 1) {last : Queue HeapT M} {final x : State}
    {before : MachineState Rows} {log : List (Visit HeapT M State)} (P : Point r last final x before log) :
    ∃ done rest steps x' after, log = done ++ rest ∧ Serial r.c.marks r.HPCC r.SPRAY SWIFT horizon x before.pending steps x' after.pending ∧
      (∀ s ∈ steps, ∃ before b f, Taken r SWIFT s before b f) ∧ Point r last final x' after rest := by
  obtain ⟨⟨q, y, old, ts, calls, start⟩, memory, sync⟩ := P
  obtain ⟨done, rest, steps, q', x', y', old', ts', after, split, run, backed, calls', start', sync'⟩ :=
    steps_before (bound E.machine E.proves) (.of E.ops) E.machine.takes (fun sync => by rw [(still_of sync).image, E.nodes]) within stops
      calls memory start sync
  exact ⟨done, rest, steps, x', after, split, run, backed, ⟨_, _, _, _, calls', start'⟩, fun visit mem => memory visit (split ▸ List.mem_append_right _ mem), sync'⟩

/-- A token goes nowhere. -/
theorem token_spare {s : MachineState Rows} (init : InitialMachine r.image s) (sync : Synced r.image r.shape r.x₀ s) {p : Nat}
    (token : (r.image.packetIdentity p).kind = .rocePacingTimer) (loaded : r.values.loaded p ≠ none) (away : r.course p = []) : Spare r.image r.facts r.x₀ p := by
  obtain ⟨start, _, _, _, _, _, _, _, states, _⟩ := init
  have course := sync.valid.2.2.2.2.2.1
  refine ⟨loaded, fun n mem v at' inside => ?_, fun b mem brings eq => ?_⟩
  · cases Option.some.inj (at'.symm.trans (states n mem).1)
    have := course.held n mem p (List.mem_append_left _ inside)
    rw [away] at this; cases this
  · have pending : b ∈ s.pending := by rw [start]; exact (mem_insertEvents_iff ..).mpr (.inl mem)
    rcases brings with arrives | ⟨_, later⟩
    · have := (course.flying b pending arrives).1
      rw [eq, away] at this; cases this
    · rw [eq, token] at later; rcases later with h | h <;> cases h

/-- A state for an LP that the image does not have. The model needs some value there, and no theorem says anything about it. -/
def unused (im : Image) : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind := fun n => ⟨⟨false, 0, 0, [], [], match n.kind with
  | .host => ⟨⟨0#u64, ⟨[], 0⟩, none, false, alloc.vec.Vec.new _, alloc.vec.Vec.new _, Slice.new _, none, none, none, none, none, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩, none, [], im, fun _ => none⟩
  | .switch => ⟨0#u64, [], 0#u64, 0#u64, none, none, im, fun _ => none⟩⟩, [], [], []⟩

variable [Ord M] {HPCC SPRAY SWIFT : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

/-- **The parts of the run of the shipped driver**, for an accepted image: its arms, and its calls from the first state. The premises are those of
    `whole_run`. -/
theorem shipped_run (p : Admissible HPCC SPRAY SWIFT im)
    (start : Starts im mode x) {t : Tables d (first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (first HPCC SPRAY c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (watching : Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked)
    {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first HPCC SPRAY c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first HPCC SPRAY c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Point r last final x before log ∧ Shipped r t SWIFT := by
  intro r
  cases SWIFT with
  | false =>
    have p : Approved HPCC SPRAY im := p
    have linking := p.toScreened.linking watching
    have passed := p.passed start o
    have inner := p.decoding start o
    have dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i := fun i w at' => by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
      simpa [slice_val, eq] using flow_ids_dense passed.flowIds i (by simpa [slice_val] using inside)
    have machine := Passed.machine (l := first HPCC SPRAY c d sides im x log) passed start inner
    obtain ⟨init, whole⟩ := Passed.whole (l := first HPCC SPRAY c d sides im x log) passed start inner p.paced p.flowing
      (Passed.ported (l := first HPCC SPRAY c d sides im x log) passed start inner linking channels) (unused im) startup calls memory
    have arms := p.arms start o ops ledger walks linking channels staging machine
    exact ⟨_, init, ⟨⟨_, _, _, _, whole.calls, whole.start⟩, whole.memory, whole.sync⟩, machine, arms.toShared, arms.proves (prepared r.image (unused im)), o.nodes, ops,
      fun p kind => by
        obtain ⟨u, is, token⟩ := arms.tokens p kind
        have away := arms.mapped.away p kind
        exact ⟨token_spare init whole.sync kind (fun no => nomatch is.symm.trans no) away, away, u, is, token⟩, nofun, dense, fun on => ⟨rfl, p.alone on, p.apart on⟩, fun _ => .of o.tabled⟩
  | true =>
    obtain ⟨rfl, rfl, p⟩ := p
    have linking := p.toScreened.linking watching
    have passed := p.passed start o
    have inner := p.decoding start o
    have dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i := fun i w at' => by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
      simpa [slice_val, eq] using flow_ids_dense passed.flowIds i (by simpa [slice_val] using inside)
    have machine := Passed.machine (l := first false false c d sides im x log) passed start inner
    obtain ⟨init, whole⟩ := Passed.whole (l := first false false c d sides im x log) passed start inner p.paced p.flowing
      (Passed.ported (l := first false false c d sides im x log) passed start inner linking channels) (unused im) startup calls memory
    have arms := p.arms start o ops ledger walks linking channels staging machine
    exact ⟨_, init, ⟨⟨_, _, _, _, whole.calls, whole.start⟩, whole.memory, whole.sync⟩, machine, arms.toShared, arms.proves (prepared r.image (unused im)), o.nodes, ops,
      fun p kind => by
        obtain ⟨u, is, token⟩ := arms.tokens p kind
        have away := arms.mapped.away p kind
        exact ⟨token_spare init whole.sync kind (fun no => nomatch is.symm.trans no) away, away, u, is, token⟩, fun _ => ⟨arms.spray, first_of arms⟩, dense, nofun, fun _ => .of o.tabled⟩

end RoundProof
