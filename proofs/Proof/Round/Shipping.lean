import Proof.Round.Serial
import Proof.Round.Routed
import Proof.Dispatch.WholeRun
import Proof.Round.Straight
import Proof.Local.HostRoute

/-! # The run of the shipped serial engine, up to a horizon

`whole_run` ([WholeRun.lean](../Dispatch/WholeRun.lean)) says what the shipped engine does with an accepted image, from the first event to the last. A
round needs the states in between. `shipped_run` also takes the equation for the pool's port flag, proved in [Accepted.lean](Accepted.lean).
It gives the arms (`Shipped`) and the first point of the run (`Point`). `Shipped.steps` goes from a point to the first one that is not before a horizon. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Start hiding State
open DispatchProof.Assembly
open Model (family)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {arms : model.TransitionHandler → Body Rows} {choice : Choice Rows}

/-- **A host is the first LP of the packets that it sends.** `HostArm.Relayed.first` gives it for a run without spraying. -/
def First (r : Setting HeapT M A Y) : Prop :=
  ∀ {p t : Nat} {m : NodeDescriptor}, m ∈ r.image.nodes → m.kind = .host → Next r.course p m.id t → (r.course p).head? = some m.id

/-- In a run with Swift the packets go over switches, also if they choose their paths (PLB). -/
theorem first_of {t : Tables r.d r.image} {m : Machine r} (o : SwiftOpen m t) : First r := fun declared host next => by
  rw [o.mapped.course] at next ⊢; exact o.relayed.first o.steers declared host next

/-- The return path of a selective reply begins at a host with a selective
    table. For a saved ACK the validator checks the peer when reading the packet.
    For a new one it checks the location of the receiver row. -/
def AckEnds (im : image.SimulationImage) : Prop :=
  ∀ flow, (Edges.SelectiveReply im flow ∨
    ∃ q ∈ im.initial_packets.val, q.flow = flow ∧ HostArm.nsccAck true q.kind = true) →
    ∃ f ∈ im.flows.val, f.id = flow ∧ ∃ n ∈ im.nodes.val, n.id = f.target ∧ selects im n = true

/-- **The shipped serial engine on an accepted image**: its nine arms, and what they take from the validator. -/
structure Shipped (r : Setting HeapT M A Y) (t : Tables r.d r.image) (SWIFT : Bool) : Prop where
  machine : Machine r
  shared : Shared machine t
  proves : ∀ h, Guarded machine (HostArm.wakeChoice r.port) (ranBodies SWIFT r) h
  nodes : r.d.nodes = r.net.nodes.deref
  ports : workerPorts r.net = ok r.TRIM
  ops : r.d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch r.HPCC r.SPRAY SWIFT r.TRIM
  /-- The packet of a timer that carries no packet for later is there from the start, and it goes nowhere. -/
  tokens : ∀ p, (r.image.packetIdentity p).kind = .rocePacingTimer → Spare r.image r.facts r.x₀ p ∧ r.course p = [] ∧
    ∃ u, SwitchArm.content r.x₀ p = some u ∧ if SWIFT then HostArm.SwiftToken u.2.kind else HostArm.Token r.HPCC u.2.kind ∨ u.2.kind = .TcpPacingTimer
  /-- In a run with Swift a host is the first LP of the packets that it sends. -/
  ends : SWIFT = true → First r
  acknowledgments : AckEnds r.net
  woven : ∀ plan, r.net.spray = some plan → Completion.Woven r.net plan
  /-- The number of a flow is its place. -/
  dense : ∀ (i : Nat) w, r.net.flows.val[i]? = some w → w.id.val = i
  /-- A run with HPCC has no Swift, no spraying and no selective repeat. The validator refuses the others. -/
  single : r.HPCC = true → SWIFT = false ∧ r.SPRAY = false ∧ r.net.host_states.val.any (·.roce_selective.isSome) = false
  /-- In a run with HPCC no route comes back to an LP. -/
  straight : r.HPCC = true → Straight r.net
  limit : r.image.stopTimeNs = r.net.stop_time_ns.val

/-- **A point of the run** between two calls, with the state `x`, the state `s` of the model, and the calls that are left. -/
structure Point (r : Setting HeapT M A Y) (last : Queue HeapT M) (final x : State) (s : MachineState Rows) (rest : List (Visit HeapT M State)) : Prop where
  calls : ∃ q y old ts, DispatchProof.Calls r.c r.d q x y old ts rest last final ∧ Represents r.c r.image q s
  memory : ∀ visit ∈ rest, StorageOK r.c visit
  sync : Synced r.image r.shape x s
  routed : CoversPairs r x

/-- At startup the history needed by the guarded handlers is the empty prefix.
    The round induction carries it between horizons. -/
theorem Shipped.initial_prior {t : Tables r.d r.image} {SWIFT : Bool} (E : Shipped r t SWIFT)
    {last : Queue HeapT M} {final : State} {s : MachineState Rows} {log : List (Visit HeapT M State)}
    (P : Point r last final r.x₀ s log) (init : InitialMachine r.image s) : Prior r (ranBodies SWIFT r) s :=
  ⟨(Guarded.binding E.proves).protocol, s, [], init, P.sync, .done _⟩

/-- A step of the shipped engine, and the step of the model. -/
abbrev Taken (r : Setting HeapT M A Y) (SWIFT : Bool) (s : Step) (before : MachineState Rows) (b : Reply) (f : Frame Rows) : Prop :=
  Backed r.c r.d r.image (pinned (Dispatched (ranBodies SWIFT r)) Model.origin) r.shape (CoversPairs r) s before b f

/-- What no call changes. -/
theorem still_of {x : State} {s : MachineState Rows} (sync : Synced r.image r.shape x s) : HostArm.Still r.net x :=
  sync.valid.2.2.2.2.2.2.2.2.2.still

/-- **Each call keeps the choices to the flows with more than one path.** -/
theorem Shipped.keeps_routed {t : Tables r.d r.image} {SWIFT : Bool} (E : Shipped r t SWIFT) {x y : State} {s after : MachineState Rows} {a : Raw} {b : Reply} {f : Frame Rows}
    (sync : Synced r.image r.shape x s) (call : Called r.image (pinned (Dispatched (ranBodies SWIFT r)) Model.origin) r.c.marks s a b f) (sync' : Synced r.image r.shape y after)
    (told : SwitchArm.Drew x y f.parent f.result.observedPackets) (routed : CoversPairs r x) : CoversPairs r y := by
  have still := still_of sync
  cases on : r.SPRAY with
  | false =>
    left
    intro p now
    have off := (still_of sync').sprays
    cases has : y.spray with
    | none => exact absurd (by unfold Completion.drawnFor; rw [has]; rfl) now
    | some _ =>
      rw [has] at off
      have := E.machine.mode off.symm
      rw [on] at this; cases this
  | true =>
    exact routed_kept E.shared.listed still (still_of sync') (fun _ _ => sync.valid.2.2.2.2.2.2.2.2.2.identified) E.woven
      ((Guarded.binding E.proves).protocol.laws.descriptors _ _ _ _ call.transition).2.2 told routed

/-- **The steps before a horizon**, for the shipped engine: from a point of the run to another. The horizon is not behind the end of the run. -/
theorem Shipped.steps {t : Tables r.d r.image} {SWIFT : Bool} (E : Shipped r t SWIFT) {horizon : Nat}
    (within : ∀ t ∈ r.d.cut, horizon ≤ t) (stops : horizon ≤ r.image.stopTimeNs + 1) {last : Queue HeapT M} {final x : State}
    {before : MachineState Rows} {log : List (Visit HeapT M State)} (P : Point r last final x before log)
    (prior : Prior r (ranBodies SWIFT r) before) :
    ∃ done rest steps x' after, log = done ++ rest ∧ Serial r.c.marks r.HPCC r.SPRAY SWIFT r.TRIM horizon x before.pending steps x' after.pending ∧
      (∀ s ∈ steps, ∃ before b f, Taken r SWIFT s before b f) ∧
      Point r last final x' after rest ∧ Prior r (ranBodies SWIFT r) after := by
  obtain ⟨⟨q, y, old, ts, calls, start⟩, memory, sync, routed⟩ := P
  obtain ⟨done, rest, steps, q', x', y', old', ts', after, split, run, backed, calls', start', sync', routed'⟩ :=
    steps_before (fun sync _ call sync' told => E.keeps_routed (Guarded.plain sync) call (Guarded.plain sync') told) (Guarded.binding E.proves) (.of E.ops) E.machine.takes (fun sync => by rw [(still_of (Guarded.plain sync)).image, E.nodes]) within stops
      calls memory start ⟨sync.arena, sync.cursor, sync.valid, prior⟩ routed
  refine ⟨done, rest, steps, x', after, split, run, ?_, ⟨⟨_, _, _, _, calls', start'⟩, fun visit mem => memory visit (split ▸ List.mem_append_right _ mem), Guarded.plain sync', routed'⟩, sync'.valid.2⟩
  intro s mem
  obtain ⟨z, b, f, h⟩ := backed s mem
  exact ⟨z, b, f, h.queue, Guarded.plain h.sync, h.kept, h.pending, h.least, h.called, h.output, h.timers, h.effects, Guarded.plain h.after, h.next⟩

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
  | .host => ⟨⟨0#u64, ⟨[], 0⟩, none, false, alloc.vec.Vec.new _, alloc.vec.Vec.new _, .Plain (Slice.new _), none, none, none, none, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩, none, [], im, fun _ => none, fun _ => none, fun _ => none⟩
  | .switch => ⟨0#u64, [], 0#u64, 0#u64, none, none, im, fun _ => none, fun _ => none, []⟩, none⟩, [], [], []⟩

variable [Ord M] {HPCC SPRAY SWIFT TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

/-- **A packet with a choice belongs to a flow with more than one path at the start.** The image lists a choice only for a packet of a sprayed flow. -/
theorem routed_start (passed : Passed im (HostArm.pathsOf (first HPCC SPRAY TRIM c d sides im x log).setting.values.chosen)) (start : Starts im mode x) (choices : Decodes SPRAY im x) :
    Routed (first HPCC SPRAY TRIM c d sides im x log).setting x := by
  intro p drawn flow named un
  obtain ⟨q, own, same', place, _, sprayed⟩ := start.listed_choice passed.few choices ⟨p, rfl, drawn⟩
  have inside : q ∈ imported im := by
    rcases place with ⟨_, _, _, held⟩ | ⟨_, mem, is, eq⟩
    · exact held_import passed.stands.raised own held
    · exact placed_import own (eq ▸ brought_placed mem (.inl is))
  have known := Passed.identity (l := first HPCC SPRAY TRIM c d sides im x log) passed start inside
  rw [← same', Launch.listed.packet known, SwitchArm.Facts.original_flow] at named
  obtain rfl : q.flow = flow := UScalar.eq_of_val_eq named
  exact absurd (un.plain.symm.trans sprayed) nofun

/-- **The parts of the run of the shipped driver**, for an accepted image: its arms, and its calls from the first state. The receiver check `acks`
    complements the premises of `whole_run`. -/
theorem shipped_run (p : Admissible HPCC SPRAY SWIFT im)
    (start : Starts im mode x) {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM)
    (ports : workerPorts im = ok TRIM)
    {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Optioned TRIM im) (short : 0 < headerSize im → Wiring.Shortened n notes im (headerSize im))
    (watching : Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) (acks : AckEnds im)
    {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : DispatchProof.Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first HPCC SPRAY TRIM c d sides im x log).setting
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
    have machine := Passed.machine (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole
    obtain ⟨init, whole⟩ := Passed.whole (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole
      (options.cutting.along (l := first HPCC SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start
        first_whole (Wiring.wired o.tabled inner.decoded).distinct) p.once p.toScreened.steers options.choosing.mix p.paced p.flowing
      (Passed.ported (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole options.choosing linking channels) (unused im) startup calls memory
    have arms := p.arms start o ops ledger walks options short linking channels staging machine
    have handlers : ∀ h, Guarded machine (HostArm.wakeChoice r.port) (ranBodies false r) h :=
      fun h => .of_proves (arms.proves (prepared r.image (unused im)) h)
    exact ⟨_, init, ⟨⟨_, _, _, _, whole.calls, whole.start⟩, whole.memory, whole.sync, .inl (routed_start passed start inner.choices)⟩, machine, arms.toShared, handlers, o.nodes, ports, ops,
      fun p kind => by
        obtain ⟨u, is, token⟩ := arms.tokens.all p kind
        have away := arms.mapped.away p kind
        exact ⟨token_spare init whole.sync kind (fun no => nomatch is.symm.trans no) away, away, u, is, token⟩, nofun, acks, p.spraying.woven, dense, fun on => ⟨rfl, p.alone on, p.apart on⟩, fun _ => .of o.tabled, rfl⟩
  | true =>
    obtain ⟨rfl, p⟩ := p
    have linking := p.toScreened.linking watching
    have passed := p.passed start o
    have inner := p.decoding start o
    have dense : ∀ (i : Nat) w, im.flows.val[i]? = some w → w.id.val = i := fun i w at' => by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
      simpa [slice_val, eq] using flow_ids_dense passed.flowIds i (by simpa [slice_val] using inside)
    have machine := Passed.machine (l := first false SPRAY TRIM c d sides im x log) passed start inner first_whole
    obtain ⟨init, whole⟩ := Passed.whole (l := first false SPRAY TRIM c d sides im x log) passed start inner first_whole
      (options.cutting.along (l := first false SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start
        first_whole (Wiring.wired o.tabled inner.decoded).distinct) p.once p.toScreened.steers options.choosing.mix p.paced p.flowing
      (Passed.ported (l := first false SPRAY TRIM c d sides im x log) passed start inner first_whole options.choosing linking channels) (unused im) startup calls memory
    have arms := p.arms start o ops ledger walks options short linking channels staging machine
    have handlers := arms.proves (prepared r.image (unused im))
    exact ⟨_, init, ⟨⟨_, _, _, _, whole.calls, whole.start⟩, whole.memory, whole.sync, .inl (routed_start passed start inner.choices)⟩, machine, arms.toShared, handlers, o.nodes, ports, ops,
      fun p kind => by
        obtain ⟨u, is, token⟩ := arms.tokens p kind
        have away := arms.mapped.away p kind
        exact ⟨token_spare init whole.sync kind (fun no => nomatch is.symm.trans no) away, away, u, is, token⟩, fun _ => first_of arms, acks, p.spraying.woven, dense, nofun, fun _ => .of o.tabled, rfl⟩

end RoundProof
