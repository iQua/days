import Proof.Dispatch.Pin

/-! # Determinism of the dispatch graph and the cursor pin (F2, F3, F4)

`graph_deterministic` reduces the determinism premise of F2 and F3 to
`Functional`. `pins_cursor` proves the cursor pin necessary and
`Loose.nondeterministic` gives an emitting body without it whose graph
is not deterministic. `public_cursor` proves that determinism and F4's
private irrelevance force the cursor of an emitting `TxReady` call to
depend only on public role fields. The pinned body therefore carries
F2 and F3 and the cursor-free body F4, as specified in `Pin.lean`. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {S : StateFamily}

theorem kind_injective {x y : event.EventKind} (same : EventProof.kind x = EventProof.kind y) :
    x = y := by
  cases x <;> cases y <;> first | rfl | (simp [EventProof.kind] at same)

/-- The wire projection loses nothing of the raw event and keeps the mark. -/
theorem wire_injective {a b : Raw} {m n : Bool} (same : wire a m = wire b n) :
    a = b ∧ m = n := by
  obtain ⟨⟨t, p, o, s⟩, target, k, payload⟩ := a
  obtain ⟨⟨t', p', o', s'⟩, target', k', payload'⟩ := b
  simp only [wire, key, DaysExecutor.Event.mk.injEq, DaysExecutor.EventKey.mk.injEq] at same
  obtain ⟨⟨time, phase, origin, seq⟩, dest, kinds, data, mark⟩ := same
  refine ⟨?_, mark⟩
  rw [UScalar.eq_of_val_eq time, UScalar.eq_of_val_eq phase, UScalar.eq_of_val_eq origin,
    UScalar.eq_of_val_eq seq, UScalar.eq_of_val_eq dest, kind_injective kinds,
    UScalar.eq_of_val_eq data]

/-- Sufficiency. The handler is fixed by `resolve_transition` and the
    raw event and mark by the wire event. -/
theorem graph_deterministic {body : Body S} {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}
    (fn : Functional body cursor) : TransitionDeterministic (graph body) := by
  rintro n e input left right ⟨a, m, b, rfl, l⟩ ⟨a', m', b', same, r⟩
  obtain ⟨rfl, rfl⟩ := wire_injective same
  have handler : b'.handler = b.handler := by
    have selected := r.selected.symm.trans l.selected
    simpa using selected
  have start : b'.start = b.start :=
    UScalar.eq_of_val_eq ((fn.start r.called).trans (fn.start l.called).symm)
  have call := r.called
  rw [handler, start] at call
  exact fn.unique l.called call

/-- Equal children of two emitting returns for the same raw event
    start at the same cursor. The first child's key records it. -/
theorem same_start {body : Body S} {n : NodeDescriptor} {a : Raw} {mark mark' : Bool}
    {input input' : RoleState S n.kind} {r r' : TransitionResult S n.kind} {b b' : Reply}
    (left : Returned body n a mark input r b) (right : Returned body n a mark' input' r' b')
    (children : r.children = r'.children) (emits : b.records ≠ []) : b.start = b'.start := by
  have rows := left.children.symm.trans (children.trans right.children)
  have keys := (batch_result left.batch).1
  have keys' := (batch_result right.batch).1
  cases hb : b.records with
  | nil => exact absurd hb emits
  | cons x xs =>
    cases hb' : b'.records with
    | nil =>
      rw [hb, hb'] at rows
      simp at rows
    | cons y ys =>
      rw [hb, hb'] at rows
      rw [hb] at keys
      rw [hb'] at keys'
      have event := (wire_injective (List.cons.inj rows).1).1
      have here := keys.1.2.1
      have there := keys'.1.2.1
      rw [event] at here
      exact UScalar.eq_of_val_eq (here.symm.trans there)

/-- Necessity. Two emitting returns for the same descriptor, event and
    input use the same cursor whenever the graph is deterministic. -/
theorem pins_cursor {body : Body S} (det : TransitionDeterministic (graph body))
    {n : NodeDescriptor} {a : Raw} {mark : Bool} {input : RoleState S n.kind}
    {r r' : TransitionResult S n.kind} {b b' : Reply}
    (left : Returned body n a mark input r b) (right : Returned body n a mark input r' b')
    (emits : b.records ≠ []) : b.start = b'.start :=
  same_start left right
    (congrArg TransitionResult.children
      (det n _ input r r' ⟨a, mark, b, rfl, left⟩ ⟨a, mark, b', rfl, right⟩)) emits

/-- F4 against F2 and F3. With determinism and F4's private irrelevance,
    the cursor of an emitting `TxReady` call is a function of the public
    fields of the role input. Both premises quantify over all role
    states, so a body that reads its cursor from `privateState` and
    emits on `TxReady` cannot meet them on a single relation. -/
theorem public_cursor {body : Body S} (det : TransitionDeterministic (graph body))
    (irrelevant : TxReadySelectionPrivateIrrelevant (graph body))
    {n : NodeDescriptor} {a : Raw} {mark : Bool} {input other : RoleState S n.kind}
    {r r' : TransitionResult S n.kind} {b b' : Reply} (ready : a.kind = .TxReady)
    (queue : other.serviceQueue = input.serviceQueue)
    (committed : other.committedService = input.committedService)
    (marked : other.marked = input.marked)
    (left : Returned body n a mark input r b) (right : Returned body n a mark other r' b')
    (emits : b.records ≠ []) : b.start = b'.start := by
  obtain ⟨alternate, moved, same⟩ := irrelevant n (wire a mark) input r ⟨a, mark, b, rfl, left⟩
    (by simp [wire, ready, EventProof.kind]) other.privateState
  have state : (⟨other.privateState, input.serviceQueue, input.committedService, input.marked⟩ :
      RoleState S n.kind) = other := by
    rw [← queue, ← committed, ← marked]
  rw [state] at moved
  have result := det n _ other alternate r' moved ⟨a, mark, b', rfl, right⟩
  exact same_start left right (same.2.2.1.trans (congrArg TransitionResult.children result)) emits

/-- F2 and F3 consume observation keys per call. -/
theorem graph_observations {body : Body S}
    (keys : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
      ObservationRecordsUseEventKey (wire a mark) r) :
    TransitionObservationsUseEventKey (graph body) := by
  rintro n e input r ⟨a, m, b, rfl, ret⟩
  exact keys ret.called

/-- F4's three premises, per call. -/
theorem graph_decided {image : SimulationImage S} {body : Body S}
    (decided : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
      Decided image n (wire a mark) input r) :
    ActualServiceStartDiscipline (graph body) ∧ ServiceDecisionTraceComplete (graph body) ∧
      ServiceDecisionEmissionsMatch image (graph body) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro n e input r ⟨a, m, b, rfl, ret⟩
  · exact (decided ret.called).once
  · exact (decided ret.called).complete
  · exact (decided ret.called).carried

/-- F1's premise on channels, per call. The channels of a call do not
    depend on the machine, so its effects in any one machine suffice. -/
theorem graph_certified {image : SimulationImage S} {body : Body S} (machine : MachineState S)
    (effects : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
      Effects image machine ⟨n, wire a mark, input, r⟩) :
    CertifiedBoundSoundness image (graph body) := by
  rintro n e input r ⟨a, m, b, rfl, ret⟩
  exact (effects ret.called).channels

variable {H M A X Y : Type} {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)}
    {finish : RoundState S} {drained : List Event} {bounds : BoundFamily}
    {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}

/-- F2 on the returned driver with the determinism premise replaced by
    the local contract. -/
theorem Execution.round_functional
    (ex : Execution c d image body v q before x y last final log frames after)
    (fn : Functional body cursor)
    (obs : TransitionObservationsUseEventKey (graph body))
    (steps : SafeHorizonRound image (graph body) bounds (FelSpec.Eligible image.stopTimeNs d.cut)
      (barrier before) drained finish) :
    (∀ e, e ∈ (log.map (Visit.view c)).map Prod.fst ↔ e ∈ drained) ∧
      SameMachineResult image after finish.machine :=
  ex.round (graph_deterministic fn) obs steps

/-- F3 on the returned driver with the same replacement. -/
theorem Execution.rounds_functional
    (ex : Execution c d image body v q before x y last final log frames after)
    (fn : Functional body cursor)
    (obs : TransitionObservationsUseEventKey (graph body))
    (init : InitialMachine image before) (full : d.cut = none) {schedule : List BoundFamily}
    (steps : SafeHorizonRounds image (graph body) (barrier before) schedule finish)
    (stop : StoppedThroughInclusiveStop image finish) :
    CanonicalSerialThroughStop image (graph body) before
      ((log.map (Visit.view c)).map Prod.fst) after ∧ SameMachineResult image after finish.machine :=
  ex.rounds (graph_deterministic fn) obs init full steps stop

/-! ## The cursor pin is necessary: a concrete emitting body without it -/

namespace Loose

abbrev Blank : StateFamily := fun _ => Nat

def node : NodeDescriptor := { id := 0, kind := .host, stateSlot := 0 }

def parent : Raw :=
  { key := { time_ns := 10#u64, phase := 0#u16, origin_node := 0#u64, origin_seq := 0#u64 },
    target := 0#u64, kind := .RemoteArrival, payload := 0#u64 }

def child (at_ : U64) : Recorded :=
  { event := ⟨⟨20#u64, 1#u16, 0#u64, at_⟩, 0#u64, .RetransmissionTimeout, 0#u64⟩,
    hop := none, marked := false }

def input (cursor : Nat) : RoleState Blank node.kind := ⟨cursor, [], [], []⟩

def result (at_ : U64) : TransitionResult Blank node.kind :=
  { nextState := input (at_.val + 1), children := [(child at_).wire], packetReferenceIncrements := [],
    packetReferenceConsumptions := [], summaryDelta := RunSummary.zero, observedPackets := [],
    departures := [], arrivals := [], decisions := [] }

/-- A timeout re-arm that accepts whatever cursor it is called with and
    stores the advanced cursor in its private state. -/
def arm : Body Blank := fun h n a _ _ at_ rows req r =>
  h = .HostRemoteArrival ∧ n = node ∧ a = parent ∧ rows = [child at_] ∧ req = none ∧
    HEq r (result at_)

def blank : Children := alloc.vec.Vec.from [] (by simp)

theorem returns (at_ : U64) (room : at_.val + 1 ≤ U64.max)
    (later : key parent.key < key (child at_).event.key) :
    ∃ b : Reply, b.start = at_ ∧ b.records = [child at_] ∧
      Returned arm node parent false (input 0) (result at_) b := by
  obtain ⟨last, out, batch⟩ := (batch_iff parent at_ blank [child at_]).mpr
    ⟨room, by change 0 + 1 ≤ Usize.max; scalar_tac, ⟨⟨rfl, rfl, rfl, later⟩, trivial⟩⟩
  exact ⟨⟨.HostRemoteArrival, at_, blank, [child at_], last, out, none⟩, rfl, rfl,
    ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩, rfl, batch, rfl, trivial⟩⟩

theorem nondeterministic : ¬ TransitionDeterministic (graph arm) := by
  intro det
  obtain ⟨b, start, rows, left⟩ := returns 2#u64 (by scalar_tac) (by decide)
  obtain ⟨b', start', _, right⟩ := returns 3#u64 (by scalar_tac) (by decide)
  have pinned := pins_cursor det left right (by rw [rows]; simp)
  rw [start, start'] at pinned
  simp at pinned

end Loose

end DispatchProof
