import Proof.Dispatch.Initial
import Proof.Dispatch.Egress

/-! # D1h draft: the production state family, view and completion body

Rust keeps the Scalar run in one `TransitionState` (`executor/src/scalar.rs`).
This file states how that storage decodes to the scheduling model, and what
a handler arm owes once its Rust writes are known. It is stated over a
`Storage` record because the extracted `HostState` and `SwitchState` name
library containers (`VecDeque`, `BTreeMap`, `BTreeSet`, `Ratio`, `BigUint`)
that have no Lean model yet. Stage 2 supplies one `Storage` from the
extracted fields by name.

Field map of `TransitionState`:

* `hosts.states`, `switch_states`, `switch_queue_bytes`,
  `switch_pfc_orders`, `hosts.indices`: `Storage.rows`. The port fields are
  `Row`; everything else of the role is `Row.rest`.
* `tcp_sent_segments`: one table keyed by flow. A flow has one source host,
  whose slice belongs to that host's `Row.rest`.
* `packets`: `Storage.table`. **Scalar shares this table among all LPs**, so
  a write at one LP must be shown not to change what another decodes. That
  is `Wrote.others`, the one obligation with no counterpart in a row proof.
* `superseded_timers`: `Storage.timers`, the `TimerBuffer`.
* `image`, `local_node`, `observation_mode`, `has_selective_roce`: constant.
  With `summary`, `observed_packets` and the record vectors they belong to
  the private invariant `inv`.
* `stage_probe`, `pfc_service_probe`: empty without the test features.

Results: the view is `Decoded` whether or not a timer is held (open since
D1g), one slot write gives `Shown.write` and `Shown.cursor`, and the shared
completion body advances its cursor and has the machine effects. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

/-- What the decoding reads of one `ResidentPacket`: its CE bit and its
    `source_time_ns`, which orders a host's queue. -/
structure Resident where
  marked : Bool
  stamp : Option Nat

/-- One role state of either kind. A switch LP owns exactly one queue. -/
structure Row (T : Type) where
  queue : List Nat
  busy : Option Nat
  wake : Bool
  departed : Nat
  cursor : Nat
  rest : T

/-- The private part. `stamps` lists the source times along the queue. -/
structure Private (T : Type) where
  wake : Bool
  departed : Nat
  cursor : Nat
  stamps : List (Option Nat)
  rest : T

variable {X : Type} {R : NodeKind → Type}

/-- The production state family. -/
abbrev family (R : NodeKind → Type) : StateFamily := fun k => Private (R k)

/-- Named projections of the Rust transition state. -/
structure Storage (X : Type) (R : NodeKind → Type) where
  rows : X → (k : NodeKind) → List (Row (R k))
  table : X → Nat → Option Resident
  timers : X → List scalar.SupersededTimer

def Row.wire {T : Type} (r : Row T) : List Nat := r.queue ++ r.busy.toList

def decode {k : NodeKind} (t : Nat → Option Resident) (r : Row (R k)) :
    RoleState (family R) k where
  privateState :=
    { wake := r.wake, departed := r.departed, cursor := r.cursor
      stamps := r.queue.map fun p => (t p).bind Resident.stamp, rest := r.rest }
  serviceQueue := r.queue
  committedService := r.busy.toList
  marked := r.wire.filter fun p => (t p).any Resident.marked

/-- The decoding reads the table only at the row's own wire copies. -/
theorem decode_congr {k : NodeKind} {t u : Nat → Option Resident} (r : Row (R k))
    (same : ∀ p ∈ r.wire, t p = u p) : decode t r = decode u r := by
  have stamps : (r.queue.map fun p => (t p).bind Resident.stamp) =
      r.queue.map fun p => (u p).bind Resident.stamp :=
    List.map_congr_left fun p mem => by rw [same p (List.mem_append_left _ mem)]
  have marks : (r.wire.filter fun p => (t p).any Resident.marked) =
      r.wire.filter fun p => (u p).any Resident.marked :=
    List.filter_congr fun p mem => by rw [same p mem]
  simp only [decode, stamps, marks]

/-- `next_origin_seq`, read from the role state. -/
def origin {k : NodeKind} (st : RoleState (family R) k) : Nat := st.privateState.cursor

variable (S : Storage X R) (image : SimulationImage (family R))

def arena (x : X) : StateArena (family R) := fun k => (S.rows x k).map (decode (S.table x))

def cursorAt (x : X) (id : Nat) : Nat :=
  match image.nodes.find? fun n => n.id = id with
  | some n => ((S.rows x n.kind)[n.stateSlot]?.map Row.cursor).getD (image.initialNextOriginSeq id)
  | none => image.initialNextOriginSeq id

/-- Every declared LP has its slot. `TransitionState` never resizes the tables. -/
def InRange (x : X) : Prop := ∀ n ∈ image.nodes, n.stateSlot < (S.rows x n.kind).length

/-- The invariant that survives while a timer request is held. -/
def Rest (inv : X → MachineState (family R) → Prop) (x : X) (s : MachineState (family R)) : Prop :=
  InRange S image x ∧ inv x s

/-- The production view of Rust storage. -/
def view (inv : X → MachineState (family R) → Prop) : View (family R) X where
  arena := arena S
  cursor := cursorAt S image
  valid x s := S.timers x = [] ∧ Rest S image inv x s

variable {S} {image} {inv : X → MachineState (family R) → Prop} {x next : X}

theorem cursorAt_declared (ids : UniqueNodeIds image) (range : InRange S image x)
    {n : NodeDescriptor} (mem : n ∈ image.nodes) :
    cursorAt S image x n.id = ((S.rows x n.kind)[n.stateSlot]'(range n mem)).cursor := by
  have found : ∃ m, image.nodes.find? (fun m => m.id = n.id) = some m :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨n, mem, by simp⟩)
  obtain ⟨m, hit⟩ := found
  have same : m.id = n.id := by simpa using List.find?_some hit
  obtain rfl : m = n := List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) mem same
  simp [cursorAt, hit, List.getElem?_eq_getElem (range m mem)]

/-- **`Decoded` needs no empty timer buffer**, so it also holds between a
    handler's return and `take_timers_into`. -/
theorem InRange.decoded (ids : UniqueNodeIds image) (range : InRange S image x) :
    Decoded image (view S image inv) origin x where
  stored n mem := by
    refine ⟨decode (S.table x) ((S.rows x n.kind)[n.stateSlot]'(range n mem)), ?_,
      cursorAt_declared ids range mem⟩
    simp [view, arena, List.getElem?_eq_getElem (range n mem)]
  ghost id absent := by
    have none : image.nodes.find? (fun n => n.id = id) = Option.none :=
      List.find?_eq_none.mpr fun n mem => by simpa using absent n mem
    simp [view, cursorAt, none]

theorem valid_decoded (ids : UniqueNodeIds image) (x : X) (s : MachineState (family R))
    (ok : (view S image inv).valid x s) : Decoded image (view S image inv) origin x :=
  InRange.decoded ids ok.2.1

/-- The timer adapter: only the library contract of `clear` then `append`
    and an invariant that ignores the buffer remain. -/
def buffer {A Y : Type} (d : Driver A X Y)
    (take : ∀ {y : X} {prev out : Timers} {z : X},
      d.ops.take_timers_into y prev = Result.ok (z, out) →
      out.val = S.timers y ∧ S.timers z = [] ∧ S.rows z = S.rows y ∧ S.table z = S.table y ∧
        ∀ s, inv z s ↔ inv y s) : TimerBuffer d (view S image inv) where
  held := S.timers
  rest := Rest S image inv
  valid _ _ := Iff.rfl
  take call := by
    obtain ⟨handed, cleared, rows, table, kept⟩ := take call
    refine ⟨handed, cleared, ?_, ?_, fun s => ?_⟩
    · change Model.arena S _ = Model.arena S _
      unfold Model.arena; rw [rows, table]
    · funext id; simp only [view, cursorAt, rows]
    · simp only [Rest, InRange, rows, kept]

/-- One arm's Rust writes: its own slot, and packet-table changes that no
    other LP decodes. -/
structure Wrote (S : Storage X R) (x next : X) (n : NodeDescriptor) (new : Row (R n.kind)) :
    Prop where
  own : S.rows next n.kind = (S.rows x n.kind).set n.stateSlot new
  kinds : ∀ k, k ≠ n.kind → S.rows next k = S.rows x k
  others : ∀ (k : NodeKind) (i : Nat) (r : Row (R k)), (S.rows x k)[i]? = some r →
    ¬(k = n.kind ∧ i = n.stateSlot) → ∀ p ∈ r.wire, S.table next p = S.table x p

variable {n : NodeDescriptor} {new : Row (R n.kind)}

/-- `Shown.write` for the production view. -/
theorem Wrote.arena (wrote : Wrote S x next n new) :
    arena S next = write (arena S x) n (decode (S.table next) new) := by
  funext k
  by_cases kind : n.kind = k
  · subst k
    have here : write (Model.arena S x) n (decode (S.table next) new) n.kind =
        ((S.rows x n.kind).map (decode (S.table x))).set n.stateSlot (decode (S.table next) new) := by
      unfold write; exact dite_eq_left rfl
    rw [here]
    apply List.ext_getElem?
    intro i
    simp only [Model.arena, wrote.own, List.getElem?_map, List.getElem?_set, List.length_map]
    by_cases slot : n.stateSlot = i
    · subst i
      by_cases bound : n.stateSlot < (S.rows x n.kind).length <;> simp [bound]
    · simp only [slot, ite_false]
      cases row : (S.rows x n.kind)[i]? with
      | none => rfl
      | some r => exact congrArg some (decode_congr r (wrote.others _ i r row fun h => slot h.2.symm))
  · have away : write (Model.arena S x) n (decode (S.table next) new) k = Model.arena S x k := by
      unfold write; exact dite_eq_right kind
    rw [away]
    simp only [Model.arena, wrote.kinds k (Ne.symm kind)]
    refine List.map_congr_left fun r mem => decode_congr r ?_
    obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp mem
    exact wrote.others k i _ (List.getElem?_eq_getElem bound) fun h => kind h.1.symm

theorem Wrote.range (wrote : Wrote S x next n new) (range : InRange S image x) :
    InRange S image next := by
  intro m mem
  by_cases kind : m.kind = n.kind
  · rw [kind, wrote.own, List.length_set, ← kind]; exact range m mem
  · rw [wrote.kinds _ kind]; exact range m mem

/-- `Shown.cursor` for the production view, from the written cursor alone. -/
theorem Wrote.cursor (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (range : InRange S image x) (mem : n ∈ image.nodes) (wrote : Wrote S x next n new)
    {seq rows : Nat} (advanced : new.cursor = seq + rows) :
    cursorAt S image next = fun id => if id = n.id then seq + rows else cursorAt S image x id :=
  Decoded.step (v := view S image fun _ _ => True) (cursor := origin)
    (r := { nextState := decode (S.table next) new, children := [], packetReferenceIncrements := []
            packetReferenceConsumptions := [], summaryDelta := RunSummary.zero
            observedPackets := [], departures := [], arrivals := [], decisions := [] })
    owned (range.decoded ids) ((wrote.range range).decoded ids) mem advanced wrote.arena

/-- What a protocol row supplies to the shared completion body. `eligible`
    says whether the port has a packet it may serve next (the PFC, credit and
    discipline rows). `finish` is the discipline's own completion step: the
    WFQ clock, and the identity elsewhere. -/
structure Discipline (R : NodeKind → Type) where
  eligible : (k : NodeKind) → R k → List Nat → Bool
  finish : (k : NodeKind) → R k → Raw → R k

/-- The private state after a completion that reserves a wake or not. -/
def completed {T : Type} (p : Private T) (rest : T) (reserve : Bool) : Private T :=
  { p with wake := p.wake || reserve, departed := p.departed + 1
           cursor := p.cursor + (if reserve then 1 else 0), rest := rest }

/-- **The body of `host_tx_complete` and `switch_tx_complete`.** Both arms
    release the committed packet, count it, and reserve one `TxReady` when
    none is pending and the port has an eligible packet. -/
def Completes (image : SimulationImage (family R)) (disc : Discipline R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ (p : Private (R n.kind)) (q marks : List Nat) (reserve : Bool),
      n ∈ image.nodes ∧ n.id = a.target.val ∧ a.kind = .TxComplete ∧
      handler h = (n.kind, .txComplete) ∧
      input = ⟨p, q, [a.payload.val], marks⟩ ∧ marks.contains a.payload.val = mark ∧
      reserve = (!p.wake && disc.eligible n.kind p.rest q) ∧
      seq.val = p.cursor ∧ rows = (if reserve then [Host.wake a seq] else []) ∧ req = none ∧
      r = (Egress.finishFrame image n p
        (completed p (disc.finish n.kind p.rest a) reserve) q marks a seq reserve mark).result

variable {disc : Discipline R}

/-- The body stores the advanced cursor. -/
theorem Completes.advances : Advances (Completes image disc) origin := by
  rintro h n a mark input seq rows req r
    ⟨p, q, marks, reserve, _, _, _, _, _, _, _, start, rfl, _, rfl⟩
  change p.cursor + _ = _
  cases reserve <;> simp [start]

/-- The cursor and the result are functions of the arm's inputs. -/
theorem Completes.functional : Functional (Completes image disc) origin where
  start := by
    rintro h n a mark input seq rows req r
      ⟨p, q, marks, reserve, _, _, _, _, rfl, _, _, start, _, _, _⟩
    exact start
  unique := by
    rintro h n a mark input seq rows rows' req req' r r'
      ⟨p, q, marks, reserve, _, _, _, _, same, _, rfl, _, _, _, rfl⟩
      ⟨p', q', marks', reserve', _, _, _, _, same', _, rfl, _, _, _, rfl⟩
    obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj (same.symm.trans same')
    rfl

/-- The machine effects of a completion, from the port facts that
    `MachineWellFormed` and the packet oracle supply. -/
theorem Completes.effects {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool}
    {input : RoleState (family R) n.kind} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
    (call : Completes image disc h n a mark input seq rows req r)
    (unique : input.serviceQueue.Nodup) (absent : a.payload.val ∉ input.serviceQueue)
    (valid : LocalMarksValid image input)
    (oracle : (image.packetIdentity a.payload.val).id = a.payload.val)
    (machine : MachineState (family R)) :
    Effects image machine ⟨n, wire a mark, input, r⟩ := by
  obtain ⟨p, q, marks, reserve, _, owner, done, _, rfl, snapshot, _, _, _, _, rfl⟩ := call
  exact Egress.finished image n p _ q marks a seq reserve mark done owner unique absent valid
    snapshot oracle machine

end DispatchProof.Model
