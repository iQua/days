import Proof.Dispatch.PortRows
import Proof.Dispatch.Initial
import Proof.Dispatch.Egress

/-! # D1h draft: the production state family, view and completion body

Rust keeps the Scalar run in one `TransitionState` (`executor/src/scalar.rs`).
This file states how that storage decodes to the scheduling model, and what
a handler arm owes once its Rust writes are known. It is stated over a
`Storage` record of named projections. `SwitchArm.lean` gives the projections
of the extracted `SwitchState`.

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
D1g), one slot write gives `Shown.write` and `Shown.cursor`, and the body
shared by the two completion arms satisfies `Protocol`. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

/-- What the decoding reads of one `ResidentPacket`: its CE bit, its
    `source_time_ns`, which orders a host's queue, and its descriptor, by
    which disciplines and controls choose. -/
structure Resident where
  marked : Bool
  stamp : Option Nat
  packet : image.PacketDescriptor

/-- One packet as a queue's policies see it. -/
abbrev Seen := Option (Option Nat × image.PacketDescriptor)

def Resident.seen (r : Resident) : Option Nat × image.PacketDescriptor := (r.stamp, r.packet)

/-- The CE bit with which a packet in service left the queue: by kind and slot of
    the LP, and packet. A run fixes it (`InRun.lean`). -/
abbrev SentBits := NodeKind → Nat → Nat → Bool

/-- A role owns a port for each of its egress links. A host has one port.
    The departure counter and origin cursor are shared by all the ports of
    this node. -/
structure Row (T : Type) where
  ports : List PortRow
  departed : Nat
  cursor : Nat
  rest : T

namespace Row

variable {T : Type}

def one (q : List Nat) (b : Option Nat) (sent wake : Bool) (departed cursor : Nat) (rest : T) : Row T :=
  ⟨[⟨q, b, sent, wake⟩], departed, cursor, rest⟩

def queue (r : Row T) := PortRow.waiting r.ports

/-- These three projections are used by the single-port bodies. -/
def busy (r : Row T) := r.ports.head?.bind PortRow.busy
def sent (r : Row T) := r.ports.head?.any PortRow.sent
def wake (r : Row T) := r.ports.head?.any PortRow.wake

def committed (r : Row T) : List Nat :=
  match r.ports with
  | [p] => p.busy.toList
  | ps => PortRow.committed ps

theorem committed_eq (r : Row T) : r.committed = PortRow.committed r.ports := by
  unfold committed
  split
  · rename_i eq
    rw [eq, PortRow.committed_one]
  · rfl

/-- Single-port layout is implicit in the ordinary role state. Otherwise
    store the queue boundaries, busy slots and reservation bits. -/
def layout (r : Row T) : Option (List PortRow) :=
  match r.ports with
  | [_] => none
  | ps => some ps

theorem single (r : Row T) {p : PortRow} (h : r.ports = [p]) :
    r.queue = p.queue ∧ r.busy = p.busy ∧ r.sent = p.sent ∧ r.wake = p.wake ∧
      r.committed = p.busy.toList ∧ r.layout = none ∧
      r = one p.queue p.busy p.sent p.wake r.departed r.cursor r.rest := by
  cases r
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem singleton (r : Row T) (one : r.layout = none) : ∃ p, r.ports = [p] := by
  unfold layout at one
  split at one
  · exact ⟨_, by assumption⟩
  · contradiction

theorem committed_one (r : Row T) (one : r.layout = none) : r.committed = r.busy.toList := by
  obtain ⟨p, eq⟩ := r.singleton one
  rw [(r.single eq).2.1]
  exact (r.single eq).2.2.2.2.1

end Row

/-- Waiting and serving views have the order of the corresponding ids
    in the role state. A service copy retains its launched frame. -/
structure Private (T : Type) where
  wake : Bool
  departed : Nat
  cursor : Nat
  waiting : List Seen
  serving : List Seen
  rest : T
  layout : Option (List PortRow) := none

theorem Private.single {T : Type} (p : Private T) (one : p.layout = none) :
    p = { wake := p.wake, departed := p.departed, cursor := p.cursor, waiting := p.waiting, serving := p.serving, rest := p.rest } := by
  cases p; cases one; rfl

variable {X : Type} {R : NodeKind → Type}

/-- The production state family. -/
abbrev family (R : NodeKind → Type) : StateFamily := fun k => Private (R k)

/-- The live queue entry and the frame of an outstanding transmission can
differ at a downstream cut. The packet id is the key for both lookups. -/
structure Table where
  current : Nat → Option Resident
  serving : Nat → Seen

instance : CoeFun Table (fun _ => Nat → Option Resident) := ⟨Table.current⟩

/-- An initial image carries no saved pre-cut length. -/
def Table.initial (t : Nat → Option Resident) : Table :=
  ⟨t, fun p => (t p).map Resident.seen⟩

instance : Coe (Nat → Option Resident) Table := ⟨Table.initial⟩

/-- Named projections of the Rust transition state. -/
structure Storage (X : Type) (R : NodeKind → Type) where
  rows : X → (k : NodeKind) → List (Row (R k))
  table : X → Table
  timers : X → List scalar.SupersededTimer
  /-- The state has recorded what the model has. -/
  sees : X → MachineState (fun k => Private (R k)) → Prop := fun _ _ => True
  /-- What a call did for the packets that the model records for its event. See `View.tells`. -/
  tells : X → X → Event → List PacketDescriptor → Prop := fun _ _ _ _ => True

def Row.wire {T : Type} (r : Row T) : List Nat := r.queue ++ r.committed

def decode {k : NodeKind} (t : Table) (r : Row (R k)) :
    RoleState (family R) k where
  privateState :=
    { wake := r.wake, departed := r.departed, cursor := r.cursor
      waiting := r.queue.map fun p => (t p).map Resident.seen
      serving := r.committed.map t.serving, rest := r.rest, layout := r.layout }
  serviceQueue := r.queue
  committedService := r.committed
  marked := (r.queue.filter fun p => (t p).any Resident.marked) ++ PortRow.marked r.ports

/-- While the current entry matters to a waiting queue, the transmitter
keeps the frame selected at service even if the receiver has cut it. -/
structure Same {T : Type} (t u : Table) (r : Row T) : Prop where
  waits : ∀ p ∈ r.queue, t p = u p
  serves : ∀ p ∈ r.committed, t.serving p = u.serving p

theorem Same.of {T : Type} {t u : Table} {r : Row T} (same : ∀ p ∈ r.wire, t p = u p)
    (served : ∀ p ∈ r.committed, t.serving p = u.serving p) :
    Same t u r :=
  ⟨fun p mem => same p (List.mem_append_left _ mem), served⟩

theorem decode_congr {k : NodeKind} {t u : Table} (r : Row (R k))
    (same : Same t u r) : decode t r = decode u r := by
  have waiting : (r.queue.map fun p => (t p).map Resident.seen) =
      r.queue.map fun p => (u p).map Resident.seen :=
    List.map_congr_left fun p mem => by rw [same.waits p mem]
  have serving : r.committed.map t.serving = r.committed.map u.serving :=
    List.map_congr_left same.serves
  have marks : (r.queue.filter fun p => (t p).any Resident.marked) =
      r.queue.filter fun p => (u p).any Resident.marked :=
    List.filter_congr fun p mem => by rw [same.waits p mem]
  simp only [decode, waiting, serving, marks]

theorem Row.wire_one {T : Type} (r : Row T) {p : PortRow} (one : r.ports = [p]) :
    r.wire = r.queue ++ r.busy.toList := by
  rw [wire, (r.single one).2.2.2.2.1, (r.single one).2.1]

theorem Same.one {T : Type} {t u : Table} {r : Row T} {p : PortRow} (one : r.ports = [p]) :
    Same t u r ↔ (∀ i ∈ r.queue, t i = u i) ∧ (∀ i ∈ r.busy.toList, t.serving i = u.serving i) := by
  rw [(r.single one).2.1, ← (r.single one).2.2.2.2.1]
  exact ⟨fun h => ⟨h.waits, h.serves⟩, fun h => ⟨h.1, h.2⟩⟩

theorem decode_one {k : NodeKind} (t : Table) (r : Row (R k)) {p : PortRow} (one : r.ports = [p]) :
    decode t r =
      { privateState :=
          { wake := r.wake, departed := r.departed, cursor := r.cursor
            waiting := r.queue.map fun i => (t i).map Resident.seen
            serving := r.busy.toList.map t.serving, rest := r.rest }
        serviceQueue := r.queue
        committedService := r.busy.toList
        marked := (r.queue.filter fun i => (t i).any Resident.marked) ++ r.busy.toList.filter fun _ => r.sent } := by
  cases r; cases one; rfl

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
  sees := S.sees
  tells := S.tells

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
        (∀ s, inv z s ↔ inv y s) ∧ (∀ s, S.sees z s ↔ S.sees y s) ∧ ∀ x e ps, S.tells x y e ps → S.tells x z e ps) : TimerBuffer d (view S image inv) where
  held := S.timers
  rest := Rest S image inv
  valid _ _ := Iff.rfl
  take call := by
    obtain ⟨handed, cleared, rows, table, kept, sees, tells⟩ := take call
    refine ⟨handed, cleared, ?_, ?_, fun s => ?_, sees, tells⟩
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
    ¬(k = n.kind ∧ i = n.stateSlot) → Same (S.table next) (S.table x) r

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

/-- What a protocol row supplies to the shared completion body. `token` is
    the payload a wake would name, if the port has a packet it may serve next
    (the PFC, credit and discipline rows): the completed packet at a host,
    the next eligible one at a switch. `finish` is the discipline's own completion step: the
    WFQ clock, and the identity elsewhere. -/
structure Discipline (R : NodeKind → Type) where
  token : (k : NodeKind) → R k → Raw → List Nat → List Seen → Option Nat
  finish : (k : NodeKind) → R k → List Seen → Raw → R k

  /-- On a role with several ports, run the local rules on the chosen
      port and put back just its discipline state. -/
  focus : (k : NodeKind) → R k → Nat → R k := fun _ r _ => r
  install : (k : NodeKind) → R k → Nat → R k → R k := fun _ _ _ r => r

namespace Private

variable {T : Type}

def services (p : Private T) (id : Nat) : List Nat :=
  match p.layout with
  | none => [id]
  | some ps => PortRow.committed ps

def remaining (p : Private T) (id : Nat) : List Nat := (p.services id).erase id

def slot (ps : List PortRow) (id : Nat) : Nat :=
  ps.findIdx fun q => q.busy == some id

def awake (p : Private T) (id : Nat) : Bool :=
  match p.layout with
  | none => p.wake
  | some ps => ps[slot ps id]?.any PortRow.wake

theorem services_one (p : Private T) (id : Nat) (one : p.layout = none) :
    p.services id = [id] ∧ p.remaining id = [] ∧ p.awake id = p.wake := by
  simp [remaining, services, awake, one]

end Private

namespace Discipline

variable (disc : Discipline R) (k : NodeKind) (p : Private (R k)) (a : Raw)

/-- Index both the payload list and its descriptor list by the prefix
    length of the preceding queues. -/
def tokenAt (q : List Nat) : Option Nat :=
  match p.layout with
  | none => disc.token k p.rest a q p.waiting
  | some ps =>
    let i := Private.slot ps a.payload.val
    let skip := (PortRow.waiting (ps.take i)).length
    let ids := (ps[i]?.map PortRow.queue).getD []
    disc.token k (disc.focus k p.rest i) a ids ((p.waiting.drop skip).take ids.length)

def finishAt : R k :=
  match p.layout with
  | none => disc.finish k p.rest p.serving a
  | some ps =>
    let i := Private.slot ps a.payload.val
    let j := (PortRow.committed (ps.take i)).length
    disc.install k p.rest i (disc.finish k (disc.focus k p.rest i) p.serving[j]?.toList a)

theorem at_one (q : List Nat) (one : p.layout = none) :
    disc.tokenAt k p a q = disc.token k p.rest a q p.waiting ∧
    disc.finishAt k p a = disc.finish k p.rest p.serving a := by
  simp [tokenAt, finishAt, one]

end Discipline

/-- A completion edits exactly the slot of the named transmission. The
    cursor and the departure count belong to the whole role. -/
def completed {T : Type} (p : Private T) (rest : T) (reserve : Bool) (id : Nat) : Private T :=
  { p with
    serving := match p.layout with
      | none => []
      | some ps => p.serving.eraseIdx (PortRow.committed (ps.take (Private.slot ps id))).length
    layout := p.layout.map fun ps => ps.modify (Private.slot ps id) (·.finish reserve)
    wake := p.wake || (reserve && p.layout.all fun ps => Private.slot ps id == 0)
    departed := p.departed + 1
    cursor := p.cursor + (if reserve then 1 else 0)
    rest := rest }

theorem completed_one {T : Type} (p : Private T) (rest : T) (reserve : Bool) (id : Nat) (one : p.layout = none) :
    completed p rest reserve id =
      { p with serving := [], wake := p.wake || reserve, departed := p.departed + 1
               cursor := p.cursor + (if reserve then 1 else 0), rest := rest } := by
  simp [completed, one]

/-- The pending completion names one of the distinct local copies. -/
structure Holds {k : NodeKind} (image : SimulationImage (family R)) (st : RoleState (family R) k)
    (payload : Nat) : Prop where
  copies : st.wireCopies.Nodup
  active : payload ∈ st.committedService
  marks : LocalMarksValid image st
  host : k = .host → st.privateState.layout = none

namespace Holds

variable {k : NodeKind} {st : RoleState (family R) k} {payload : Nat}

theorem unique (h : Holds image st payload) : st.serviceQueue.Nodup := (List.nodup_append.mp h.copies).1

theorem absent (h : Holds image st payload) : payload ∉ st.serviceQueue :=
  fun waits => List.disjoint_of_nodup_append h.copies waits h.active

theorem one (single : st.privateState.layout = none) (held : st.committedService = [payload]) :
    Holds image st payload ↔ st.serviceQueue.Nodup ∧ payload ∉ st.serviceQueue ∧ LocalMarksValid image st := by
  refine ⟨fun h => ⟨h.unique, h.absent, h.marks⟩, fun h => ⟨?_, by simp [held], h.2.2, fun _ => single⟩⟩
  simp [RoleState.wireCopies, held, List.nodup_append, h.1]
  rintro a mem rfl
  exact h.2.1 mem

theorem release (h : Holds image st payload) :
    st.committedService.Perm (payload :: st.committedService.erase payload) ∧
    (st.serviceQueue ++ st.committedService.erase payload).Nodup ∧
    payload ∉ st.serviceQueue ++ st.committedService.erase payload := by
  have perm := List.perm_cons_erase h.active
  have all := (perm.append_left st.serviceQueue).nodup_iff.mp h.copies
  have moved := (List.perm_middle (a := payload) (l₁ := st.serviceQueue)
    (l₂ := st.committedService.erase payload)).nodup_iff.mp all
  exact ⟨perm, (List.nodup_cons.mp moved).2, (List.nodup_cons.mp moved).1⟩

end Holds

/-- **The body of `host_tx_complete` and `switch_tx_complete`.** Both arms
    release the committed packet, count it, and reserve one `TxReady` when
    none is pending and the port has an eligible packet. It names no cursor,
    so it is the cursor-free body of `Pin.lean`; `Completes.stored` relates
    the two when the call's cursor is the stored one. -/
def Completes (image : SimulationImage (family R)) (disc : Discipline R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ (p : Private (R n.kind)) (q marks : List Nat) (next : Option U64) (reserve : Bool),
      n ∈ image.nodes ∧ n.id = a.target.val ∧ a.kind = .TxComplete ∧
      handler h = (n.kind, .txComplete) ∧ a.key.phase.val = 1 ∧
      ((reserve = true → seq.val < U64.max) ∧
        Egress.CompletionOrder image n a mark q seq reserve (next.getD a.payload)) ∧
      input = ⟨p, q, p.services a.payload.val, marks⟩ ∧ marks.contains a.payload.val = mark ∧
      Holds image input a.payload.val ∧
      next.map (·.val) = disc.tokenAt n.kind p a q ∧ reserve = (!(p.awake a.payload.val) && next.isSome) ∧
      rows = (if reserve then [Host.wake { a with payload := next.getD a.payload } seq] else []) ∧
      req = none ∧
      r = (Egress.finishFrame image n p
        { completed p (disc.finishAt n.kind p a) reserve a.payload.val with
          cursor := seq.val + (if reserve then 1 else 0) } q marks a seq reserve mark (next.getD a.payload)
          (p.services a.payload.val) (p.remaining a.payload.val)).result

variable {disc : Discipline R}

/-- When the node owns one port, the completion rule uses its whole
    queue, releases its sole service and tests its own wake. -/
theorem Completes.one {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw}
    {mark : Bool} {input : RoleState (family R) n.kind} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
    (single : input.privateState.layout = none) :
    Completes image disc h n a mark input seq rows req r ↔
    ∃ (p : Private (R n.kind)) (q marks : List Nat) (next : Option U64) (reserve : Bool),
      n ∈ image.nodes ∧ n.id = a.target.val ∧ a.kind = .TxComplete ∧
      handler h = (n.kind, .txComplete) ∧ a.key.phase.val = 1 ∧
      ((reserve = true → seq.val < U64.max) ∧
        Egress.CompletionOrder image n a mark q seq reserve (next.getD a.payload)) ∧
      input = ⟨p, q, [a.payload.val], marks⟩ ∧ marks.contains a.payload.val = mark ∧
      Holds image input a.payload.val ∧
      next.map (·.val) = disc.token n.kind p.rest a q p.waiting ∧ reserve = (!p.wake && next.isSome) ∧
      rows = (if reserve then [Host.wake { a with payload := next.getD a.payload } seq] else []) ∧
      req = none ∧
      r = (Egress.finishFrame image n p
        { completed p (disc.finish n.kind p.rest p.serving a) reserve a.payload.val with
          cursor := seq.val + (if reserve then 1 else 0) } q marks a seq reserve mark (next.getD a.payload)).result := by
  unfold Completes
  constructor
  all_goals
    rintro ⟨p, q, marks, next, reserve, member, own, done, which, when', order, equal, snapshot, holds,
      named, wake, emitted, timers, final⟩
    have one : p.layout = none := by rw [equal] at single; exact single
    refine ⟨p, q, marks, next, reserve, member, own, done, which, when', order, ?_, snapshot, holds, ?_, ?_,
      emitted, timers, ?_⟩
    · simpa only [(p.services_one a.payload.val one).1] using equal
    · simpa only [(disc.at_one n.kind p a q one).1] using named
    · simpa only [(p.services_one a.payload.val one).2.2] using wake
    · have doneAt := (disc.at_one n.kind p a q one).2
      obtain ⟨all, left, _⟩ := p.services_one a.payload.val one
      first
        | rw [doneAt, all, left] at final; exact final
        | rw [doneAt, all, left]; exact final

/-- The body stores the advanced cursor. -/
theorem Completes.advances : Advances (Completes image disc) origin := by
  rintro h n a mark input seq rows req r
    ⟨p, q, marks, next, reserve, _, _, _, _, _, _, _, _, _, _, _, rfl, _, rfl⟩
  change seq.val + _ = _
  cases reserve <;> simp

/-- On the stored cursor the result is `completed`, which only counts. -/
theorem Completes.stored {T : Type} (p : Private T) (rest : T) (reserve : Bool) (id : Nat) {seq : Nat}
    (start : seq = p.cursor) :
    { completed p rest reserve id with cursor := seq + (if reserve then 1 else 0) } =
      completed p rest reserve id := by
  subst start; rfl

/-- The result is a function of the arm's inputs and the cursor. -/
theorem Completes.determinate_at {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw}
    {mark : Bool} {input : RoleState (family R) n.kind} {seq : U64} {rows rows' : List Recorded}
    {req req' : Option scalar.SupersededTimer} {r r' : TransitionResult (family R) n.kind}
    (left : Completes image disc h n a mark input seq rows req r)
    (right : Completes image disc h n a mark input seq rows' req' r') : r = r' := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, same, _, _, named, rfl, _, _, rfl⟩ := left
  obtain ⟨p', q', marks', next', reserve', _, _, _, _, _, _, same', _, _, named', rfl, _, _, rfl⟩ := right
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj (same.symm.trans same')
  obtain rfl := Option.map_injective (fun _ _ => UScalar.eq_of_val_eq) (named.trans named'.symm)
  rfl

/-- D1d's `Determinate`, for the F2 and F3 premises of these two arms. -/
theorem Completes.determinate : Determinate (Completes image disc) :=
  fun left right => determinate_at left right

/-- The machine effects of a completion. -/
theorem Completes.effects {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool}
    {input : RoleState (family R) n.kind} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
    (oracle : DescriptorOracleWellFormed image)
    (call : Completes image disc h n a mark input seq rows req r)
    (machine : MachineState (family R)) :
    Effects image machine ⟨n, wire a mark, input, r⟩ := by
  obtain ⟨p, q, marks, next, reserve, _, owner, done, _, _, ⟨_, order⟩, rfl, snapshot, holds, _, _, _, _, rfl⟩ := call
  obtain ⟨moved, unique, absent⟩ := holds.release
  exact Egress.finished_at image n p _ q marks a seq reserve mark done owner _ _ moved unique
    absent holds.marks snapshot (oracle _).1 machine _ order

/-- The departure carries the key of the completion, for F2, F3 and F5. -/
theorem Completes.keys {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool}
    {input : RoleState (family R) n.kind} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
    (call : Completes image disc h n a mark input seq rows req r) :
    ObservationRecordsUseEventKey (wire a mark) r := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call
  simp [ObservationRecordsUseEventKey, Egress.finishFrame]

/-- The children of a call before it sends any. -/
def noChildren : Children := alloc.vec.Vec.new _

/-- The ordered batch: at most one same-instant wake. -/
theorem Completes.returned {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool}
    {input : RoleState (family R) n.kind} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
    (call : Completes image disc h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Completes image disc) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨p, q, marks, next, reserve, _, owner, done, branch, phase, room, _, _, _, _, _, rfl, rfl, rfl⟩ :=
    call
  obtain ⟨last, out, batch⟩ := Host.woken a (next.getD a.payload) seq noChildren reserve phase room.1
    (by change 0 < Usize.max; scalar_tac)
  refine ⟨noChildren, last, out, owner, ?_, keep, rfl, batch, ?_, trivial⟩
  · refine (handler_iff ..).mpr ?_
    rw [role_round_trip, branch, done]; rfl
  · cases reserve <;> rfl

theorem Completes.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Completes image disc) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, marks, _, reserve, member, owner, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      returned.called
    intro child mem
    simp only [Egress.finishFrame] at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨n, member, owner.symm, by cases n.kind <;> trivial⟩
    · contradiction
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, marks, _, reserve, _, _, done, _, _, _, _, _, _, _, _, _, _, rfl⟩ := returned.called
    have keyId := fun i => (oracle i).1
    simp [Egress.finishFrame, ownedEventReference, ownedInServiceReference, keyId]
    exact observed_wire (keyId _) (.inr (congrArg kind done)) mark

/-- **The protocol half of `Arm` for both completion arms.** What remains of
    each `Arm` is `HandlesAt`: that the shipped Rust arm realizes this body. -/
theorem Completes.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Completes image disc) where
  laws := Completes.laws ids oracle
  emit := Completes.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨p, q, marks, next, reserve, _, _, done, _, _, _, _, _, _, _, _, _, _, eq⟩ := ret.called
    exact (no_timer _ _ _ (by simp [wire, done, kind]) (by rw [eq]; rfl) []).1
  effects tr s _ _ _ _ := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact Completes.effects oracle ret.called s

end DispatchProof.Model
