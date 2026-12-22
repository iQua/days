import Proof.Dispatch.Started
import Proof.Dispatch.SwitchArm

/-! # The run starts from the state `TransitionState::new` builds

`Projects` says when a model image is the Rust image: its nodes, its arena and
its initial cursors are read from the image's own tables. The caches that `new`
derives (byte counters, class orders, stage indices) are private state, passed
in; no other part of the projection names an engine state.

* `Starts.arena`: the arena of the returned state is the model image's.
* `Projects.origins`: each LP's stored cursor is the image's (`OriginsStored`).
* `Starts.real`: the returned state satisfies `Real`, the state invariant of
  the arms.
* `production_new`: `production_decoded` for the run that starts from the
  state `new` returns, without its premises on that state. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model SwitchArm

variable {H : Type}

/-! ## The projection -/

/-- One host LP: the fields the scheduling model reads, and the rest. -/
def hostRow (rest : H) (h : image.HostState) : Row H where
  queue := h.queue.contents.map (·.val)
  busy := h.in_service.map (·.val)
  wake := h.tx_ready_pending
  departed := h.departed_packets.val
  cursor := h.next_origin_seq.val
  rest := rest

/-- The host rows of an engine state. `rest` reads everything `hostRow` does
    not name, and not the wrap point of the queue. -/
structure HostDecoding (hosts : State → List (Row H)) where
  rest : State → Nat → image.HostState → H
  rows : ∀ x, hosts x = (HostArm.states x.hosts).mapIdx fun i h => hostRow (rest x i h) h
  ring : ∀ x i {a b}, HostCopy a b → rest x i b = rest x i a

/-- The production storage of the hosts is such a decoding. -/
def production : HostDecoding HostArm.hosts where
  rest x i h := (HostArm.row (HostArm.indices x.hosts) x.tcp_sent_segments x.image i h).rest
  rows _ := rfl
  ring x i a b copy := by
    obtain ⟨eq, _⟩ := copy
    rw [eq]; rfl

/-- What `new` derives from the tables and keeps beside them. -/
structure Caches (H : Type) where
  bytes : Slice (alloc.vec.Vec U64)
  orders : Option scalar.PfcClassOrders
  rest : Nat → image.HostState → H

def caches {hosts : State → List (Row H)} (d : HostDecoding hosts) (x : State) : Caches H :=
  ⟨x.switch_queue_bytes, x.switch_pfc_orders, d.rest x⟩

/-- The image's own role states. -/
def imageRows (im : Image) (c : Caches H) : (k : NodeKind) → List (Row (Role H k))
  | .host => im.host_states.val.mapIdx fun i h => hostRow (c.rest i h) h
  | .switch => im.switch_states.val.mapIdx (row c.bytes c.orders im)

/-- The image's own packets, before any transmission is counted. -/
def imageTable (im : Image) (p : Nat) : Option Model.Resident :=
  ((imported im).find? fun d => d.id.val = p).map fun d =>
    ⟨d.ecn_marked, none, { d with ecn_marked := false }⟩

/-- The model image is the Rust image, read from its own tables. -/
structure Projects (im : Image) (c : Caches H) (net : SimulationImage (family (Role H))) :
    Prop where
  nodes : im.nodes.val.map descriptor = net.nodes
  arena : ∀ k, net.stateArena k = (imageRows im c k).map (decode (imageTable im))
  cursors : ∀ n ∈ net.nodes, ∀ r, (imageRows im c n.kind)[n.stateSlot]? = some r →
    net.initialNextOriginSeq n.id = r.cursor

/-- Every switch LP of the image has one queue. -/
def OneQueue (im : Image) : Prop := ∀ s ∈ im.switch_states.val, s.queues.val.length = 1

/-! ## The returned state is the image's -/

theorem HostCopy.row {a b : image.HostState} (h : HostCopy a b) (r : H) : hostRow r b = hostRow r a := by
  obtain ⟨eq, same⟩ := h
  rw [eq]; simp [hostRow, same]

theorem QueueCopy.fields {a b : image.SwitchQueueState} (h : QueueCopy a b) :
    b.queue.contents = a.queue.contents ∧ b.in_service = a.in_service ∧
      b.tx_ready_pending = a.tx_ready_pending ∧ erase b = erase a := by
  obtain ⟨eq, same⟩ := h
  refine ⟨same, ?_, ?_, ?_⟩ <;> rw [eq] <;> rfl

theorem SwitchCopy.row {a b : image.SwitchState} (h : SwitchCopy a b)
    (bytes : Slice (alloc.vec.Vec U64)) (orders : Option scalar.PfcClassOrders)
    (im : Image) (slot : Nat) : row bytes orders im slot b = row bytes orders im slot a := by
  obtain ⟨eq, queues⟩ := h
  have erased : b.queues.val.map erase = a.queues.val.map erase := by
    clear eq
    generalize a.queues.val = l at queues ⊢
    generalize b.queues.val = m at queues ⊢
    induction queues with
    | nil => rfl
    | cons one _ ih => simp only [List.map_cons, ih, one.fields.2.2.2]
  rw [eq]
  cases shape : a.queues.val <;> cases shape' : b.queues.val <;> rw [shape, shape'] at queues <;>
    cases queues
  · simp [SwitchArm.row, shape, shape']
  · rename_i head _
    obtain ⟨contents, busy, wake, _⟩ := head.fields
    rw [shape, shape'] at erased
    simp [SwitchArm.row, shape, shape', contents, busy, wake] at erased ⊢
    exact erased

theorem mapped {α β : Type} {R : α → α → Prop} {l m : List α} (all : List.Forall₂ R l m)
    (f : Nat → α → β) (same : ∀ i a b, R a b → f i b = f i a) : m.mapIdx f = l.mapIdx f := by
  apply List.ext_getElem?
  intro i
  have len := all.length_eq
  simp only [List.getElem?_mapIdx]
  by_cases h : i < l.length
  · have pair := List.forall₂_iff_get.mp all |>.2 i h (len ▸ h)
    rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (len ▸ h)]
    simp only [Option.map_some, Option.some.injEq]
    exact same i _ _ (by simpa using pair)
  · rw [List.getElem?_eq_none (Nat.not_lt.mp h), List.getElem?_eq_none (len ▸ Nat.not_lt.mp h)]

variable {im : Image} {mode : scalar.ObservationMode} {x : State}
  {hosts : State → List (Row H)} {net : SimulationImage (family (Role H))}

theorem Starts.rows (h : Starts im mode x) (d : HostDecoding hosts) (k : NodeKind) :
    (storage hosts).rows x k = imageRows im (caches d x) k := by
  cases k with
  | host =>
    have eq : hosts x = im.host_states.val.mapIdx fun i h => hostRow (d.rest x i h) h := by
      rw [d.rows x]
      exact mapped h.hosts _ fun i a b copy => by rw [d.ring x i copy, copy.row]
    exact eq
  | switch =>
    have eq : x.switch_states.val.mapIdx (row x.switch_queue_bytes x.switch_pfc_orders x.image) =
        im.switch_states.val.mapIdx (row x.switch_queue_bytes x.switch_pfc_orders im) := by
      rw [h.image]
      exact mapped h.switches _ fun i a b copy => copy.row ..
    exact eq

theorem Starts.table' (h : Starts im mode x) : (storage hosts).table x = imageTable im := by
  funext p
  change (packets x p).map resident = _
  rw [h.table]
  simp only [initial, imageTable, Option.map_map]
  rfl

/-- **The arena of the returned state is the image's.** -/
theorem Starts.arena (h : Starts im mode x) (d : HostDecoding hosts)
    (projects : Projects im (caches d x) net) : Model.arena (storage hosts) x = net.stateArena := by
  funext k
  rw [projects.arena k, ← h.rows d k, ← h.table' (hosts := hosts)]
  rfl

/-- **Each LP's stored cursor is the image's.** -/
theorem Projects.origins {c : Caches H} (projects : Projects im c net)
    (owned : ExactStateOwnership net) : OriginsStored net origin := by
  intro n mem
  have bound := owned.1 n mem
  rw [projects.arena, List.length_map] at bound
  refine ⟨decode (imageTable im) ((imageRows im c n.kind)[n.stateSlot]), ?_, ?_⟩
  · rw [projects.arena, List.getElem?_map, List.getElem?_eq_getElem bound]; rfl
  · exact (projects.cursors n mem _ (List.getElem?_eq_getElem bound)).symm

theorem Starts.range (h : Starts im mode x) (d : HostDecoding hosts)
    (projects : Projects im (caches d x) net) (owned : ExactStateOwnership net) :
    InRange (storage hosts) net x := by
  intro n mem
  have bound := owned.1 n mem
  rwa [projects.arena, List.length_map, ← h.rows d] at bound

/-! ## The state invariant -/

theorem count_hosts (rest : Nat → image.HostState → H) (l : List image.HostState) (p : Nat) :
    (l.mapIdx fun i h => hostRow (rest i h) h).countP (·.busy = some p) =
      ((hostSends l).map (·.val)).count p := by
  induction l generalizing rest with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapIdx_cons, List.countP_cons, ih fun i => rest (i + 1)]
    cases busy : a.in_service with
    | none => simp [hostSends, hostRow, busy]
    | some q => by_cases eq : q.val = p <;> simp [hostSends, hostRow, busy, eq]

theorem count_switches (bytes : Slice (alloc.vec.Vec U64))
    (orders : Option scalar.PfcClassOrders) (l : List image.SwitchState)
    (one : ∀ s ∈ l, s.queues.val.length = 1) (from' p : Nat) :
    (l.mapIdx fun i s => row bytes orders im (from' + i) s).countP (·.busy = some p) =
      ((switchSends l).map (·.val)).count p := by
  induction l generalizing from' with
  | nil => rfl
  | cons a l ih =>
    have rest := ih (fun s mem => one s (List.mem_cons_of_mem _ mem)) (from' + 1)
    obtain ⟨q, shape⟩ := List.length_eq_one_iff.mp (one a List.mem_cons_self)
    rw [List.mapIdx_cons, List.countP_cons]
    have shift : (fun i s => row bytes orders im (from' + (i + 1)) s) =
        fun i s => row bytes orders im (from' + 1 + i) s := by
      funext i s; rw [show from' + (i + 1) = from' + 1 + i by omega]
    rw [shift, rest]
    cases busy : q.in_service with
    | none => simp [switchSends, row, shape, busy]
    | some r => by_cases eq : r.val = p <;> simp [switchSends, row, shape, busy, eq]

/-- **`new` establishes the state invariant of the arms.** -/
theorem Starts.real (h : Starts im mode x) (d : HostDecoding hosts) (one : OneQueue im) :
    Real (storage hosts) x where
  whole := h.whole
  single := by
    intro s mem
    obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp mem
    have pair := List.forall₂_iff_get.mp h.switches
    have copy := pair.2 i (pair.1 ▸ bound) bound
    exact copy.2.length_eq.symm.trans (one _ (List.get_mem ..))
  store := h.store
  counted := by
    intro p e here
    have hostCount : ((storage hosts).rows x .host).countP (·.busy = some p) =
        ((hostSends im.host_states.val).map (·.val)).count p := by
      rw [h.rows d]; exact count_hosts ..
    have switchCount : ((storage hosts).rows x .switch).countP (·.busy = some p) =
        ((switchSends im.switch_states.val).map (·.val)).count p := by
      rw [h.rows d]
      have count := count_switches (im := im) x.switch_queue_bytes x.switch_pfc_orders _ one 0 p
      simp only [Nat.zero_add] at count
      exact count
    replace here : Start.packets x p = some e := here
    rw [h.table] at here
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp here
    simp only [serving, hostCount, switchCount, List.map_append, List.count_append, le_refl]
  idle := by
    intro p e here gone
    replace here : Start.packets x p = some e := here
    rw [h.table] at here
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp here
    cases gone

/-! ## The run -/

variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A State Y}

/-- **The production run from the state `new` returns.** Compared with
    `production_decoded`, the premises on the initial engine state are gone:
    its arena, its cursors, its decoding, its empty timer buffer and the
    state invariant of the arms. The premises on `im` and `model` are facts
    of the image. -/
theorem production_new {q last : Queue HeapT M} {final : State} {y : Y}
    {good : Kept → Prop} {course : Course} {payloads : RoleState (family (Role H)) .host → Nat}
    {reached : Reached H}
    (decoding : HostDecoding hosts)
    (ran' : scalar.TransitionState.new im mode = ok (.Ok x))
    (packets : im.initial_packets.val.length ≤ 2 ^ 30) (wire : (placed im).length ≤ 2 ^ 30)
    (one : OneQueue im) (projects : Projects im (caches decoding x) net)
    (configured : ∀ r ∈ imageRows im (caches decoding x) .switch, good r.rest)
    (buf : TimerBuffer d (view (storage hosts) net (Inv net hosts good course payloads reached)))
    (held : buf.held = (storage hosts).timers)
    (rest' : buf.rest = Rest (storage hosts) net (Inv net hosts good course payloads reached))
    {arms : model.TransitionHandler → Body (family (Role H))}
    (each : ∀ h, Arm buf net (arms h) c.marks h)
    (nodes : d.nodes.val = im.nodes.val) (stop : d.stop.val = net.stopTimeNs)
    (static : StaticImageWellFormed net) (roles : InitialEventsRoleCorrect net)
    (fallback : (n : NodeDescriptor) → RoleState (family (Role H)) n.kind)
    (machine : Sound net (prepared net fallback) ∧ OnCourse net course (prepared net fallback) ∧
      Ticking net (prepared net fallback) ∧ Issued net (counters payloads) (prepared net fallback) ∧
      Lining net (prepared net fallback) ∧ reached x (prepared net fallback))
    (startup : Startup c net q) (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine net (prepared net fallback) ∧
      Execution c d net (pinned (Dispatched arms) origin) (view (storage hosts) net
        (Inv net hosts good course payloads reached)) q (prepared net fallback) x y last final log frames after := by
  have starts := new_starts packets wire ran'
  have owned : ExactStateOwnership net := static.2.1
  refine production_decoded buf each (nodes ▸ projects.nodes) stop
    (valid_decoded static.1) (projects.origins owned) static roles fallback
    (starts.arena decoding projects) ?_ ?_ startup memory ran
  · rw [held]; exact starts.unused.timers
  · rw [rest']
    refine ⟨starts.range decoding projects owned, starts.real decoding one, ?_, machine⟩
    intro r mem
    rw [starts.rows decoding] at mem
    exact configured r mem

end DispatchProof.Start
