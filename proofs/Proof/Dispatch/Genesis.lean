import Proof.Dispatch.Started
import Proof.Dispatch.SwitchArm

/-! # The run starts from the state `TransitionState::new` builds

`Projects` says when a model image is the Rust image: its nodes, its arena and
its initial cursors are read from the image's own tables. The caches that `new`
derives (byte counters, class orders, stage indices, TCP ledger) are private
state, passed in; no other part of the projection names an engine state. The CE
bits of the packets in service come from the run (`Fixed.sent`).

* `Starts.arena`: the arena of the returned state is the model image's.
* `Projects.origins`: each LP's stored cursor is the image's (`OriginsStored`).
* `Starts.real`: the returned state satisfies `Real`, the state invariant of
  the arms.
* `production_new`: `production_decoded` for the run that starts from the
  state `new` returns, without its premises on that state. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model SwitchArm

/-! ## The projection -/

/-- What `new` derives from the tables and keeps beside them. -/
structure Caches where
  bytes : Slice (alloc.vec.Vec U64)
  orders : Option scalar.PfcClassOrders
  indices : List stage_index.HostStageSlot
  ledger : HostArm.Ledger

def caches (x : State) : Caches :=
  ⟨x.switch_queue_bytes, x.switch_pfc_orders, HostArm.indices x.hosts, x.tcp_sent_segments⟩

/-- The image's own role states. `bits` is the CE bit of each packet in service. -/
def imageRows (bits : SentBits) (im : Image) (c : Caches) : (k : NodeKind) → List (Row (Role HostArm.Kept k))
  | .host => im.host_states.val.mapIdx (HostArm.row bits c.indices c.ledger im)
  | .switch => im.switch_states.val.mapIdx (row bits c.bytes c.orders im)

/-- The image's own packets, before any transmission is counted. -/
def imageTable (im : Image) (p : Nat) : Option Model.Resident :=
  ((imported im).find? fun d => d.id.val = p).map fun d =>
    ⟨d.ecn_marked, none, { d with ecn_marked := false }⟩

/-- The model image is the Rust image, read from its own tables. -/
structure Projects (bits : SentBits) (im : Image) (c : Caches)
    (net : SimulationImage (family (Role HostArm.Kept))) :
    Prop where
  nodes : im.nodes.val.map descriptor = net.nodes
  arena : ∀ k, net.stateArena k = (imageRows bits im c k).map (decode (imageTable im))
  cursors : ∀ n ∈ net.nodes, ∀ r, (imageRows bits im c n.kind)[n.stateSlot]? = some r →
    net.initialNextOriginSeq n.id = r.cursor

/-- Every switch LP of the image has one queue. -/
def OneQueue (im : Image) : Prop := ∀ s ∈ im.switch_states.val, s.queues.val.length = 1

/-! ## The returned state is the image's -/

theorem HostCopy.row {a b : image.HostState} (h : HostCopy a b) (bits : SentBits)
    (indices : List stage_index.HostStageSlot) (ledger : HostArm.Ledger) (im : Image) (slot : Nat) :
    HostArm.row bits indices ledger im slot b = HostArm.row bits indices ledger im slot a := by
  obtain ⟨eq, same⟩ := h
  rw [eq]; simp [HostArm.row, HostArm.erase, same]

/-- A clone can move the wrap point of the high FIFO independently.
All the projections read the queue in logical order. -/
theorem copied_control (c : Option image.SwitchLinkControl) :
    let d := c.map Cloned.copiedControl
    unrecorded d = unrecorded c ∧ Completion.high d = Completion.high c ∧
      recordsOf d = recordsOf c ∧ optionsOf d = optionsOf c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | s) <;>
    simp [Cloned.copiedControl, unrecorded, Completion.high, recordsOf, optionsOf, highView, Cloned.copiedTrim]
  cases s.trim <;> exact ⟨rfl, rfl⟩

theorem QueueCopy.fields {a b : image.SwitchQueueState} (h : QueueCopy a b) :
    b.queue.contents = a.queue.contents ∧ b.in_service = a.in_service ∧
      b.tx_ready_pending = a.tx_ready_pending ∧ b.pfc = a.pfc.map Cloned.copiedControl ∧
      erase b = erase a := by
  obtain ⟨eq, same⟩ := h
  refine ⟨same, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
  simp [erase, (copied_control a.pfc).1]

theorem SwitchCopy.row {a b : image.SwitchState} (h : SwitchCopy a b) (bits : SentBits)
    (bytes : Slice (alloc.vec.Vec U64)) (orders : Option scalar.PfcClassOrders)
    (im : Image) (slot : Nat) : row bits bytes orders im slot b = row bits bytes orders im slot a := by
  obtain ⟨eq, queues⟩ := h
  have erased : b.queues.val.map erase = a.queues.val.map erase := by
    clear eq
    generalize a.queues.val = l at queues ⊢
    generalize b.queues.val = m at queues ⊢
    induction queues with
    | nil => rfl
    | cons one _ ih => simp only [List.map_cons, ih, one.fields.2.2.2.2]
  rw [eq]
  cases shape : a.queues.val <;> cases shape' : b.queues.val <;> rw [shape, shape'] at queues <;>
    cases queues
  · simp [SwitchArm.row, shape, shape']
  · rename_i head _
    obtain ⟨contents, busy, wake, control, _⟩ := head.fields
    rw [shape, shape'] at erased
    have high := fun c => (copied_control c).2.1
    have int := fun c => (copied_control c).2.2.1
    have sack := fun c => (copied_control c).2.2.2
    simp [SwitchArm.row, shape, shape', Completion.waitingPackets, contents, busy, wake, control, high, int, sack] at erased ⊢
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

variable {im : Image} {mode : scalar.ObservationMode} {x : State} {bits : SentBits}
  {net : SimulationImage (family (Role HostArm.Kept))}

/-- The storage that every arm reads, with the production host rows. -/
abbrev store (bits : SentBits) : Storage State (Role HostArm.Kept) := storage bits (HostArm.hosts bits)

theorem Starts.rows (h : Starts im mode x) (k : NodeKind) :
    (store bits).rows x k = imageRows bits im (caches x) k := by
  cases k with
  | host =>
    change HostArm.hosts bits x = _
    unfold HostArm.hosts
    rw [h.image]
    exact mapped h.hosts _ fun i a b copy => copy.row ..
  | switch =>
    change x.switch_states.val.mapIdx (row bits x.switch_queue_bytes x.switch_pfc_orders x.image) = _
    rw [h.image]
    exact mapped h.switches _ fun i a b copy => copy.row ..

theorem Starts.current (h : Starts im mode x) (p : Nat) :
    (packets x p).map resident = imageTable im p := by
  rw [h.table]
  simp only [initial, imageTable, Option.map_map]
  rfl

theorem Starts.table' (h : Starts im mode x) : (store bits).table x = imageTable im := by
  refine congrArg₂ Model.Table.mk (funext h.current) ?_
  funext p
  change (packets x p).map (active x p) = (imageTable im p).map Resident.seen
  rw [← h.current]
  cases packets x p with
  | none => rfl
  | some e => exact congrArg some (active_zero (h.clean p))

/-- A completion already present in the image sends that imported descriptor. -/
structure InitialFrames (im : Image) (net : SimulationImage (family (Role HostArm.Kept))) : Prop where
  header : ∀ d ∈ imported im, (factsOf d).kind = .roceTrimmed → ∀ t, net.trimming = some t →
    (net.packetIdentity d.id.val).header t.sizeBytes = copyOf d.id.val d
  complete : ∀ b ∈ net.initialEvents, b.kind = .txComplete → ∀ d ∈ imported im, d.id.val = b.payload →
    net.wirePacket b = copyOf b.payload d

/-- A later cut has no effect on the descriptor loaded at startup. -/
def initialCopy (net : SimulationImage (family (Role HostArm.Kept))) (p : Nat) : PacketIdentity :=
  match net.trimming with
  | none => net.packetIdentity p
  | some t => if t.cut p == some .imported then (net.packetIdentity p).header t.sizeBytes
    else net.packetIdentity p

theorem InitialFrames.of_entries (initial : InitialCopiesValid net) (oracle : DescriptorOracleWellFormed net)
    (entries : ∀ d ∈ imported im, initialCopy net d.id.val = copyOf d.id.val d) :
    InitialFrames im net := by
  refine ⟨?_, ?_⟩
  · intro d mem kind t setting
    have eq := entries d mem
    simp only [initialCopy, setting] at eq
    split at eq
    · exact eq
    · exact absurd ((congrArg PacketIdentity.kind eq).trans kind) (oracle _).2.2
  intro b mem done d known id
  have eq := entries d known
  rw [id] at eq
  rw [← eq]
  unfold InitialCopiesValid at initial
  unfold SimulationImage.wirePacket SimulationImage.copyAt initialCopy
  cases ht : net.trimming with
  | none => rfl
  | some t =>
    rw [ht] at initial
    rw [(initial.2.2.1 b mem (by rw [done]; decide)).2.1]

theorem Starts.copies (h : Starts im mode x) (initial : InitialCopiesValid net)
    (frames : InitialFrames im net)
    (fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind) :
    SavedCopies net x (prepared net fallback) := by
  refine ⟨fun p _ _ nz => absurd (h.clean p) nz, fun b mem done e stored => ?_, fun b mem done marked => ?_, ?_⟩
  · rw [transmitted_zero (h.clean _)]
    change Start.packets x b.payload = some e at stored
    rw [h.table] at stored
    obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp stored
    exact frames.complete b mem done d (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found)
  · unfold InitialCopiesValid at initial
    cases ht : net.trimming with
    | none => simp [SimulationImage.headerAt, SimulationImage.cut, ht] at marked
    | some t =>
      rw [ht] at initial
      obtain ⟨_, atOrigin, role⟩ := initial.2.2.1 b mem (by rw [done]; decide)
      rw [atOrigin] at marked
      exact (role (beq_iff_eq.mp marked)).1
  · intro p e stored
    change Start.packets x p = some e at stored
    rw [h.table] at stored
    obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp stored
    have id : d.id.val = p := by simpa using List.find?_some found
    subst p
    exact frames.header d (List.mem_of_find?_eq_some found)

/-- **The arena of the returned state is the image's.** -/
theorem Starts.arena (h : Starts im mode x) (projects : Projects bits im (caches x) net) :
    Model.arena (store bits) x = net.stateArena := by
  funext k
  rw [projects.arena k, ← h.rows k, ← h.table' (bits := bits)]
  rfl

/-- **Each LP's stored cursor is the image's.** -/
theorem Projects.origins {c : Caches} (projects : Projects bits im c net)
    (owned : ExactStateOwnership net) : OriginsStored net origin := by
  intro n mem
  have bound := owned.1 n mem
  rw [projects.arena, List.length_map] at bound
  refine ⟨decode (imageTable im) ((imageRows bits im c n.kind)[n.stateSlot]), ?_, ?_⟩
  · rw [projects.arena, List.getElem?_map, List.getElem?_eq_getElem bound]; rfl
  · exact (projects.cursors n mem _ (List.getElem?_eq_getElem bound)).symm

theorem Starts.range (h : Starts im mode x) (projects : Projects bits im (caches x) net)
    (owned : ExactStateOwnership net) : InRange (store bits) net x := by
  intro n mem
  have bound := owned.1 n mem
  rwa [projects.arena, List.length_map, ← h.rows] at bound

/-! ## The state invariant -/

theorem count_hosts (f : Nat → image.HostState → Row HostArm.Kept)
    (busy : ∀ i h, (f i h).busy = h.in_service.map (·.val)) (l : List image.HostState) (p : Nat) :
    (l.mapIdx f).countP (·.busy = some p) = ((hostSends l).map (·.val)).count p := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapIdx_cons, List.countP_cons, ih _ fun i => busy (i + 1), busy]
    cases here : a.in_service with
    | none => simp [hostSends, here]
    | some q => by_cases eq : q.val = p <;> simp [hostSends, here, eq]

theorem count_switches (bytes : Slice (alloc.vec.Vec U64))
    (orders : Option scalar.PfcClassOrders) (l : List image.SwitchState)
    (one : ∀ s ∈ l, s.queues.val.length = 1) (from' p : Nat) :
    (l.mapIdx fun i s => row bits bytes orders im (from' + i) s).countP (·.busy = some p) =
      ((switchSends l).map (·.val)).count p := by
  induction l generalizing from' with
  | nil => rfl
  | cons a l ih =>
    have rest := ih (fun s mem => one s (List.mem_cons_of_mem _ mem)) (from' + 1)
    obtain ⟨q, shape⟩ := List.length_eq_one_iff.mp (one a List.mem_cons_self)
    rw [List.mapIdx_cons, List.countP_cons]
    have shift : (fun i s => row bits bytes orders im (from' + (i + 1)) s) =
        fun i s => row bits bytes orders im (from' + 1 + i) s := by
      funext i s; rw [show from' + (i + 1) = from' + 1 + i by omega]
    rw [shift, rest]
    cases busy : q.in_service with
    | none => simp [switchSends, row, shape, busy]
    | some r => by_cases eq : r.val = p <;> simp [switchSends, row, shape, busy, eq]

/-- **`new` establishes the state invariant of the arms.** -/
theorem Starts.real (h : Starts im mode x) (one : OneQueue im) : Real (store bits) x where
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
    have hostCount : ((store bits).rows x .host).countP (·.busy = some p) =
        ((hostSends im.host_states.val).map (·.val)).count p := by
      rw [h.rows]; exact count_hosts _ (fun _ _ => rfl) _ p
    have switchCount : ((store bits).rows x .switch).countP (·.busy = some p) =
        ((switchSends im.switch_states.val).map (·.val)).count p := by
      rw [h.rows]
      have count := count_switches (im := im) (bits := bits) x.switch_queue_bytes x.switch_pfc_orders _ one 0 p
      simp only [Nat.zero_add] at count
      exact count
    replace here : Start.packets x p = some e := here
    rw [h.table] at here
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp here
    simp only [serving, hostCount, switchCount, List.map_append, List.count_append]
  idle := by
    intro p e here gone
    replace here : Start.packets x p = some e := here
    rw [h.table] at here
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp here
    cases gone
  leaves := by
    intro p e here gone
    replace here : Start.packets x p = some e := here
    rw [h.table] at here
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp here
    cases gone

/-! ## The run -/

variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A State Y}

/-- `Inv` with the production host storage. -/
abbrev Arms (bits : SentBits) (net : SimulationImage (family (Role HostArm.Kept))) (good : Kept → Prop)
    (course : Course) (reached : Reached HostArm.Kept) :=
  Inv bits net (HostArm.hosts bits) good course HostArm.payloads reached

/-- **The production run from the state `new` returns.** Compared with
    `production_decoded`, the premises on the initial engine state are gone:
    its arena, its cursors, its decoding, its empty timer buffer and the
    state invariant of the arms. The premises on `im` and `model` are facts
    of the image. -/
theorem production_new {q last : Queue HeapT M} {final : State} {y : Y}
    {good : Kept → Prop} {course : Course} {reached : Reached HostArm.Kept}
    (ran' : scalar.TransitionState.new im mode = ok (.Ok x))
    (one : OneQueue im) (projects : Projects bits im (caches x) net)
    (configured : ∀ r ∈ imageRows bits im (caches x) .switch, good r.rest)
    (buf : TimerBuffer d (view (store bits) net (Arms bits net good course reached)))
    (held : buf.held = (store bits).timers)
    (rest' : buf.rest = Rest (store bits) net (Arms bits net good course reached))
    {arms : model.TransitionHandler → Body (family (Role HostArm.Kept))}
    (each : ∀ h, Arm buf net (arms h) c.marks h)
    (nodes : d.nodes.val = im.nodes.val) (stop : d.stop.val = net.stopTimeNs)
    (static : StaticImageWellFormed net) (roles : InitialEventsRoleCorrect net) (frames : InitialFrames im net)
    (fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind)
    (machine : Sound net (prepared net fallback) ∧ OnCourse net course (prepared net fallback) ∧
      Ticking net (prepared net fallback) ∧ Issued net (counters HostArm.payloads) (prepared net fallback) ∧
      Lining net (prepared net fallback) ∧ reached x (prepared net fallback))
    (startup : Startup c net q) (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine net (prepared net fallback) ∧
      Execution c d net (pinned (Dispatched arms) origin) (view (store bits) net
        (Arms bits net good course reached)) q (prepared net fallback) x y last final log frames
        after := by
  have starts := new_starts ran'
  have owned : ExactStateOwnership net := static.2.1
  refine production_decoded buf each (nodes ▸ projects.nodes) stop
    (valid_decoded static.1) (projects.origins owned) static roles fallback
    (starts.arena projects) ?_ ?_ startup memory ran
  · rw [held]; exact starts.unused.timers
  · rw [rest']
    obtain ⟨sound, on, ticks, issued, lines, here⟩ := machine
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, initial⟩ := static
    refine ⟨starts.range projects owned, starts.real one, ?_, sound, on, ticks, issued,
      ⟨lines, starts.copies initial frames fallback⟩, here⟩
    intro r mem
    rw [starts.rows] at mem
    exact configured r mem

end DispatchProof.Start
