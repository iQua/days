import Proof.Local.Walk
import Proof.Dispatch.HostState
import Proof.Dispatch.Recording
import Proof.Dispatch.TcpLedger
import Proof.Dispatch.Choices

/-! # The part of the serial state that belongs to one LP

The serial engine keeps every LP in one state, `g`. A worker of the multicore engine keeps LP `n`
alone, in a state `l` with `local_node = some n` and the LP's own tables at slot 0. `Part n g l`
says that `l` is the part of `g` that belongs to `n`. It leaves these fields free: the records and
their totals, the probes, and every packet that `n` does not hold.

`Twin n A o g l` holds during a call for `n` that began in the pair of states `o`: `Part`, and what
the call did since then. Both states have grown by the same records, and the rest of `g` is as it was.
The call owns the packets in `A`: the one that arrives. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (choiceOf)

abbrev State := scalar.TransitionState
abbrev Node := image.NodeDescriptor
abbrev Packet := image.PacketDescriptor
abbrev Entry := StoreSpec.Entry Packet
abbrev Record := DispatchProof.Ledger.Entry

/-- The slot of LP `n` in the serial state. -/
abbrev home (n : Node) : Usize := UScalar.cast .Usize n.state_slot

/-! ## Tables with one entry for each LP -/

section tables
variable {σ α : Type} (n : Node) (look : σ → Nat → Option α)

/-- What `n` has in a table: whatever the worker has at slot 0, the serial engine has at the home of `n`. -/
def Mine (g l : σ) : Prop := ∀ a, look l 0 = some a → look g (home n).val = some a

/-- A table during a call for `n`: `g₀`, `l₀` before, `g`, `l` now. The entries of the other LPs stay,
    and all of the serial table does if the worker has no entry in it. -/
structure Table (g₀ l₀ g l : σ) : Prop where
  mine : Mine n look g l
  other : ∀ i, i ≠ (home n).val ∨ look l₀ 0 = none → look g i = look g₀ i
  same : look l 0 = none ↔ look l₀ 0 = none

end tables

abbrev Host := image.HostState × stage_index.HostStageSlot
def seats (h : scalar.HostStore) (i : Nat) : Option Host :=
  ((HostArm.states h)[i]?).bind fun s => ((HostArm.indices h)[i]?).map (s, ·)
def vec {α : Type} (v : alloc.vec.Vec α) (i : Nat) : Option α := v.val[i]?
def slice {α : Type} (v : Slice α) (i : Nat) : Option α := v.val[i]?

abbrev Order := scalar.pfc.order.PfcClassOrder (alloc.collections.vec_deque.VecDeque U64 alloc.alloc.Global)
/-- The class order of queue `q` at slot `i`. Most queues have none, in both engines. -/
def order (t : Option scalar.PfcClassOrders) (i q : Nat) : Option Order :=
  t.bind fun t => (t.entries.find? fun e => e.1.1.val = i ∧ e.1.2.val = q).map (·.2)

/-- The class orders during a call for `n`. A worker of a switch has exactly those of its switch. -/
structure Orders (n : Node) (g₀ g l : Option scalar.PfcClassOrders) : Prop where
  mine : n.kind = .Switch → ∀ q, order g (home n).val q = order l 0 q
  other : ∀ i q, i ≠ (home n).val ∨ n.kind ≠ .Switch → order g i q = order g₀ i q

/-! ## What the image says about one LP -/

def hosts (n : Node) : Bool := match n.kind with | .Host => true | .Switch => false

/-- Flow `f` starts at host `n`. -/
def owns (net : image.SimulationImage) (n : Node) (f : event.FlowId) : Bool :=
  hosts n && (net.flows.deref.val[(UScalar.cast .Usize f : Usize).val]?).any fun w => decide (w.source = n.id)

/-- `n` is a host with selective RoCE. -/
def selects (net : image.SimulationImage) (n : Node) : Bool :=
  hosts n && (net.host_states.val[(home n).val]?).any (·.roce_selective.isSome)

/-- The store of a worker that finds the state of its host also finds the stage index of it. -/
def Level (h : scalar.HostStore) : Prop := (HostArm.states h)[0]? = (seats h 0).map (·.1)

/-- Each flow that the index of the host finds starts there. -/
def Finds (net : image.SimulationImage) (n : Node) (h : scalar.HostStore) : Prop :=
  ∀ s i, seats h 0 = some (s, i) → ∀ f p, stage_index.KeyedList.first_position i.index.generators_by_flow f = ok (some p) → owns net n f = true

/-- The delay tables and the places of the Swift pairs at host `i`. A store without Swift has none. -/
def swifts (h : scalar.HostStore) (i : Nat) : (Nat → Option swift.SwiftScaleTable) × List Usize :=
  (fun p => ((HostArm.swiftTables h).bind fun t => t.1[i]?).bind fun v => v.val[p]?.join,
    (((HostArm.swiftTables h).bind fun t => t.2[i]?).map (·.val)).getD [])

/-! ## Packets -/

/-- The packets that wait at the host of a worker. -/
def waiting (l : State) : List Nat := (seats l.hosts 0).elim [] (·.1.queue.contents.map (·.val))

/-- How many transmissions of a packet an entry counts. -/
def sent (e : Option Entry) : Nat := e.elim 0 (·.resident.transmitters)

/-- `b` is the packet `a`, and has its congestion bit only if `a` has. A switch that receives a packet
    sets the bit in the one serial entry, while the sender may still transmit its own copy. -/
def Near (a b : Packet) : Prop := ∃ e, b = { a with ecn_marked := e } ∧ (e = true → a.ecn_marked = true)

/-- `b` is a worker's copy of the serial entry `a`. While the worker does not transmit the packet, the
    copy is exact, and no other LP has dropped or received the packet. -/
structure Copy (a b : Entry) : Prop where
  near : Near a.descriptor b.descriptor
  fewer : b.resident.transmitters ≤ a.resident.transmitters
  exact : b.resident.transmitters = 0 → a.descriptor = b.descriptor ∧ a.resident.terminal = false

/-- The serial entry `a` and the worker's entry `b` of one packet, which waits at the host if `w`. Both
    engines have a waiting packet, with the same source time, and the host does not transmit it. -/
structure Held (w : Prop) (a b : Option Entry) : Prop where
  copy : ∀ y, b = some y → ∃ x, a = some x ∧ Copy x y
  waits : w → ∃ x y, a = some x ∧ b = some y ∧ y.resident.transmitters = 0 ∧ x.sourceTime = y.sourceTime

/-- What a call for `n` did to one packet: `a₀`, `b₀` before, `a`, `b` now. Its count changes by the
    transmissions of `n` alone. The serial entry stays, with a congestion bit more if the call owns the
    packet. Or `n` alone transmitted the packet, which may have left. The call does that only to a packet
    that it owns or that was terminal. A packet that the call owns arrived at `n`, and `n` does not transmit it. -/
structure Moved (owned : Prop) (a₀ b₀ a b : Option Entry) : Prop where
  count : sent a + sent b₀ = sent a₀ + sent b
  other : ¬owned → ∀ x₀, a₀ = some x₀ → (sent a₀ ≤ sent b₀ ∧ x₀.resident.terminal = true) ∨ ∃ x, a = some x ∧
    x.descriptor = x₀.descriptor ∧ x.sourceTime = x₀.sourceTime ∧ x.resident.terminal = x₀.resident.terminal
  mine : owned → ∀ x₀, a₀ = some x₀ → sent a₀ ≤ sent b₀ ∨ ∃ x, a = some x ∧ Near x.descriptor x₀.descriptor
  idle : owned → ∀ y, b = some y → y.resident.transmitters = 0
  /-- The worker loses no other packet than one that it owns or that it transmitted. -/
  stays : ¬owned → ∀ y₀, b₀ = some y₀ → y₀.resident.transmitters = 0 → b ≠ none

/-! ## The relations -/

/-- A worker has only the tables of the kind of its LP. -/
def Role (n : Node) (l : State) : Prop := match n.kind with
  | .Host => vec l.switch_states 0 = none ∧ slice l.switch_queue_bytes 0 = none
  | .Switch => seats l.hosts 0 = none

/-- The state that the sprayer keeps for flow `f`. -/
def sprayed (s : scalar.SprayFlowStore) (f : event.FlowId) : Result (Option (spray.SprayFlowState × spray.SprayEpochCache)) := do
  let (o, _) ← scalar.SprayFlowStore.flow_mut s f
  ok o

/-- The state of the sprayer: without spraying none, in both engines. With it, both have the same path
    choice for a packet that the worker has, no choice for a packet that they do not have, and the same
    state of a flow that starts at `n`. -/
def Sprays (n : Node) (g l : State) : Prop := match g.spray, l.spray with
  | none, none => True
  | some x, some y => StoreProof.StoreInv choiceOf x.packets ∧ StoreProof.StoreInv choiceOf y.packets ∧
      (∀ p, packets g p = none → StoreProof.storeMap choiceOf x.packets p = none) ∧
      (∀ p, StoreProof.storeMap choiceOf y.packets p = if packets l p = none then none else StoreProof.storeMap choiceOf x.packets p) ∧
      ∀ f, owns g.image n f = true → sprayed x.flows f = sprayed y.flows f
  | _, _ => False

/-- Without spraying in the serial engine, the worker has none. -/
theorem Sprays.calm {n : Node} {g l : State} (free : g.spray = none) : Sprays n g l ↔ l.spray = none := by
  unfold Sprays; rw [free]; cases l.spray <;> simp

/-- **The state `l` of a worker is the part of the serial state `g` that belongs to LP `n`.** Without
    HPCC telemetry in flight. -/
structure Part (n : Node) (g l : State) : Prop where
  whole : g.local_node = none
  mine : l.local_node = some n
  net : l.image = g.image
  mode : l.observation_mode = g.observation_mode
  sprays : Sprays n g l
  role : Role n l
  selective : l.has_selective_roce = selects g.image n
  hosts : Mine n seats g.hosts l.hosts
  switches : Mine n vec g.switch_states l.switch_states
  bytes : Mine n slice g.switch_queue_bytes l.switch_queue_bytes
  orders : n.kind = .Switch → ∀ q, order g.switch_pfc_orders (home n).val q = order l.switch_pfc_orders 0 q
  store : StoreProof.StoreInv StoreProof.payloadOf g.packets
  lstore : StoreProof.StoreInv StoreProof.payloadOf l.packets
  held : ∀ p, Held (p ∈ waiting l) (packets g p) (packets l p)
  /-- A worker keeps the sent TCP segments of the flows that start at its host. -/
  segments : l.tcp_sent_segments = TcpLedger.slice (owns g.image n) g.tcp_sent_segments
  sorted : TcpLedger.Ordered g.tcp_sent_segments.entries
  finds : Finds g.image n l.hosts
  level : Level l.hosts
  scales : n.kind = .Host → swifts g.hosts (home n).val = swifts l.hosts 0

/-! ## Records -/

/-- Both lists grew by the same rows. -/
def Grew {α : Type} (g₀ l₀ g l : List α) : Prop := ∃ rows, g = g₀ ++ rows ∧ l = l₀ ++ rows

/-- The same record of the same packet. -/
inductive Alike : Record → Record → Prop
  | sourced {p q} : Near p q → Alike (.sourced p) (.sourced q)
  | departed {p q k} : Near p q → Alike (.departed p k) (.departed q k)
  | arrived {p q k d} : Near p q → Alike (.arrived p k d) (.arrived q k d)

/-- Both engines wrote the same records since `o`: totals, rows and observed packets. -/
def Books (o : State × State) (g l : State) : Prop :=
  ∃ es fs, List.Forall₂ Alike es fs ∧ Completion.Wrote es o.1 g ∧ Completion.Wrote fs o.2 l

/-- **The two states during a call for `n`** that began in `o`. -/
structure Twin (n : Node) (A : Nat → Prop) (o : State × State) (g l : State) : Prop where
  whole : g.local_node = none
  mine : l.local_node = some n
  net : l.image = g.image
  mode : l.observation_mode = g.observation_mode
  free : g.spray = none
  bare : l.spray = none
  still : g.image = o.1.image ∧ g.observation_mode = o.1.observation_mode
  role : Role n o.2
  selective : l.has_selective_roce = selects g.image n
  hosts : Table n seats o.1.hosts o.2.hosts g.hosts l.hosts
  switches : Table n vec o.1.switch_states o.2.switch_states g.switch_states l.switch_states
  bytes : Table n slice o.1.switch_queue_bytes o.2.switch_queue_bytes g.switch_queue_bytes l.switch_queue_bytes
  orders : Orders n o.1.switch_pfc_orders g.switch_pfc_orders l.switch_pfc_orders
  store : StoreProof.StoreInv StoreProof.payloadOf g.packets
  lstore : StoreProof.StoreInv StoreProof.payloadOf l.packets
  held : ∀ p, Held (p ∈ waiting l) (packets g p) (packets l p)
  moved : ∀ p, Moved (A p) (packets o.1 p) (packets o.2 p) (packets g p) (packets l p)
  segments : l.tcp_sent_segments = TcpLedger.slice (owns g.image n) g.tcp_sent_segments
  sorted : TcpLedger.Ordered g.tcp_sent_segments.entries
  /-- The segments of the other flows stay. -/
  aside : ∀ keep : event.FlowId → Bool, (∀ f, owns g.image n f = true → keep f = false) →
    TcpLedger.slice keep g.tcp_sent_segments = TcpLedger.slice keep o.1.tcp_sent_segments
  finds : Finds g.image n l.hosts
  level : Level l.hosts
  scales : n.kind = .Host → swifts g.hosts (home n).val = swifts l.hosts 0
  scaled : swifts g.hosts = swifts o.1.hosts
  timers : Grew o.1.superseded_timers.val o.2.superseded_timers.val g.superseded_timers.val l.superseded_timers.val
  books : Books o g l

/-- What two related states share, as definitional equations. -/
@[shape] theorem Twin.shape {n : Node} {A : Nat → Prop} {o : State × State} {g l : State} (T : Twin n A o g l) :
    ∃ g' l' : State, g = { g' with local_node := none, spray := none } ∧
      l = { l' with local_node := some n, spray := none, image := g'.image, observation_mode := g'.observation_mode } := by
  refine ⟨g, l, ?_, ?_⟩
  · rw [← T.whole, ← T.free]
  · rw [← T.mine, ← T.bare, ← T.net, ← T.mode]

/-- A copy of a packet has the same fields, but for the congestion bit. -/
@[shape] theorem Near.shape {a b : Packet} (h : Near a b) : ∃ e, b = { a with ecn_marked := e } := h.imp fun _ h => h.1

variable {m n : Node} {A : Nat → Prop} {o : State × State} {g k g' k' l : State}

theorem Mine.table {σ α : Type} {look : σ → Nat → Option α} {g l : σ} (M : Mine n look g l) : Table n look g l g l :=
  ⟨M, fun _ _ => rfl, Iff.rfl⟩
theorem Grew.refl {α : Type} {g l : List α} : Grew g l g l := ⟨[], by simp, by simp⟩

/-- A call without spraying begins. -/
theorem Part.twin (P : Part n g l) (free : g.spray = none) (A : Nat → Prop) (fresh : ∀ p, A p → ∀ y, packets l p = some y → y.resident.transmitters = 0) : Twin n A (g, l) g l :=
  { P with
    free, bare := (Sprays.calm free).mp P.sprays
    still := ⟨rfl, rfl⟩, aside := fun _ _ => rfl, scaled := rfl, hosts := P.hosts.table, switches := P.switches.table, bytes := P.bytes.table
    orders := ⟨P.orders, fun _ _ _ => rfl⟩
    moved := fun p => ⟨rfl, fun _ x h => .inr ⟨x, h, rfl, rfl, rfl⟩, fun _ x h => .inr ⟨x, h, _, rfl, id⟩, fresh p, fun _ y h _ no => by cases h.symm.trans no⟩
    timers := .refl
    books := ⟨[], [], .nil, .refl _, .refl _⟩ }

/-- A call ends, and the state of the worker is still the part of the serial state. -/
theorem Twin.part (T : Twin n A o g l) : Part n g l :=
  { T with
    sprays := (Sprays.calm T.free).mpr T.bare
    hosts := T.hosts.mine, switches := T.switches.mine, bytes := T.bytes.mine, orders := T.orders.mine
    role := by
      have := T.role
      unfold Role at this ⊢
      split at this
      · exact ⟨T.switches.same.mpr this.1, T.bytes.same.mpr this.2⟩
      · exact T.hosts.same.mpr this }

/-! ## A call for another LP -/

/-- Two LPs have different ids, and differ in kind or in slot. -/
def Apart (m n : Node) : Prop := m.id ≠ n.id ∧ (m.kind = n.kind → (home m).val ≠ (home n).val)

theorem Near.refl (a : Packet) : Near a a := ⟨a.ecn_marked, rfl, id⟩
theorem Near.trans {a b c : Packet} (x : Near a b) (y : Near b c) : Near a c := by
  obtain ⟨e, rfl, h⟩ := x; obtain ⟨f, rfl, i⟩ := y; exact ⟨f, rfl, fun t => h (i t)⟩

/-- An LP keeps what it has in a table that a call for another LP changes. -/
theorem Table.keeps {σ α : Type} {look : σ → Nat → Option α} {g₀ k₀ g k l : σ} (R : Table m look g₀ k₀ g k) (M : Mine n look g₀ l)
    (apart : (home m).val ≠ (home n).val ∨ look k₀ 0 = none ∨ look l 0 = none) : Mine n look g l := fun a h => by
  rcases apart with ne | gone | gone
  · exact (R.other _ (.inl ne.symm)).trans (M a h)
  · exact (R.other _ (.inr gone)).trans (M a h)
  · simp [gone] at h

/-- The call for `m` keeps a packet that `n` has. -/
theorem Moved.keeps {owned w : Prop} {a₀ k₀ a k b : Option Entry} (M : Moved owned a₀ k₀ a k) (H : Held w a₀ b)
    (share : sent b + sent k₀ ≤ sent a₀) (away : owned → ∀ y, b = some y → y.resident.transmitters ≠ 0) : Held w a b := by
  have count := M.count
  rcases b with _ | y
  · exact ⟨nofun, fun h => by obtain ⟨_, _, _, no, _⟩ := H.waits h; cases no⟩
  obtain ⟨x₀, rfl, C⟩ := H.copy y rfl
  simp only [sent, Option.elim_some] at count share
  by_cases mine : owned
  · have busy := away mine y rfl
    rcases M.mine mine x₀ rfl with alone | ⟨x, rfl, near⟩
    · simp only [sent, Option.elim_some] at alone; omega
    · simp only [Option.elim_some] at count
      exact ⟨fun _ h => by cases h; exact ⟨x, rfl, near.trans C.near, by omega, fun z => absurd z busy⟩,
        fun h => by obtain ⟨_, _, _, e, idle, _⟩ := H.waits h; cases e; exact absurd idle busy⟩
  · rcases M.other mine x₀ rfl with ⟨alone, dead⟩ | ⟨x, rfl, d, t, e⟩
    · simp only [sent, Option.elim_some] at alone
      simp [(C.exact (by omega)).2] at dead
    · simp only [Option.elim_some] at count
      exact ⟨fun _ h => by cases h; exact ⟨x, rfl, d ▸ C.near, by omega, fun z => d ▸ e ▸ C.exact z⟩,
        fun h => by obtain ⟨_, _, i, j, idle, time⟩ := H.waits h; cases i; cases j; exact ⟨_, _, rfl, rfl, idle, t.trans time⟩⟩

/-- **A call for another LP keeps the part of `n`.** The call for `m` took the serial state from `g` to
    `g'` and the worker of `m` from `k` to `k'`. `share`: the serial count of the transmissions of a
    packet covers those of `m` and `n` together. `away`: `n` has a packet that the call owns only
    while it transmits it. -/
theorem Twin.keeps (T : Twin m A (g, k) g' k') (P : Part n g l) (free : g.spray = none) (apart : Apart m n)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ p, A p → ∀ y, packets l p = some y → y.resident.transmitters ≠ 0) : Part n g' l := by
  obtain ⟨h, s, b, r⟩ : ((home m).val ≠ (home n).val ∨ seats k.hosts 0 = none ∨ seats l.hosts 0 = none) ∧
      ((home m).val ≠ (home n).val ∨ vec k.switch_states 0 = none ∨ vec l.switch_states 0 = none) ∧
      ((home m).val ≠ (home n).val ∨ slice k.switch_queue_bytes 0 = none ∨ slice l.switch_queue_bytes 0 = none) ∧
      (n.kind = .Switch → (home m).val ≠ (home n).val ∨ m.kind ≠ .Switch) := by
    have one := T.role
    have two := P.role
    replace apart := apart.2
    simp only [Role] at one two
    cases i : m.kind <;> cases j : n.kind <;> simp_all
  exact { P with
    whole := T.whole, store := T.store, sorted := T.sorted
    sprays := (Sprays.calm T.free).mpr ((Sprays.calm free).mp P.sprays)
    selective := P.selective.trans (by rw [T.still.1])
    segments := by
      rw [P.segments, T.still.1]
      refine (T.aside _ fun f mine => ?_).symm
      have ids := apart.1
      unfold owns at mine ⊢
      rw [T.still.1] at mine
      cases w : (g.image.flows.deref.val[(UScalar.cast .Usize f : Usize).val]?) <;> rw [w] at mine <;> simp_all
    finds := T.still.1 ▸ P.finds
    scales := fun host => (congrFun T.scaled _).trans (P.scales host)
    net := P.net.trans T.still.1.symm, mode := P.mode.trans T.still.2.symm
    hosts := T.hosts.keeps P.hosts h, switches := T.switches.keeps P.switches s, bytes := T.bytes.keeps P.bytes b
    orders := fun k q => (T.orders.other _ q ((r k).imp_left Ne.symm)).trans (P.orders k q)
    held := fun p => (T.moved p).keeps (P.held p) (share p) (away p) }

end LocalProof
