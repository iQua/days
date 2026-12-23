import Proof.Local.Walk
import Proof.Dispatch.HostState
import Proof.Dispatch.Recording

/-! # The part of the serial state that belongs to one LP

The serial engine keeps every LP in one state, `g`. A worker of the multicore engine keeps LP `n`
alone, in a state `l` with `local_node = some n` and the LP's own tables at slot 0. `Part n g l`
says that `l` is the part of `g` that belongs to `n`. It leaves these fields free: the records and
their totals, the probes, `has_selective_roce` and the ledgers of sent TCP segments (each of a
worker's own), and every packet that `n` does not hold.

`Twin n A o g l` holds during a call for `n` that began in the pair of states `o`: `Part`, and what
the call did since then. Both states have grown by the same records, and the rest of `g` is as it was.
The call owns the packets in `A`: the one that arrives. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)

abbrev State := scalar.TransitionState
abbrev Node := image.NodeDescriptor
abbrev Packet := image.PacketDescriptor
abbrev Entry := StoreSpec.Entry Packet
abbrev Record := DispatchProof.Ledger.Entry

/-- The slot of LP `n` in the serial state. -/
abbrev home (n : Node) : Usize := UScalar.cast .Usize n.state_slot

/-! ## Tables with one entry for each LP -/

section tables
variable {α : Type} (n : Node)

/-- What `n` has in a table: whatever `l` has at slot 0, `g` has at the home of `n`. -/
def Mine (g l : Nat → Option α) : Prop := ∀ a, l 0 = some a → g (home n).val = some a

/-- A call for `n` leaves the entries of the other LPs alone, and all of a table in which `n` has none. -/
structure Rest (g₀ l₀ g l : Nat → Option α) : Prop where
  other : ∀ i, i ≠ (home n).val ∨ l₀ 0 = none → g i = g₀ i
  absent : l₀ 0 = none → l 0 = none

end tables

def hosts (x : State) (i : Nat) : Option (image.HostState × stage_index.HostStageSlot) :=
  ((HostArm.states x.hosts)[i]?).bind fun s => ((HostArm.indices x.hosts)[i]?).map (s, ·)
abbrev switches (x : State) (i : Nat) : Option image.SwitchState := x.switch_states.val[i]?
abbrev bytes (x : State) (i : Nat) : Option (alloc.vec.Vec U64) := x.switch_queue_bytes.val[i]?
abbrev Order := scalar.pfc.order.PfcClassOrder (alloc.collections.vec_deque.VecDeque U64 alloc.alloc.Global)
/-- The class orders of the queues of a switch. The table has no entry for a queue that was never paused. -/
def orders (x : State) (i : Nat) : Option (Nat → Option Order) := (switches x i).map fun _ q =>
  x.switch_pfc_orders.bind fun t => (t.entries.find? fun e => e.1.1.val = i ∧ e.1.2.val = q).map (·.2)

/-! ## Packets -/

/-- The packets that wait at the host of a worker. -/
def waiting (l : State) : List Nat := (hosts l 0).elim [] (·.1.queue.contents.map (·.val))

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

/-- The serial entry `a` and the worker's entry `b` of one packet, which waits at the host if `w`. A
    waiting packet is not being transmitted, and both engines know the same source time. -/
structure Held (w : Prop) (a b : Option Entry) : Prop where
  copy : ∀ y, b = some y → ∃ x, a = some x ∧ Copy x y
  waits : w → ∀ x y, a = some x → b = some y → y.resident.transmitters = 0 ∧ x.sourceTime = y.sourceTime

/-- What a call for `n` did to one packet: `a₀`, `b₀` before, `a`, `b` now. Its count changes by the
    transmissions of `n` alone. If the call does not own the packet, the rest of the serial entry stays,
    or the packet was terminal and left with its last transmission. -/
structure Moved (owned : Prop) (a₀ b₀ a b : Option Entry) : Prop where
  count : sent a + sent b₀ = sent a₀ + sent b
  other : ¬owned → ∀ x₀, a₀ = some x₀ → (a = none ∧ x₀.resident.terminal = true) ∨ ∃ x, a = some x ∧
    x.descriptor = x₀.descriptor ∧ x.sourceTime = x₀.sourceTime ∧ x.resident.terminal = x₀.resident.terminal
  mine : owned → ∀ x₀, a₀ = some x₀ → a = none ∨ ∃ x, a = some x ∧ Near x.descriptor x₀.descriptor

/-! ## The relations -/

/-- **The state `l` of a worker is the part of the serial state `g` that belongs to LP `n`.** Without
    spraying and without HPCC telemetry in flight. -/
structure Part (n : Node) (g l : State) : Prop where
  whole : g.local_node = none
  mine : l.local_node = some n
  net : l.image = g.image
  mode : l.observation_mode = g.observation_mode
  free : g.spray = none
  bare : l.spray = none
  hosts : Mine n (hosts g) (hosts l)
  switches : Mine n (switches g) (switches l)
  bytes : Mine n (bytes g) (bytes l)
  orders : Mine n (orders g) (orders l)
  store : StoreProof.StoreInv StoreProof.payloadOf g.packets
  lstore : StoreProof.StoreInv StoreProof.payloadOf l.packets
  held : ∀ p, Held (p ∈ waiting l) (packets g p) (packets l p)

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
structure Twin (n : Node) (A : Nat → Prop) (o : State × State) (g l : State) : Prop extends Part n g l where
  still : g.image = o.1.image ∧ g.observation_mode = o.1.observation_mode
  otherHosts : Rest n (LocalProof.hosts o.1) (LocalProof.hosts o.2) (LocalProof.hosts g) (LocalProof.hosts l)
  otherSwitches : Rest n (LocalProof.switches o.1) (LocalProof.switches o.2) (LocalProof.switches g) (LocalProof.switches l)
  otherBytes : Rest n (LocalProof.bytes o.1) (LocalProof.bytes o.2) (LocalProof.bytes g) (LocalProof.bytes l)
  otherOrders : Rest n (LocalProof.orders o.1) (LocalProof.orders o.2) (LocalProof.orders g) (LocalProof.orders l)
  moved : ∀ p, Moved (A p) (packets o.1 p) (packets o.2 p) (packets g p) (packets l p)
  timers : Grew o.1.superseded_timers.val o.2.superseded_timers.val g.superseded_timers.val l.superseded_timers.val
  books : Books o g l

/-- What two related states share, as definitional equations. -/
@[shape] theorem Twin.shape {n : Node} {A : Nat → Prop} {o : State × State} {g l : State} (T : Twin n A o g l) :
    ∃ g' l' : State, g = { g' with local_node := none, spray := none } ∧
      l = { l' with local_node := some n, spray := none, image := g'.image, observation_mode := g'.observation_mode } := by
  obtain ⟨⟨whole, mine, net, mode, free, bare, _⟩, _⟩ := T
  refine ⟨g, l, ?_, ?_⟩
  · rw [← whole, ← free]
  · rw [← mine, ← bare, ← net, ← mode]

variable {m n : Node} {A : Nat → Prop} {o : State × State} {g k g' k' l : State}

theorem Rest.refl {α : Type} {n : Node} {g l : Nat → Option α} : Rest n g l g l := ⟨fun _ _ => rfl, id⟩
theorem Grew.refl {α : Type} {g l : List α} : Grew g l g l := ⟨[], by simp, by simp⟩

/-- A call begins. -/
theorem Part.twin (P : Part n g l) (A : Nat → Prop) : Twin n A (g, l) g l where
  toPart := P
  still := ⟨rfl, rfl⟩
  otherHosts := .refl
  otherSwitches := .refl
  otherBytes := .refl
  otherOrders := .refl
  moved _ := ⟨rfl, fun _ x h => .inr ⟨x, h, rfl, rfl, rfl⟩, fun _ x h => .inr ⟨x, h, _, rfl, id⟩⟩
  timers := .refl
  books := ⟨[], [], .nil, .refl _, .refl _⟩

/-! ## A call for another LP -/

/-- A worker has only the tables of its LP's kind. -/
def Role (n : Node) (l : State) : Prop := match n.kind with
  | .Host => switches l 0 = none ∧ bytes l 0 = none
  | .Switch => hosts l 0 = none

/-- Two LPs differ in kind or in slot. -/
def Apart (m n : Node) : Prop := m.kind = n.kind → (home m).val ≠ (home n).val

theorem Near.trans {a b c : Packet} (x : Near a b) (y : Near b c) : Near a c := by
  obtain ⟨e, rfl, h⟩ := x; obtain ⟨f, rfl, i⟩ := y; exact ⟨f, rfl, fun t => h (i t)⟩

/-- An LP keeps what it has in a table that a call for another LP changes. -/
theorem Rest.keeps {α : Type} {g₀ k₀ g k l : Nat → Option α} (R : Rest m g₀ k₀ g k) (M : Mine n g₀ l)
    (apart : (home m).val ≠ (home n).val ∨ k₀ 0 = none ∨ l 0 = none) : Mine n g l := fun a h => by
  rcases apart with ne | gone | gone
  · exact (R.other _ (.inl ne.symm)).trans (M a h)
  · exact (R.other _ (.inr gone)).trans (M a h)
  · simp [gone] at h

/-- The call for `m` keeps a packet that `n` has. -/
theorem Moved.keeps {owned w : Prop} {a₀ k₀ a k b : Option Entry} (M : Moved owned a₀ k₀ a k) (H : Held w a₀ b)
    (share : sent b + sent k₀ ≤ sent a₀) (away : owned → ∀ y, b = some y → y.resident.transmitters ≠ 0) : Held w a b := by
  have count := M.count
  rcases b with _ | y
  · exact ⟨nofun, fun _ _ _ _ h => nomatch h⟩
  obtain ⟨x₀, rfl, C⟩ := H.copy y rfl
  simp only [sent, Option.elim_some] at count share
  by_cases mine : owned
  · have busy := away mine y rfl
    rcases M.mine mine x₀ rfl with rfl | ⟨x, rfl, near⟩
    · simp only [Option.elim_none] at count; omega
    · simp only [Option.elim_some] at count
      exact ⟨fun _ h => by cases h; exact ⟨x, rfl, near.trans C.near, by omega, fun z => absurd z busy⟩,
        fun h _ _ _ e => by cases e; exact absurd (H.waits h _ _ rfl rfl).1 busy⟩
  · rcases M.other mine x₀ rfl with ⟨rfl, dead⟩ | ⟨x, rfl, d, t, e⟩
    · simp only [Option.elim_none] at count
      simp [(C.exact (by omega)).2] at dead
    · simp only [Option.elim_some] at count
      exact ⟨fun _ h => by cases h; exact ⟨x, rfl, d ▸ C.near, by omega, fun z => d ▸ e ▸ C.exact z⟩,
        fun h _ _ i j => by cases i; cases j; exact t ▸ H.waits h _ _ rfl rfl⟩

/-- **A call for another LP keeps the part of `n`.** The call for `m` took the serial state from `g` to
    `g'` and the worker of `m` from `k` to `k'`. `share`: the serial count of the transmissions of a
    packet covers those of `m` and `n` together. `away`: `n` has a packet that the call owns only
    while it transmits it. -/
theorem Twin.keeps (T : Twin m A (g, k) g' k') (P : Part n g l) (apart : Apart m n) (role : Role m k) (role' : Role n l)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ p, A p → ∀ y, packets l p = some y → y.resident.transmitters ≠ 0) : Part n g' l := by
  obtain ⟨h, s, b, r⟩ : ((home m).val ≠ (home n).val ∨ hosts k 0 = none ∨ hosts l 0 = none) ∧
      ((home m).val ≠ (home n).val ∨ switches k 0 = none ∨ switches l 0 = none) ∧
      ((home m).val ≠ (home n).val ∨ bytes k 0 = none ∨ bytes l 0 = none) ∧
      ((home m).val ≠ (home n).val ∨ orders k 0 = none ∨ orders l 0 = none) := by
    simp only [Apart, Role] at apart role role'
    cases i : m.kind <;> cases j : n.kind <;> simp_all [orders]
  exact {
    whole := T.whole, mine := P.mine, free := T.free, bare := P.bare, lstore := P.lstore, store := T.store
    net := P.net.trans T.still.1.symm, mode := P.mode.trans T.still.2.symm
    hosts := T.otherHosts.keeps P.hosts h, switches := T.otherSwitches.keeps P.switches s
    bytes := T.otherBytes.keeps P.bytes b, orders := T.otherOrders.keeps P.orders r
    held := fun p => (T.moved p).keeps (P.held p) (share p) (away p) }

end LocalProof
