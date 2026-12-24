import Proof.Local.Walk
import Proof.Dispatch.HostState
import Proof.Dispatch.Recording
import Proof.Dispatch.TcpLedger
import Proof.Dispatch.Facts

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
open DispatchProof.HostArm (sprays)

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

/-- The number of flow `f` is a table index. It always is on a machine with 64 bits. -/
def fits (f : event.FlowId) : Bool := decide ((UScalar.cast .Usize f : Usize).val = f.val)

/-- Flow `f` starts at host `n`. -/
def owns (net : image.SimulationImage) (n : Node) (f : event.FlowId) : Bool :=
  hosts n && fits f && (net.flows.deref.val[(UScalar.cast .Usize f : Usize).val]?).any fun w => decide (w.source = n.id)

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

/-- The store has tables for Swift: the host has a sender or a receiver of Swift. A worker takes its dispatcher from this. -/
def swifted (l : State) : Bool := match l.hosts with
  | .LocalSwift _ | .TableSwift _ => true
  | _ => false

theorem swifted_tables (l : State) : swifted l = (HostArm.swiftTables l.hosts).isSome := by
  unfold swifted; cases l.hosts <;> rfl

/-! ## Packets -/

/-- The packets that wait at the host of a worker. -/
def waiting (l : State) : List Nat := (seats l.hosts 0).elim [] (·.1.queue.contents.map (·.val))

/-- The packets that wait at the switch of a worker, in all its queues. -/
def lined (s : image.SwitchState) : List Nat := s.queues.val.flatMap fun q => q.queue.contents.map (·.val)
def queued (l : State) : List Nat := (vec l.switch_states 0).elim [] lined

/-- The worker has the packet and does not transmit it. So its copy is exact, also of a packet that this switch marked when it came
    into the queue: both engines set the bit in their entries then. -/
def Idle (l : State) (p : Nat) : Prop := ∃ y, packets l p = some y ∧ y.resident.transmitters = 0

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
    that it owns, or that was terminal and whose transmission ends in this call (`ends`). A packet that the call owns arrived at `n`, and `n` does not transmit it.
    If the packet is `stamped`, then the call may have changed its header in both entries. -/
structure Moved (owned stamped ends : Prop) (a₀ b₀ a b : Option Entry) : Prop where
  count : sent a + sent b₀ = sent a₀ + sent b
  other : ¬owned → ∀ x₀, a₀ = some x₀ → (ends ∧ sent a₀ ≤ sent b₀ ∧ x₀.resident.terminal = true) ∨ ∃ x, a = some x ∧
    (¬stamped → x.descriptor = x₀.descriptor) ∧ x.sourceTime = x₀.sourceTime ∧ x.resident.terminal = x₀.resident.terminal
  mine : owned → ∀ x₀, a₀ = some x₀ → sent a₀ ≤ sent b₀ ∨ ∃ x, a = some x ∧ Near x.descriptor x₀.descriptor
  idle : owned → ∀ y, b = some y → y.resident.transmitters = 0
  /-- The worker loses no other packet than one that it owns or that it transmitted, and does not change it. -/
  stays : ¬owned → ∀ y₀, b₀ = some y₀ → y₀.resident.transmitters = 0 → ∃ y, b = some y ∧ (¬stamped → y.descriptor = y₀.descriptor)
  /-- A packet that the call makes is in both tables, with the same descriptor. -/
  comes : ¬owned → a₀ = none → ∀ x, a = some x → ∃ y, b = some y ∧ y.descriptor = x.descriptor
  /-- The worker got no other copy of a live packet than the one that it had. A copy that it does not transmit now it did not
      transmit before: when it ends its last transmission of a packet of another LP, the copy leaves its table. -/
  was : ¬owned → ∀ x₀, a₀ = some x₀ → x₀.resident.terminal = false → ∀ y, b = some y → ∃ y₀, b₀ = some y₀ ∧ (¬stamped → y.descriptor = y₀.descriptor) ∧
    (y.resident.transmitters = 0 → y₀.resident.transmitters = 0)
  /-- The worker keeps a packet that the call owns until the packet ends. -/
  holds : owned → b₀ ≠ none → ∀ x, a = some x → x.resident.terminal = false → b ≠ none

/-! ## The relations -/

/-- A worker has only the tables of the kind of its LP. -/
def Role (n : Node) (l : State) : Prop := match n.kind with
  | .Host => vec l.switch_states 0 = none ∧ slice l.switch_queue_bytes 0 = none
  | .Switch => seats l.hosts 0 = none

abbrev Sprayer := Option scalar.SprayRuntime
abbrev Path := spray.SprayFlowState × spray.SprayEpochCache

/-- The state that a flow table keeps for flow `f`. -/
def sprayed (s : scalar.SprayFlowStore) (f : event.FlowId) : Result (Option Path) := do
  let (o, _) ← scalar.SprayFlowStore.flow_mut s f
  ok o

/-- The state that the sprayer keeps for flow `f`, and the path choice that it keeps for packet `p`. Without
    spraying there is none. -/
def flowed (x : Sprayer) (f : event.FlowId) : Option (Result (Option Path)) := x.map (sprayed ·.flows f)
def picked (x : Sprayer) (p : Nat) : Option scalar.SprayPacketEntry := x.bind fun r => StoreProof.storeMap choiceOf r.packets p

/-- The two sprayers `x` and `y`, with the packet tables `a` and `b`. Both have the same path choice for a packet that
    the worker has, no choice for a packet that they do not have, and the same state of a flow that starts at `n`. -/
structure Sprays (n : Node) (net : image.SimulationImage) (x y : Sprayer) (a b : Nat → Option Entry) : Prop where
  both : y.isSome = x.isSome
  store : ∀ r, x = some r → StoreProof.StoreInv choiceOf r.packets
  lstore : ∀ r, y = some r → StoreProof.StoreInv choiceOf r.packets
  lack : ∀ p, a p = none → picked x p = none
  same : ∀ p, picked y p = if b p = none then none else picked x p
  flows : ∀ f, owns net n f = true → flowed y f = flowed x f

/-- **The state `l` of a worker is the part of the serial state `g` that belongs to LP `n`.** Without
    HPCC telemetry in flight. -/
structure Part (n : Node) (g l : State) : Prop where
  whole : g.local_node = none
  mine : l.local_node = some n
  net : l.image = g.image
  mode : l.observation_mode = g.observation_mode
  sprays : Sprays n g.image g.spray l.spray (packets g) (packets l)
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
  /-- A worker has each packet that waits at its switch, and does not transmit it. `Held` says the same for a host. -/
  rests : ∀ p ∈ queued l, Idle l p

/-! ## Records -/

/-- Both lists grew by the same rows. -/
def Grew {α : Type} (g₀ l₀ g l : List α) : Prop := ∃ rows, g = g₀ ++ rows ∧ l = l₀ ++ rows

/-- The same record of the same packet. -/
inductive Alike : Record → Record → Prop
  | sourced {p q} : Near p q → Alike (.sourced p) (.sourced q)
  | departed {p q k} : Near p q → Alike (.departed p k) (.departed q k)
  | arrived {p q k d} : Near p q → Alike (.arrived p k d) (.arrived q k d)

/-- What a call does to its records: it writes one, or, if a host starts to send a Swift packet, it gives the recorded copy of
    packet `p` the header `d` with the departure time. -/
inductive Change
  | record (r : Record)
  | stamp (p : event.PayloadId) (d : Packet)

/-- The recorded packet `p` becomes `d`, and keeps its congestion bit. -/
def restamped (kept : event.PayloadId → Option Packet) (p : event.PayloadId) (d : Packet) (i : event.PayloadId) : Option Packet :=
  if i = p then (kept i).map fun r => { d with ecn_marked := d.ecn_marked || r.ecn_marked } else kept i

inductive Change.Does : Change → QueueRecord.Records Unit → QueueRecord.Records Unit → Prop
  | record {e r s} (one : e.Writes r s) : Change.Does (.record e) r s
  | stamp {r p d} : Change.Does (.stamp p d) r (if r.full then { r with retained := restamped r.retained p d } else r)

inductive Changes : List Change → QueueRecord.Records Unit → QueueRecord.Records Unit → Prop
  | nil (r) : Changes [] r r
  | cons {e es r s t} (one : e.Does r s) (more : Changes es s t) : Changes (e :: es) r t

theorem Changes.trans {es fs r s t} (a : Changes es r s) (b : Changes fs s t) : Changes (es ++ fs) r t := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one (ih b)

/-- The call that took `x` to `y` did exactly `es` to the records, in this order. -/
def Changed (es : List Change) (x y : State) : Prop := Changes es (Completion.ledger x) (Completion.ledger y)

theorem Changed.refl (x : State) : Changed [] x x := .nil _
theorem Changed.trans {es fs : List Change} {x y z : State} (a : Changed es x y) (b : Changed fs y z) : Changed (es ++ fs) x z := Changes.trans a b
/-- The same changes, seen from states with the same records. -/
theorem Changed.frame {es : List Change} {x x' y y' : State} (h : Changed es x y) (before : Completion.ledger x = Completion.ledger x')
    (after : Completion.ledger y' = Completion.ledger y) : Changed es x' y' := by
  unfold Changed; rw [← before, after]; exact h

/-- The packet that a change is about. -/
def Change.packet : Change → Nat
  | .record (.sourced p) | .record (.departed p _) | .record (.arrived p _ _) => p.id.val
  | .stamp p _ => p.val

/-- The same change. -/
inductive Same : Change → Change → Prop
  | record {r r'} : Alike r r' → Same (.record r) (.record r')
  | stamp {p d} : Same (.stamp p d) (.stamp p d)

/-- The worker has or had packet `q`: the call owns it, or it was in the table of the worker when the call began, or it is there now. -/
def Known (A : Nat → Prop) (o : State × State) (l : State) (q : Nat) : Prop := A q ∨ packets o.2 q ≠ none ∨ packets l q ≠ none

/-- Both engines wrote the same records since `o`: totals, rows and observed packets. They are about packets of this worker. -/
def Books (A : Nat → Prop) (o : State × State) (g l : State) : Prop :=
  ∃ es fs, List.Forall₂ Same es fs ∧ Changed es o.1 g ∧ Changed fs o.2 l ∧ ∀ f ∈ fs, Known A o l f.packet

/-- The packets that a call owns: the one that arrives, or that starts here. -/
structure Owned where
  has : Nat → Prop
  /-- The packets that start here and were not sent before. -/
  first : Nat → Prop := fun _ => False
  /-- The packet that goes into service at a switch, until it leaves the queue. The call counts its transmission before. -/
  busy : Nat → Prop := fun _ => False
  /-- The packet that starts to leave a host in a run with Swift. The host writes the departure time into its header. -/
  stamped : Nat → Prop := fun _ => False
  /-- The packet whose transmission ends in this call. No other packet leaves the serial table, but for those that the call owns. -/
  ends : Nat → Prop := fun _ => False
instance : CoeFun Owned fun _ => Nat → Prop := ⟨Owned.has⟩
instance : Coe Owned (Nat → Prop) := ⟨Owned.has⟩

/-- The call puts `p` into service. -/
@[reducible] def Owned.serves (A : Owned) (p : Nat) : Owned := ⟨A.has, A.first, fun q => q = p ∨ A.busy q, A.stamped, A.ends⟩

/-- The call owns no packet, the packet `p` that arrived, or the packets that start here. Or it owns none, and the transmission of `p` ends. -/
def nothing : Owned := { has := fun _ => False }
def Owned.finishes (p : event.PayloadId) : Owned := { has := fun _ => False, ends := fun q => q = p.val }
def arrival (p : event.PayloadId) : Owned := { has := fun q => q = p.val }
def starting (own : Nat → Prop) : Owned := { has := own, first := own }

/-- The packet needs a path choice: it is a data packet of a sprayed flow. Then the sprayer has one. -/
def Decided (net : image.SimulationImage) (x : Sprayer) (p : Nat) (d : Packet) : Prop := sprays net d = true → picked x p ≠ none

/-- The packet was in the table before the call, but then `n` alone had it. So it may have left, and its id may have come back. -/
def Alone (owned : Prop) (a₀ b₀ : Option Entry) : Prop := sent a₀ ≤ sent b₀ ∧ (owned ∨ ∃ x, a₀ = some x ∧ x.resident.terminal = true)

/-- The packets whose path a call may read: all at a switch, and at a host those that waited when the call began. -/
abbrev Read (n : Node) (A : Nat → Prop) (o : State × State) (p : Nat) : Prop :=
  n.kind = .Switch ∨ ¬A p ∧ p ∈ waiting o.2 ∧ ∃ y, packets o.2 p = some y ∧ y.resident.transmitters = 0

/-- Each packet whose path the call may read has its choice when the call begins. -/
def Ready (n : Node) (A : Nat → Prop) (o : State × State) : Prop :=
  ∀ p y, packets o.2 p = some y → Read n A o p → Decided o.1.image o.1.spray p y.descriptor

/-- What a call for `n` did to the sprayer `x`, which was `o.1.spray`. A packet that was there keeps its choice, if it is still there.
    Only a packet that starts here may get one. The flows of the other hosts stay. -/
structure Steered (n : Node) (A : Owned) (o : State × State) (x : Sprayer) (a b : Nat → Option Entry) : Prop where
  on : x.isSome = o.1.spray.isSome
  kept : ∀ p x₀, packets o.1 p = some x₀ → Alone (A p) (packets o.1 p) (packets o.2 p) ∨ picked x p = picked o.1.spray p ∨ A.first p
  others : ∀ f, fits f = true → owns o.1.image n f = false → flowed x f = flowed o.1.spray f
  ready : Ready n A o → ∀ p y, b p = some y → Read n A o p → Decided o.1.image x p y.descriptor

/-- **The two states during a call for `n`** that began in `o`. -/
structure Twin (n : Node) (A : Owned) (o : State × State) (g l : State) : Prop where
  whole : g.local_node = none
  mine : l.local_node = some n
  net : l.image = g.image
  mode : l.observation_mode = g.observation_mode
  sprays : Sprays n g.image g.spray l.spray (packets g) (packets l)
  steered : Steered n A o g.spray (packets g) (packets l)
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
  moved : ∀ p, Moved (A p) (A.stamped p) (A.ends p) (packets o.1 p) (packets o.2 p) (packets g p) (packets l p)
  segments : l.tcp_sent_segments = TcpLedger.slice (owns g.image n) g.tcp_sent_segments
  sorted : TcpLedger.Ordered g.tcp_sent_segments.entries
  /-- The segments of the other flows stay. -/
  aside : ∀ keep : event.FlowId → Bool, (∀ f, owns g.image n f = true → keep f = false) →
    TcpLedger.slice keep g.tcp_sent_segments = TcpLedger.slice keep o.1.tcp_sent_segments
  finds : Finds g.image n l.hosts
  level : Level l.hosts
  scales : n.kind = .Host → swifts g.hosts (home n).val = swifts l.hosts 0
  /-- No call changes the delay tables and the places of the Swift pairs. -/
  tables : HostArm.swiftTables g.hosts = HostArm.swiftTables o.1.hosts ∧ HostArm.swiftTables l.hosts = HostArm.swiftTables o.2.hosts
  rests : ∀ p ∈ queued l, A.busy p ∨ Idle l p
  timers : Grew o.1.superseded_timers.val o.2.superseded_timers.val g.superseded_timers.val l.superseded_timers.val
  books : Books A o g l

theorem Twin.scaled {n : Node} {A : Owned} {o : State × State} {g l : State} (T : Twin n A o g l) : swifts g.hosts = swifts o.1.hosts := by
  unfold swifts; rw [T.tables.1]

/-- **No call changes whether a worker has the store of a host with Swift.** -/
theorem Twin.same_form {n : Node} {A : Owned} {o : State × State} {g l : State} (T : Twin n A o g l) : swifted l = swifted o.2 := by
  rw [swifted_tables, swifted_tables, T.tables.2]

/-- What two related states share, as definitional equations. -/
@[shape] theorem Twin.shape {n : Node} {A : Owned} {o : State × State} {g l : State} (T : Twin n A o g l) :
    ∃ g' l' : State, g = { g' with local_node := none } ∧
      l = { l' with local_node := some n, image := g'.image, observation_mode := g'.observation_mode } := by
  refine ⟨g, l, ?_, ?_⟩
  · rw [← T.whole]
  · rw [← T.mine, ← T.net, ← T.mode]

/-- A copy of a packet has the same fields, but for the congestion bit. -/
@[shape] theorem Near.shape {a b : Packet} (h : Near a b) : ∃ e, b = { a with ecn_marked := e } := h.imp fun _ h => h.1

variable {m n : Node} {A : Owned} {o : State × State} {g k g' k' l : State}

theorem Mine.table {σ α : Type} {look : σ → Nat → Option α} {g l : σ} (M : Mine n look g l) : Table n look g l g l :=
  ⟨M, fun _ _ => rfl, Iff.rfl⟩
theorem Grew.refl {α : Type} {g l : List α} : Grew g l g l := ⟨[], by simp, by simp⟩

/-- A call begins. -/
theorem Part.twin (P : Part n g l) (A : Owned) (fresh : ∀ p, A p → ∀ y, packets l p = some y → y.resident.transmitters = 0) : Twin n A (g, l) g l :=
  { P with
    steered := ⟨rfl, fun _ _ _ => .inr (.inl rfl), fun _ _ _ => rfl, id⟩
    still := ⟨rfl, rfl⟩, aside := fun _ _ => rfl, tables := ⟨rfl, rfl⟩, hosts := P.hosts.table, switches := P.switches.table, bytes := P.bytes.table
    orders := ⟨P.orders, fun _ _ _ => rfl⟩
    rests := fun p mem => .inr (P.rests p mem)
    moved := fun p => ⟨rfl, fun _ x h => .inr ⟨x, h, fun _ => rfl, rfl, rfl⟩, fun _ x h => .inr ⟨x, h, _, rfl, id⟩, fresh p, fun _ y h _ => ⟨y, h, fun _ => rfl⟩,
      fun _ none' x h => (by cases none'.symm.trans h), fun _ _ _ _ y h => ⟨y, h, fun _ => rfl, id⟩, fun _ has _ _ _ => has⟩
    timers := .refl
    books := ⟨[], [], .nil, .nil _, .nil _, nofun⟩ }

/-- A call ends, and the state of the worker is still the part of the serial state. -/
theorem Twin.part (T : Twin n A o g l) (over : ∀ p, ¬A.busy p := by exact fun _ => id) : Part n g l :=
  { T with
    rests := fun p mem => (T.rests p mem).resolve_left (over p)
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
theorem Moved.keeps {owned stamped ends w : Prop} {a₀ k₀ a k b : Option Entry} (M : Moved owned stamped ends a₀ k₀ a k) (H : Held w a₀ b)
    (share : sent b + sent k₀ ≤ sent a₀) (away : owned → ∀ y, b = some y → y.resident.transmitters ≠ 0) (alone : stamped → b = none) : Held w a b := by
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
  · rcases M.other mine x₀ rfl with ⟨_, alone, dead⟩ | ⟨x, rfl, d, t, e⟩
    · simp only [sent, Option.elim_some] at alone
      simp [(C.exact (by omega)).2] at dead
    · replace d := d fun s => nomatch alone s
      simp only [Option.elim_some] at count
      exact ⟨fun _ h => by cases h; exact ⟨x, rfl, d ▸ C.near, by omega, fun z => d ▸ e ▸ C.exact z⟩,
        fun h => by obtain ⟨_, _, i, j, idle, time⟩ := H.waits h; cases i; cases j; exact ⟨_, _, rfl, rfl, idle, t.trans time⟩⟩

theorem owns_fits {net f} (own : owns net n f = true) : fits f = true := by
  unfold owns at own; simp only [Bool.and_eq_true] at own; exact own.1.2

/-- **A call for another LP keeps the part of `n`.** The call for `m` took the serial state from `g` to
    `g'` and the worker of `m` from `k` to `k'`. `share`: the serial count of the transmissions of a
    packet covers those of `m` and `n` together. `away`: `n` has a packet that the call owns only
    while it transmits it. `alone`: `n` does not have a packet whose header the call changes. -/
theorem Twin.keeps (T : Twin m A (g, k) g' k') (P : Part n g l) (apart : Apart m n)
    (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ p, A p → ∀ y, packets l p = some y → y.resident.transmitters ≠ 0) (own : ∀ p, A.first p → packets l p = none)
    (alone : ∀ p, A.stamped p → packets l p = none := by exact fun _ h => h.elim) : Part n g' l := by
  have foreign : ∀ f, owns g.image n f = true → owns g.image m f = false := fun f mine => by
    have ids := apart.1
    unfold owns at mine ⊢
    cases w : (g.image.flows.deref.val[(UScalar.cast .Usize f : Usize).val]?) <;> rw [w] at mine <;> simp_all
  have held := fun p => (T.moved p).keeps (P.held p) (share p) (away p) (alone p)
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
    sprays := { T.sprays with
      both := P.sprays.both.trans T.steered.on.symm, lstore := P.sprays.lstore
      flows := fun f mine => (P.sprays.flows f (T.still.1 ▸ mine)).trans (T.steered.others f (owns_fits mine) (foreign f (T.still.1 ▸ mine))).symm
      same := fun p => by
        rw [P.sprays.same p]
        split
        · rfl
        rename_i here
        obtain ⟨y, here⟩ := Option.ne_none_iff_exists'.mp here
        obtain ⟨x, was, C⟩ := (P.held p).copy y here
        rcases T.steered.kept p x was with ⟨alone, dead⟩ | stays | first
        · exfalso
          have share := share p
          rw [here] at share
          simp only [sent, Option.elim_some] at share alone
          have idle : y.resident.transmitters = 0 := by omega
          rcases dead with owned | ⟨_, eq, dead⟩
          · exact away p owned y here idle
          · cases was.symm.trans eq; simp [(C.exact idle).2] at dead
        · exact stays.symm
        · cases here.symm.trans (own p first) }
    selective := P.selective.trans (by rw [T.still.1])
    segments := by
      rw [P.segments, T.still.1]
      exact (T.aside _ fun f mine => by
        cases other : owns g.image n f
        · rfl
        · rw [T.still.1] at mine; exact absurd (foreign f other) (by simp [mine])).symm
    finds := T.still.1 ▸ P.finds
    scales := fun host => (congrFun T.scaled _).trans (P.scales host)
    net := P.net.trans T.still.1.symm, mode := P.mode.trans T.still.2.symm
    hosts := T.hosts.keeps P.hosts h, switches := T.switches.keeps P.switches s, bytes := T.bytes.keeps P.bytes b
    orders := fun k q => (T.orders.other _ q ((r k).imp_left Ne.symm)).trans (P.orders k q)
    held }

end LocalProof
