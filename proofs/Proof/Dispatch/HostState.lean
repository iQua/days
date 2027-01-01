import Proof.Dispatch.SwitchState

/-! # The production storage of the hosts

`hosts` decodes the extracted `HostStore` for the parameter `hosts` of
`SwitchState.storage`. Every host arm reads its row from here. `Entered` says
what `HostStore::entry_mut` lends and what its write-back stores. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

abbrev Ledger := alloc.collections.btree.map.BTreeMap event.FlowId
  (alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global)
  alloc.alloc.Global

/-- The HPCC records that a host keeps. -/
def recordsOf : Option image.HostPfcState → List hpcc.HpccPacketInt
  | some ⟨_, _, some (.Hpcc hpcc), _⟩ => hpcc.live_int.val
  | some ⟨_, _, some (.CreditHpcc _ hpcc), _⟩ => hpcc.live_int.val
  | _ => []

/-- The link control of a host without its records. -/
def unrecorded : Option image.HostPfcState → Option image.HostPfcState
  | some ⟨a, b, some (.Hpcc hpcc), next⟩ => some ⟨a, b, some (.Hpcc { hpcc with live_int := alloc.vec.Vec.new _ }), next⟩
  | some ⟨a, b, some (.CreditHpcc credit hpcc), next⟩ =>
    some ⟨a, b, some (.CreditHpcc credit { hpcc with live_int := alloc.vec.Vec.new _ }), next⟩
  | control => control

/-- The receive slice is present in both host layouts. -/
def tcpRows : image.TcpReceivers → Slice image.TcpReceiverState
  | .Plain rows => rows
  | .WithSack table => table.rows

def optionsOf : image.TcpReceivers → ReplyTable
  | .Plain _ => ⟨[]⟩
  | .WithSack table => table.live

/-- The SACK endpoint tables belong to the host. Live replies are in transit or queued. -/
def withoutOptions : image.TcpReceivers → image.TcpReceivers
  | .Plain rows => .Plain rows
  | .WithSack table => .WithSack { table with live := ⟨[]⟩ }

@[simp] theorem tcpRows_withoutOptions (table : image.TcpReceivers) :
    tcpRows (withoutOptions table) = tcpRows table := by cases table <;> rfl

@[simp] theorem withoutOptions_twice (table : image.TcpReceivers) :
    withoutOptions (withoutOptions table) = withoutOptions table := by cases table <;> rfl

def bitmapsOf : Option image.SwiftHostReceivers → ReplyTable
  | some ⟨_, some ends⟩ => ends.live
  | _ => ⟨[]⟩

/-- Retain the Swift rows and both Falcon endpoint maps. Only the live
reply table can be written by a distant LP. -/
def withoutBitmaps : Option image.SwiftHostReceivers → Option image.SwiftHostReceivers
  | some ⟨rows, some ends⟩ => some ⟨rows, some { ends with live := ⟨[]⟩ }⟩
  | other => other

@[simp] theorem withoutBitmaps_twice (t : Option image.SwiftHostReceivers) :
    withoutBitmaps (withoutBitmaps t) = withoutBitmaps t := by
  rcases t with _ | ⟨_, _ | _⟩ <;> rfl

@[simp] theorem withoutBitmaps_isSome (t : Option image.SwiftHostReceivers) :
    (withoutBitmaps t).isSome = t.isSome := by rcases t with _ | ⟨_, _ | _⟩ <;> rfl

/-- A host without its packets, their records, its counted departures and its
    event cursor. -/
def erase (s : image.HostState) : image.HostState :=
  { s with queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false
           departed_packets := 0#u64, next_origin_seq := 0#u64, pfc := unrecorded s.pfc
           tcp_receivers := withoutOptions s.tcp_receivers
           swift_receivers := withoutBitmaps s.swift_receivers }

/-- Everything of a host that no `Row` field names. -/
structure Kept where
  state : image.HostState
  index : Option stage_index.HostStageSlot
  /-- The sent segments of the flows that start here. The run keeps all flows
      in one table. -/
  segments : List (event.FlowId × alloc.collections.btree.map.BTreeMap U64
    image.PacketDescriptor alloc.alloc.Global)
  /-- The image, which never changes. -/
  net : image.SimulationImage
  /-- The HPCC records of the queued packets. -/
  records : Nat → Option Hops
  /-- SACK blocks of queued acknowledgments. -/
  options : Nat → Option image.SackReply
  /-- The bitmaps of queued extended acknowledgments. -/
  bitmaps : Nat → Option image.SackReply

/-- The next sequence that this host uses for a packet id. -/
def Kept.payloads (k : Kept) : Nat := k.state.next_payload_seq.val

/-- `Inv` reads the counter of a host's packet ids here. -/
def payloads (st : RoleState (family (Role Kept)) .host) : Nat := st.privateState.rest.payloads

/-- One host LP. -/
def row (sentBits : SentBits) (indices : List stage_index.HostStageSlot) (ledger : Ledger) (net : image.SimulationImage)
    (slot : Nat) (s : image.HostState) : Row Kept where
  ports := [{ queue := s.queue.contents.map (·.val)
              busy := s.in_service.map (·.val)
              sent := (s.in_service.map (·.val)).any (sentBits .host slot)
              wake := s.tx_ready_pending }]
  departed := s.departed_packets.val
  cursor := s.next_origin_seq.val
  rest := ⟨erase s, indices[slot]?,
    ledger.entries.filter fun e => s.generators.val.any fun g => g.flow = e.1, net,
    shown (s.queue.contents.map (·.val)) (recordsOf s.pfc),
    visible (s.queue.contents.map (·.val)) (optionsOf s.tcp_receivers),
    visible (s.queue.contents.map (·.val)) (bitmapsOf s.swift_receivers)⟩

/-- The host states of either shape of the store, by state slot. -/
def states : scalar.HostStore → List image.HostState
  | .Empty => []
  | .Local e => [e.state]
  | .Table t => t.states.val
  | .LocalSwift s => [s.entry.state]
  | .TableSwift s => s.tables.states.val

def indices : scalar.HostStore → List stage_index.HostStageSlot
  | .Empty => []
  | .Local e => [e.index]
  | .Table t => t.indices.val
  | .LocalSwift s => [s.entry.index]
  | .TableSwift s => s.tables.indices.val

/-- The Swift table of a store, with one entry for each host: the delay table of each pair. -/
def swiftTables : scalar.HostStore → Option (List (alloc.vec.Vec (Option swift.SwiftScaleTable)))
  | .TableSwift s => some s.swift_tables.val
  | .LocalSwift s => some [s.tables]
  | _ => none

/-- The form of the store, which no call changes: whether the hosts are in a table, and the
    Swift tables. -/
abbrev Form := Bool × Option (List (alloc.vec.Vec (Option swift.SwiftScaleTable)))

def tabled (store : scalar.HostStore) : Form :=
  (match store with | .Table _ | .TableSwift _ => true | _ => false, swiftTables store)

/-- The image has no sender and no receiver that uses Swift. -/
def Swiftless (net : image.SimulationImage) : Prop :=
  ∀ s ∈ net.host_states.val, s.swift_receivers = none ∧ ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w

/-- What no call changes in the store: the stage indices and its form. -/
def layout (store : scalar.HostStore) : List stage_index.HostStageSlot × Form := (indices store, tabled store)

theorem layout_indices {a b : scalar.HostStore} (same : layout a = layout b) : indices a = indices b :=
  congrArg Prod.fst same

/-- The stage indices after a call at host `slot`. With `none` they stay. With `some i` the
    host has the index `i`. -/
abbrev reindexed (store : scalar.HostStore) (slot : Nat) : Option stage_index.HostStageSlot → List stage_index.HostStageSlot
  | none => indices store
  | some i => (indices store).set slot i

/-- The new index of one host. A slot without an index gets none. -/
abbrev reindex (old : Option stage_index.HostStageSlot) : Option stage_index.HostStageSlot → Option stage_index.HostStageSlot
  | none => old
  | some i => old.map fun _ => i

/-- The layout after a call at host `slot`. The form of the store stays. -/
abbrev relaid (store : scalar.HostStore) (slot : Nat) (mark : Option stage_index.HostStageSlot) :
    List stage_index.HostStageSlot × Form := (reindexed store slot mark, tabled store)

theorem reindexed_at (store : scalar.HostStore) (slot : Nat) (mark : Option stage_index.HostStageSlot) :
    (reindexed store slot mark)[slot]? = reindex (indices store)[slot]? mark := by
  cases mark with
  | none => rfl
  | some i => simp [reindexed, reindex, List.getElem?_set_self']; rfl

theorem reindexed_other (store : scalar.HostStore) {slot other : Nat} (ne : slot ≠ other)
    (mark : Option stage_index.HostStageSlot) : (reindexed store slot mark)[other]? = (indices store)[other]? := by
  cases mark with
  | none => rfl
  | some i => exact List.getElem?_set_ne ne

/-- The table of a host's index that finds the senders. -/
abbrev tableAt (l : List stage_index.HostStageSlot) (slot : Nat) : Option stage_index.KeyedList :=
  l[slot]?.map fun i => i.index.generators_by_flow

/-- The parts of the state that only the TCP arms write, or that no arm writes. -/
structure Calm (x y : Rust) : Prop where
  flag : y.has_selective_roce = x.has_selective_roce
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  form : tabled y.hosts = tabled x.hosts

/-- **The host rows of the run.** -/
def hosts (sentBits : SentBits) (x : Rust) : List (Row Kept) :=
  (states x.hosts).mapIdx (row sentBits (indices x.hosts) x.tcp_sent_segments x.image)

/-- The storage of a run, with these host rows. -/
scoped notation "hostStorage " bits:max => storage bits (hosts bits)

/-- The host rows read three fields of the run only. -/
theorem hosts_agree {sentBits : SentBits} (x y : Rust) (h : x.hosts = y.hosts)
    (l : x.tcp_sent_segments = y.tcp_sent_segments) (n : x.image = y.image) :
    hosts sentBits x = hosts sentBits y := by simp only [hosts, h, l, n]

/-- One borrow of a host: what it lends, and what storing `s` and `i` leaves. -/
structure Entered (store : scalar.HostStore) (slot : Usize) (s : image.HostState)
    (i : stage_index.HostStageSlot)
    (back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore) : Prop where
  state : (states store)[slot.val]? = some s
  index : (indices store)[slot.val]? = some i
  stored : ∀ s' i', states (back (some (s', i'))) = (states store).set slot.val s'
  indexed : ∀ s' i', indices (back (some (s', i'))) = (indices store).set slot.val i'
  formed : ∀ s' i', tabled (back (some (s', i'))) = tabled store

/-- A write that keeps the index of the host keeps the layout. -/
theorem Entered.kept {store : scalar.HostStore} {slot : Usize} {s : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore} (E : Entered store slot s i back)
    (s' : image.HostState) : layout (back (some (s', i))) = layout store := by
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index
  exact Prod.ext ((E.indexed s' i).trans ((congrArg _ eq.symm).trans (List.set_getElem_self fits))) (E.formed s' i)

theorem entered {store : scalar.HostStore} {slot : Usize} {s : image.HostState}
    {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore}
    (run : scalar.HostStore.entry_mut store slot = ok (some (s, i), back)) :
    Entered store slot s i back := by
  have zero : ∀ {k : Usize}, k = 0#usize → k.val = 0 := fun h => by rw [h]; rfl
  cases store with
  | Empty => simp [scalar.HostStore.entry_mut] at run
  | Local e =>
    simp only [scalar.HostStore.entry_mut] at run
    split at run
    · rename_i h
      cases same run
      have h := zero h
      constructor <;> simp [states, indices, tabled, swiftTables, h]
    · simp at run
  | Table t =>
    simp only [scalar.HostStore.entry_mut] at run
    split at run
    · split at run
      · obtain ⟨⟨a, putA⟩, readA, run⟩ := bound run
        obtain ⟨⟨b, putB⟩, readB, run⟩ := bound run
        cases same run
        obtain ⟨atA, writeA⟩ := taken readA
        obtain ⟨atB, writeB⟩ := taken readB
        exact ⟨atA, atB, fun _ _ => writeA _, fun _ _ => writeB _, fun _ _ => rfl⟩
      · simp at run
    · simp at run
  | LocalSwift e =>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    split at run
    · rename_i h
      cases same run
      have h := zero h
      constructor <;> simp [states, indices, tabled, swiftTables, h]
    · simp at run
  | TableSwift t =>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    split at run
    · split at run
      · obtain ⟨⟨a, putA⟩, readA, run⟩ := bound run
        obtain ⟨⟨b, putB⟩, readB, run⟩ := bound run
        cases same run
        obtain ⟨atA, writeA⟩ := taken readA
        obtain ⟨atB, writeB⟩ := taken readB
        exact ⟨atA, atB, fun _ _ => writeA _, fun _ _ => writeB _, fun _ _ => rfl⟩
      · simp at run
    · simp at run

/-- A write that also changes the index of the host. -/
theorem Entered.relaid {store : scalar.HostStore} {slot : Usize} {s : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore} (E : Entered store slot s i back)
    (s' : image.HostState) (i' : stage_index.HostStageSlot) :
    layout (back (some (s', i'))) = HostArm.relaid store slot.val (some i') :=
  Prod.ext (E.indexed s' i') (E.formed s' i')

variable {sentBits : SentBits} {x y : Rust} {slot : Usize} {s s' : image.HostState}

theorem row_at (here : (states x.hosts)[slot.val]? = some s) :
    (hosts sentBits x)[slot.val]? = some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val s) := by
  rw [hosts, List.getElem?_mapIdx, here]; rfl

/-- One row reads the index of its own slot only. -/
theorem row_index {l l' : List stage_index.HostStageSlot} {ledger : Ledger} {net : image.SimulationImage} {j : Nat}
    (same : l[j]? = l'[j]?) (s : image.HostState) : row sentBits l ledger net j s = row sentBits l' ledger net j s := by
  simp only [row, same]

/-- **A host arm writes its own row**, and at most the stage index of its host. The TCP
    ledger and the image stay. -/
theorem hosts_put {slot : Nat} {mark : Option stage_index.HostStageSlot}
    (own : states y.hosts = (states x.hosts).set slot s') (index : layout y.hosts = relaid x.hosts slot mark)
    (ledger : y.tcp_sent_segments = x.tcp_sent_segments) (net : y.image = x.image) :
    hosts sentBits y = (hosts sentBits x).set slot
      (row sentBits (reindexed x.hosts slot mark) x.tcp_sent_segments x.image slot s') := by
  have index : indices y.hosts = reindexed x.hosts slot mark := congrArg Prod.fst index
  simp only [hosts, own, index, ledger, net]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  by_cases here : slot = i
  · subst here
    by_cases fits : slot < (states x.hosts).length <;> simp [fits]
  · simp only [here, ite_false]
    exact congrArg (fun f => Option.map f _) (funext fun s => row_index (reindexed_other x.hosts here mark) s)

/-- **A host arm writes its own row.** The stage index, the TCP ledger and
    the image stay. -/
theorem hosts_set (own : states y.hosts = (states x.hosts).set slot.val s')
    (index : layout y.hosts = layout x.hosts)
    (ledger : y.tcp_sent_segments = x.tcp_sent_segments) (net : y.image = x.image) :
    hosts sentBits y = (hosts sentBits x).set slot.val
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val s') := by
  simp only [hosts, own, layout_indices index, ledger, net]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  by_cases here : slot.val = i
  · subst here
    by_cases fits : slot.val < (states x.hosts).length <;> simp [fits]
  · simp [here]

end DispatchProof.HostArm
