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
  | some ⟨_, _, some (.Hpcc hpcc)⟩ => hpcc.live_int.val
  | some ⟨_, _, some (.CreditHpcc _ hpcc)⟩ => hpcc.live_int.val
  | _ => []

/-- The link control of a host without its records. -/
def unrecorded : Option image.HostPfcState → Option image.HostPfcState
  | some ⟨a, b, some (.Hpcc hpcc)⟩ => some ⟨a, b, some (.Hpcc { hpcc with live_int := alloc.vec.Vec.new _ })⟩
  | some ⟨a, b, some (.CreditHpcc credit hpcc)⟩ =>
    some ⟨a, b, some (.CreditHpcc credit { hpcc with live_int := alloc.vec.Vec.new _ })⟩
  | control => control

/-- A host without its packets, their records, its counted departures and its
    event cursor. -/
def erase (s : image.HostState) : image.HostState :=
  { s with queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false
           departed_packets := 0#u64, next_origin_seq := 0#u64, pfc := unrecorded s.pfc }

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

/-- The next sequence that this host uses for a packet id. -/
def Kept.payloads (k : Kept) : Nat := k.state.next_payload_seq.val

/-- `Inv` reads the counter of a host's packet ids here. -/
def payloads (st : RoleState (family (Role Kept)) .host) : Nat := st.privateState.rest.payloads

/-- One host LP. -/
def row (sentBits : SentBits) (indices : List stage_index.HostStageSlot) (ledger : Ledger) (net : image.SimulationImage)
    (slot : Nat) (s : image.HostState) : Row Kept where
  queue := s.queue.contents.map (·.val)
  busy := s.in_service.map (·.val)
  sent := (s.in_service.map (·.val)).any (sentBits .host slot)
  wake := s.tx_ready_pending
  departed := s.departed_packets.val
  cursor := s.next_origin_seq.val
  rest := ⟨erase s, indices[slot]?,
    ledger.entries.filter fun e => s.generators.val.any fun g => g.flow = e.1, net,
    shown (s.queue.contents.map (·.val)) (recordsOf s.pfc)⟩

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

/-- The parts of the state that only the TCP arms write, or that no arm writes. -/
structure Calm (x y : Rust) : Prop where
  flag : y.has_selective_roce = x.has_selective_roce
  ledger : y.tcp_sent_segments = x.tcp_sent_segments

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
      constructor <;> simp [states, indices, h]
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
        exact ⟨atA, atB, fun _ _ => writeA _, fun _ _ => writeB _⟩
      · simp at run
    · simp at run
  | LocalSwift e =>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    split at run
    · rename_i h
      cases same run
      have h := zero h
      constructor <;> simp [states, indices, h]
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
        exact ⟨atA, atB, fun _ _ => writeA _, fun _ _ => writeB _⟩
      · simp at run
    · simp at run

variable {sentBits : SentBits} {x y : Rust} {slot : Usize} {s s' : image.HostState}

theorem row_at (here : (states x.hosts)[slot.val]? = some s) :
    (hosts sentBits x)[slot.val]? = some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val s) := by
  rw [hosts, List.getElem?_mapIdx, here]; rfl

/-- **A host arm writes its own row.** The stage index, the TCP ledger and
    the image stay. -/
theorem hosts_set (own : states y.hosts = (states x.hosts).set slot.val s')
    (index : indices y.hosts = indices x.hosts)
    (ledger : y.tcp_sent_segments = x.tcp_sent_segments) (net : y.image = x.image) :
    hosts sentBits y = (hosts sentBits x).set slot.val
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val s') := by
  simp only [hosts, own, index, ledger, net]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  by_cases here : slot.val = i
  · subst here
    by_cases fits : slot.val < (states x.hosts).length <;> simp [fits]
  · simp [here]

end DispatchProof.HostArm
