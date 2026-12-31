import DaysExecutor.Timers

namespace DaysExecutor

/--
Closed semantic LP role mirroring `NodeKind` in `executor/src/model.rs`.
-/
inductive NodeKind where
  | host
  | switch
  deriving DecidableEq, Repr, Ord

/-- Stable flow identifier used by immutable packet descriptors. -/
abbrev FlowId := Nat

/-- PFC control data carried by a reverse-channel `RemoteArrival` (`PfcHeader` in
`executor/src/image.rs`, sent by `deliver` in `executor/src/scalar/pfc/threshold.rs`). -/
structure PfcHeader where
  controlledLink : LinkId
  priority : Nat
  pause : Bool
  deriving DecidableEq, Repr, Ord

/--
PFC and StageNotify are packet payloads on the existing `RemoteArrival` event kind
(`switch_remote_arrival` in `executor/src/scalar/switch.rs`, `host_remote_arrival` in
`executor/src/scalar/host.rs`). A StageNotify also names the sender's `PacingTimer` before it
crosses the lane (`host_notify_timer` in `executor/src/scalar/host.rs`).
-/
inductive PacketKind where
  | data
  | feedback
  | pfc (header : PfcHeader)
  /-- Permanent source-local, zero-byte token (`PacketKind::RocePacingTimer` in
  `executor/src/image.rs`). -/
  | rocePacingTimer
  | stageNotify
  /-- Rust kind 25, on a copy only. Even a short final frame whose length
  did not change is a header. Its original attempt still has kind data. -/
  | roceTrimmed
  deriving DecidableEq, Repr, Ord

/--
Semantic classification of Rust's channel indices. The validator separates PFC monitors and
notify lanes from routed service (`validate_pfc`, `validate_notify_lanes` and
`validate_channels` in `executor/src/validate.rs`).
The PFC link below is the *controlled* link, distinct from the channel's reverse link.
A credit lane obeys the same endpoint and latency rules, so the Dispatch proof decodes it as
`pfc` for those conditions only (`proofs/Proof/Dispatch/ChannelTable.lean`).
-/
inductive DeliveryLane where
  | service
  | pfc (controlledLink : LinkId)
  | stageNotify
  deriving DecidableEq, Repr

/-- The descriptor determines the lane independently of the decision trace. -/
def PacketKind.deliveryLane : PacketKind → Option DeliveryLane
  | .data | .feedback | .roceTrimmed => some .service
  | .pfc header => some (.pfc header.controlledLink)
  | .stageNotify => some .stageNotify
  | .rocePacingTimer => none

/-- Per-attempt identity shared by all holders. Projecting the Rust descriptor
(`PacketDescriptor` in `executor/src/image.rs`) leaves the mutable CE bit on the wire.
A retry has a fresh payload ID, even when it repeats the same sequence number. -/
structure PacketIdentity where
  id : PayloadId
  flow : FlowId
  sizeBytes : Nat
  kind : PacketKind
  deriving DecidableEq, Repr

/-- A particular wire copy or observation, including its current CE bit. -/
structure PacketDescriptor where
  id : PayloadId
  flow : FlowId
  sizeBytes : Nat
  ecnMarked : Bool
  kind : PacketKind
  deriving DecidableEq, Repr

def PacketDescriptor.identity (packet : PacketDescriptor) : PacketIdentity :=
  ⟨packet.id, packet.flow, packet.sizeBytes, packet.kind⟩

def PacketIdentity.toDescriptor (p : PacketIdentity) (ce : Bool) : PacketDescriptor :=
  ⟨p.id, p.flow, p.sizeBytes, ce, p.kind⟩

@[simp] theorem PacketIdentity.id_toDescriptor (p : PacketIdentity) (ce : Bool) :
    (p.toDescriptor ce).id = p.id := rfl

@[simp] theorem PacketIdentity.ecnMarked_toDescriptor (p : PacketIdentity) (ce : Bool) :
    (p.toDescriptor ce).ecnMarked = ce := rfl

@[simp] theorem PacketIdentity.identity_toDescriptor (p : PacketIdentity) (ce : Bool) :
    (p.toDescriptor ce).identity = p := rfl

@[simp] theorem PacketDescriptor.toDescriptor_identity (p : PacketDescriptor) :
    p.identity.toDescriptor p.ecnMarked = p := rfl

/-- A successful ECN decision only sets CE (`marked` in `executor/src/scalar/record.rs`). -/
def PacketDescriptor.markEcn (packet : PacketDescriptor) : PacketDescriptor :=
  { packet with ecnMarked := true }

@[simp] theorem PacketDescriptor.identity_markEcn (packet : PacketDescriptor) :
    packet.markEcn.identity = packet.identity := rfl

/-- The only change of form. The caller supplies the size of the cutting
switch. Keeping the tag even at equal lengths matters for both CE and retries. -/
def PacketIdentity.header (p : PacketIdentity) (bytes : Nat) : PacketIdentity :=
  { p with kind := .roceTrimmed, sizeBytes := min bytes p.sizeBytes }

/-- A partial ACK can move a ledger entry's sequence and size without
changing the packet on the wire (`acknowledge` in `executor/src/tcp_ledger.rs`). -/
structure TcpSegment where
  sequence : Nat
  packet : PacketIdentity

/--
The structural holder of one descriptor reference. Rust's pending futures are keyed by
`EventKey` (`CpuLp` in `executor/src/cpu.rs`). Queue and in-service residency are explicit state
slots (`HostState` and `SwitchQueueState` in `executor/src/image.rs`), which the handlers
transfer (`executor/src/scalar/host.rs` and `executor/src/scalar/switch.rs`). A remote child is
owned by its exact envelope until exchange (`RemoteEnvelope` and `merge_envelopes` in
`executor/src/cpu.rs`).

Only the in-service case corresponds literally to `ResidentPacket.transmitters`; the other tags
make Rust's container ownership proof-relevant without pretending those containers share one
anonymous counter.
-/
inductive ReferenceOwner where
  | pendingEvent (key : EventKey)
  | queueEntry (node : NodeId) (payload : PayloadId)
  | inService (node : NodeId) (payload : PayloadId)
  | envelope (source : NodeId) (key : EventKey)
  deriving DecidableEq, Repr, Ord

/-- One immutable descriptor reference paired with its exact structural holder. -/
structure OwnedPacketReference where
  descriptor : PacketIdentity
  owner : ReferenceOwner
  deriving DecidableEq, Repr

/--
One resident descriptor together with the multiset of its live owners. The derived owner-list
length is the reference count of the packet, while exact owner membership
prevents a transition from consuming another event's hold.
-/
structure PacketStoreEntry where
  descriptor : PacketIdentity
  owners : List ReferenceOwner
  deriving DecidableEq, Repr

/-- Aggregate compatibility projection of an owned resident entry. -/
def PacketStoreEntry.references (entry : PacketStoreEntry) : Nat :=
  entry.owners.length

/--
Kind-indexed mutable-state family formalizing Rust's separate host and switch arenas
(`SimulationImage` in `executor/src/image.rs`).
-/
abbrev StateFamily := NodeKind → Type

/--
Role state with the queue and committed non-preemptive service slots exposed as first-class
semantic fields. `serviceQueue` is the ordered packet view consulted at service start, while
`committedService` represents the host/switch `in_service` slots. Both are semantic projections of
the role-specific state (`HostState` and `SwitchState` in `executor/src/image.rs`);
`privateState` contains only data that cannot influence service selection except by an explicit
`serviceQueue` mutation.
-/
structure RoleState (State : StateFamily) (kind : NodeKind) where
  privateState : State kind
  serviceQueue : List PayloadId
  committedService : List PayloadId
  /-- Wire copies marked while queued or in service at this LP. A sender ledger
  seed or wakeup by itself has no place here (`record` in `executor/src/tcp_ledger.rs`). -/
  marked : List PayloadId := []

/--
Semantic LP identity and role-specific state slot mirroring `NodeDescriptor` in
`executor/src/image.rs`.
-/
structure NodeDescriptor where
  id : NodeId
  kind : NodeKind
  stateSlot : Nat
  deriving DecidableEq, Repr

/--
Kind-indexed state arenas mirroring `host_states` and `switch_states` of `SimulationImage` in
`executor/src/image.rs`.
-/
abbrev StateArena (State : StateFamily) := (kind : NodeKind) → List (RoleState State kind)

/--
One constant-rate directed link mirroring `LinkDescriptor` in `executor/src/image.rs`.
-/
structure LinkDescriptor where
  id : LinkId
  source : NodeId
  physicalTarget : NodeId
  rateBps : Nat
  propagationNs : Nat
  deriving DecidableEq, Repr

/--
Exact ceiling division used on Rust's successful checked-arithmetic path
(`serialization_time_ns` in `executor/src/time.rs`).
-/
def ceilDiv (numerator denominator : Nat) : Nat :=
  numerator / denominator + if numerator % denominator = 0 then 0 else 1

/--
Exact integer serialization delay `ceil(8 * bytes * 10^9 / rate)` mirroring
`serialization_time_ns` in `executor/src/time.rs`; image validity separately excludes a zero
rate.
-/
def serializationTimeNs (bytes rateBps : Nat) : Nat :=
  ceilDiv (8 * bytes * 1_000_000_000) rateBps

/--
Successful-path serialization-plus-propagation delay mirroring `LinkDescriptor::delay_ns` in
`executor/src/image.rs`.

Lean's unbounded `Nat` deliberately models only executions for which Rust's checked `u64`
arithmetic succeeds.
-/
def linkDelayNs (link : LinkDescriptor) (bytes : Nat) : Nat :=
  serializationTimeNs bytes link.rateBps + link.propagationNs

/--
Successful-path directed-link arrival time mirroring `link_arrival_time_ns` in
`executor/src/time.rs`.
-/
def linkArrivalTimeNs (link : LinkDescriptor) (startTimeNs bytes : Nat) : Nat :=
  startTimeNs + linkDelayNs link bytes

/--
Declared cross-LP event channel (`RemoteChannel` in `executor/src/image.rs`) with its semantic
lane derived during validation, not an extra field in the Rust event.
-/
structure RemoteChannel where
  source : NodeId
  target : NodeId
  link : LinkId
  eventKind : EventKind
  minDelayNs : Nat
  lane : DeliveryLane := .service
  deriving DecidableEq, Repr

/-- Host pair and whole-chunk size of a delay-only flow (`off_fabric` in
`executor/src/validate/channel.rs`, `validate_notify_timer` in `executor/src/validate.rs`). -/
structure NotifyFlow where
  flow : FlowId
  source : NodeId
  target : NodeId
  chunkBytes : Nat
  deriving DecidableEq, Repr

/-- The form of one attempt along its actual route. A route visits an LP
at most once (validate/route.rs). The suffix lists the forwarding LPs after
the one that cut. The transition checks the boundary at the exact arrival
and checks the form at *every* handoff. An imported header has no new cut. -/
inductive PacketCut where
  | imported
  | arrival (port : NodeId) (key : EventKey) (downstream : List NodeId)
  deriving DecidableEq, Repr

/-- Switch ports have a common trim size (validate.rs, check of
switch.trim on every port). Like packetIdentity, cut is an immutable
per-attempt witness of the run. No LP reads another LP's mutable state. -/
structure Trimming where
  sizeBytes : Nat := 0
  cut : PayloadId → Option PacketCut := fun _ => none

/-- The source's permanent pacing token and the local sender projection used
when a transmission can replace a timeout. Falcon exposes its earliest
deadline before the stop check (falcon::due_ns). BBR exposes the outstanding
byte interval [highest_ack, next_sequence) of its TCP generator. -/
inductive TickSender (State : StateFamily) where
  | falcon (token : PayloadId)
      (dueNs : (node : NodeDescriptor) → RoleState State node.kind → Option Nat)
  | bbr (token : PayloadId)
      (window : (node : NodeDescriptor) → RoleState State node.kind → Nat × Nat)

/--
One heterogeneous accepted-image candidate mirroring `SimulationImage` in
`executor/src/image.rs`.
-/
structure SimulationImage (State : StateFamily) where
  stopTimeNs : Nat
  nodes : List NodeDescriptor
  stateArena : StateArena State
  links : List LinkDescriptor
  channels : List RemoteChannel
  initialEvents : List Event
  /--
  Immutable identity by wire-attempt ID. Generated packets can appear on demand.
  The transport and local state carry the per-copy CE bit separately.
  -/
  packetIdentity : PayloadId → PacketIdentity
  /-- Initial packet-table CE, consulted only for imports and permanent pins
  (`import_packets` in `executor/src/scalar.rs`, `share_all` in `executor/src/cpu/start.rs`). -/
  initialCE : PayloadId → Bool := fun _ => false
  /-- Permanent LP holds from image preparation, separate from dispatch
  reference counts. These include the RoCE pacer and imported orphan packets
  (`share_all` in `executor/src/cpu/start.rs`). -/
  pinnedPayloads : NodeId → List PayloadId := fun _ => []
  /--
  Per-LP initial descriptor owners derived from futures, queues, and in-service state by
  `share_all` in `executor/src/cpu/start.rs`; this is semantic prepared-image data, not an
  added Rust field.
  -/
  initialPacketStore : NodeId → List PacketStoreEntry
  /-- Initial per-origin allocation cursor derived from role state during image preparation. -/
  initialNextOriginSeq : NodeId → Nat
  payloadBytes : PayloadId → Nat
  /-- Physical switch identifier of a switch LP (`location` in
  `executor/src/validate/route.rs`). -/
  physicalSwitch : NodeId → Nat := id
  /-- Packet ingress link and priority at a monitor (`packet_ingress` and `packet_step` in
  `executor/src/scalar.rs`). -/
  pfcIngress : NodeId → PayloadId → Option (LinkId × Nat) := fun _ _ => none
  notifyFlows : List NotifyFlow := []
  /-- All active TCP timers and outstanding RoCE deadlines of this LP's finite
  sender table (`TcpGenerator` and `RoceGenerator` in `executor/src/image.rs`). Feedback checks
  both projections for duplicate flows and attempts, independently of the event queue. -/
  armedTimers : (node : NodeDescriptor) → RoleState State node.kind →
    List (FlowId × ArmedTimer) := fun _ _ => []
  /-- `tcpSegments` and `tcpAttempt` determine which TCP packets a result lists at a cut
  (`gatherResidents`); `WireWitness.lean` fills them in. In the proofs about the shipped Rust
  `tcpAttempt` holds the packets of senders with BBR. This field has the host's normalized unacknowledged segments. Their
  size may reflect a partial ACK, unlike the wire attempt (`record` and `acknowledge` in
  `executor/src/tcp_ledger.rs`). -/
  tcpSegments : (node : NodeDescriptor) → RoleState State node.kind →
    List TcpSegment := fun _ _ => []
  /-- The original sequence of a TCP wire attempt, absent for other payloads. -/
  tcpAttempt : PayloadId → Option Nat := fun _ => none
  trimming : Option Trimming := none
  /-- The actual queue policy, independently of the dispatch specialization. -/
  markAtDeparture : NodeId → Bool := fun _ => false
  /-- Only Falcon generators and TCP generators with a BBR sender row. -/
  tickSenders : List (FlowId × TickSender State) := []

def SimulationImage.cut (image : SimulationImage State) (p : PayloadId) : Option PacketCut :=
  image.trimming.bind fun t => t.cut p

def SimulationImage.headerAt (image : SimulationImage State) (node : NodeId) (p : PayloadId) : Bool :=
  match image.cut p with
  | none => false
  | some .imported => true
  | some (.arrival port _ rest) => node == port || rest.contains node

/-- The original stays the key in the ownership algebra. The following
projections give the actual contents of the holds, including simultaneous
holds on opposite sides of a cut. -/
def SimulationImage.copyAt (image : SimulationImage State) (node : NodeId)
    (p : PayloadId) : PacketIdentity :=
  match image.trimming with
  | none => image.packetIdentity p
  | some t => if image.headerAt node p then (image.packetIdentity p).header t.sizeBytes
              else image.packetIdentity p

/-- The copy in flight, including a simultaneous upstream completion,
belongs to the sending LP until the receiver processes the arrival. -/
def SimulationImage.wirePacket (image : SimulationImage State) (e : Event) : PacketIdentity :=
  image.copyAt e.key.originNode e.payload

/-- Keep the old timing function on every uncut link. -/
def SimulationImage.wireBytes (image : SimulationImage State) (e : Event) : Nat :=
  if image.headerAt e.key.originNode e.payload then (image.wirePacket e).sizeBytes
  else image.payloadBytes e.payload

def SimulationImage.armedTimer (image : SimulationImage State) (node : NodeDescriptor)
    (state : RoleState State node.kind) (flow : FlowId) : Option ArmedTimer :=
  (image.armedTimers node state).lookup flow

/-- The packets whose descriptor bit `ecn_marked` can be set. The bit means one
of two things, and the packet kind says which:

* on **data**, a congestion mark: a switch set CE (RFC 3168 §5), or the packet
  was imported marked;
* on **feedback**, the ECN echo of a DCTCP receiver. Every data segment is
  acknowledged in the event that delivers it, duplicates and segments beyond a
  gap included, and the ACK carries that segment's own bit
  (`executor/src/scalar/tcp.rs`, `reply`). RFC 8257 §3.2 allows this without its
  DCTCP.CE state, which only delayed ACKs need.

No other feedback has the bit. RoCE ACKs and NACKs (Go-back-N and selective),
Swift and HPCC feedback echo CE, if at all, in a header field. PFC and
credit frames, stage notifications and timer tokens are created unmarked,
and no switch marks them. The model does not tell a DCTCP ACK from other
feedback, so it admits a mark on any. -/
def PacketKind.carriesMark : PacketKind → Bool
  | .data | .feedback | .roceTrimmed => true
  | .pfc _ | .rocePacingTimer | .stageNotify => false

/-- A wakeup, timer or control token never carries the bit. Imported packets may
already be marked (`validate_packets_and_derive_delays` in
`executor/src/validate.rs`). Only data is injected by a `packetArrival`. -/
def EventMarkValid (image : SimulationImage State) (e : Event) : Prop :=
  e.ecnMarked = true →
    (image.packetIdentity e.payload).kind.carriesMark ∧
      (e.kind = .packetArrival ∧ (image.packetIdentity e.payload).kind = .data ∨
        e.kind = .remoteArrival ∨ e.kind = .txComplete)

def RoleState.wireCopies (state : RoleState State kind) : List PayloadId :=
  state.serviceQueue ++ state.committedService

/-- Marks belong to packets actually queued or committed here. They cannot be
read from another LP, a sender seed or a previous observation. -/
def LocalMarksValid (image : SimulationImage State) (state : RoleState State kind) : Prop :=
  state.marked.Nodup ∧ ∀ p ∈ state.marked,
    p ∈ state.wireCopies ∧ (image.packetIdentity p).kind.carriesMark

/-- Initial siblings and the committed owner come from the *same* imported
packet. Subsequent copies are LP-local and may have different marks. -/
def Event.carriesWire (event : Event) : Bool :=
  event.kind == .packetArrival || event.kind == .remoteArrival || event.kind == .txComplete

/-- A wake token can name the just-completed original after a simultaneous
cut. It transports no copy. A real intact arrival is strictly earlier than
the cut or is the cut itself. Only the sibling completion may follow it
at the same time (validate/placement.rs, service_events). -/
def EventCopyValid (image : SimulationImage State) (e : Event) : Prop :=
  match image.cut e.payload with
  | none => True
  | some .imported => e.kind = .txReady ∨ e.kind = .txComplete ∨ e.kind = .remoteArrival
  | some (.arrival port key _) =>
    if image.headerAt e.key.originNode e.payload then
      key < e.key ∧ (e.kind = .txReady ∨ e.kind = .txComplete ∨ e.kind = .remoteArrival)
    else
      e.kind = .txReady ∨ e.key < key ∨
      (e.kind = .remoteArrival ∧ e.key = key ∧ e.target = port) ∨
      (e.kind = .txComplete ∧ e.key.timeNs = key.timeNs ∧ e.key.originNode = key.originNode)

def InitialMarksValid (image : SimulationImage State) : Prop :=
  (∀ e ∈ image.initialEvents, EventMarkValid image e ∧
    (e.carriesWire = true → e.ecnMarked = image.initialCE e.payload)) ∧
  (∀ kind, ∀ state ∈ image.stateArena kind, LocalMarksValid image state ∧
    ∀ p ∈ state.wireCopies, state.marked.contains p = image.initialCE p) ∧
  (∀ node ∈ image.nodes, ∀ p ∈ image.pinnedPayloads node.id,
    (image.initialCE p = true → (image.packetIdentity p).kind.carriesMark) ∧
    ((image.packetIdentity p).kind = .rocePacingTimer →
      node.kind = .host ∧ (image.packetIdentity p).sizeBytes = 0))

theorem InitialMarksValid.siblings {image : SimulationImage State} (h : InitialMarksValid image)
    {first second : Event} (hf : first ∈ image.initialEvents) (hs : second ∈ image.initialEvents)
    (hfw : first.carriesWire = true) (hsw : second.carriesWire = true)
    (hid : first.payload = second.payload) :
    first.ecnMarked = second.ecnMarked := by
  rw [(h.1 first hf).2 hfw, (h.1 second hs).2 hsw, hid]

/--
Small total list lookup used for Rust's checked state-slot indexing (`state_slot` in
`executor/src/scalar.rs`).
-/
def listGet? (items : List α) (index : Nat) : Option α :=
  match items, index with
  | [], _ => none
  | head :: _, 0 => some head
  | _ :: tail, index + 1 => listGet? tail index

/--
Role-selected state lookup corresponding to `state_slot` indexing in `executor/src/scalar.rs`.
-/
def stateAt?
    (image : SimulationImage State)
    (node : NodeDescriptor) : Option (RoleState State node.kind) :=
  listGet? (image.stateArena node.kind) node.stateSlot

/--
Unique semantic LP identities required by the validator (`node_ids` in
`executor/src/validate/structure.rs`) and by indexed lookup (`node_descriptor` in
`executor/src/scalar.rs`).
-/
def UniqueNodeIds (image : SimulationImage State) : Prop :=
  (image.nodes.map NodeDescriptor.id).Nodup

/--
Every descriptor indexes an existing state slot in its selected role arena, mirroring
`state_slots` in `executor/src/validate/structure.rs`.
-/
def DescriptorSlotsValid (image : SimulationImage State) : Prop :=
  ∀ node ∈ image.nodes, node.stateSlot < (image.stateArena node.kind).length

/--
Every mutable role-state slot has exactly one LP owner, mirroring `state_slots` in
`executor/src/validate/structure.rs`.
-/
def ExactStateOwnership (image : SimulationImage State) : Prop :=
  DescriptorSlotsValid image ∧
    ∀ (kind : NodeKind) (slot : Nat),
      slot < (image.stateArena kind).length ↔
        ∃ node,
          node ∈ image.nodes ∧
          node.kind = kind ∧
          node.stateSlot = slot ∧
          ∀ other,
            other ∈ image.nodes →
            other.kind = kind →
            other.stateSlot = slot →
            other = node

/--
Every prepared initial role state has a duplicate-free committed-service projection. Rust stores
each host or switch-queue service slot as an `Option` (`HostState` and `SwitchQueueState` in
`executor/src/image.rs`), while `unique_payloads` in `executor/src/validate/ownership.rs`
rejects duplicate mutable payload ownership.
-/
def InitialCommittedServicesNodup (image : SimulationImage State) : Prop :=
  ∀ kind, ∀ state ∈ image.stateArena kind, state.committedService.Nodup

/--
Unique initial persistent event keys, matching the strict key order that `header` in
`executor/src/validate/structure.rs` checks.
-/
def UniqueEventKeys (events : List Event) : Prop :=
  (events.map Event.key).Nodup

/--
Initial events are stored in strict canonical-key order before executor construction, mirroring
`header` in `executor/src/validate/structure.rs`.
-/
def InitialEventsOrdered (image : SimulationImage State) : Prop :=
  image.initialEvents.Pairwise (fun left right => left.key < right.key)

/--
Unique directed-link identifiers required by checked Rust lookup (`TransitionState::link` in
`executor/src/scalar.rs`).
-/
def UniqueLinkIds (image : SimulationImage State) : Prop :=
  (image.links.map LinkDescriptor.id).Nodup

/-- Rust counts direct channels before classifying them as notify lanes. A service channel
on a second direct link is another candidate (`search` in
`executor/src/validate/channel.rs`). -/
def notifyLaneCandidates (image : SimulationImage State) (flow : NotifyFlow) : List RemoteChannel :=
  image.channels.filter fun channel =>
    channel.source = flow.source ∧ channel.target = flow.target ∧
      ∃ link ∈ image.links, link.id = channel.link ∧
        link.source = flow.source ∧ link.physicalTarget = flow.target

/--
Routed service keys by link and target (`channel` in `executor/src/validate/channel.rs`).
PFC keys by controller and controlled link, whose source fixes the target (`lane` in
`executor/src/validate/pfc.rs`). Sibling controllers can therefore share a reverse link and
target. Each ordered host pair with notify flows has exactly one dedicated lane (`accept` in
`executor/src/validate/channel.rs`).
-/
def UniqueChannelRoutes (image : SimulationImage State) : Prop :=
  (image.notifyFlows.map NotifyFlow.flow).Nodup ∧
    (image.channels.map fun channel =>
      (channel.lane, if channel.lane = .service then channel.link else channel.source,
        channel.target)).Nodup ∧
    ∀ flow ∈ image.notifyFlows,
      (notifyLaneCandidates image flow).map RemoteChannel.lane = [.stageNotify]

/--
Every initial event targets a declared LP, matching `header` in
`executor/src/validate/structure.rs`.
-/
def InitialTargetsDeclared (image : SimulationImage State) : Prop :=
  ∀ event ∈ image.initialEvents, ∃ node ∈ image.nodes, node.id = event.target

/--
Initial event phases and origin LPs are canonical, mirroring `header` in
`executor/src/validate/structure.rs`.
-/
def InitialKeysCanonical (image : SimulationImage State) : Prop :=
  ∀ event ∈ image.initialEvents,
    event.key.phase = eventPhase event.kind ∧
    ∃ origin ∈ image.nodes, origin.id = event.key.originNode

/--
The oracle describes the original attempt. A header on import is already
a copy, with the original length determined by the pair and the PSN.
-/
def DescriptorOracleWellFormed (image : SimulationImage State) : Prop :=
  ∀ payload,
    (image.packetIdentity payload).id = payload ∧
      (image.packetIdentity payload).sizeBytes = image.payloadBytes payload ∧
      (image.packetIdentity payload).kind ≠ .roceTrimmed

/--
An owned descriptor store is in the strict payload-key order in which Rust reads out its
packet store (`PacketStore::into_sorted` in `executor/src/packet_store.rs`). Consequently its list
projection is independent of descriptor insertion order.
-/
def DescriptorStoreSorted (store : List PacketStoreEntry) : Prop :=
  store.Pairwise fun left right => left.descriptor.id < right.descriptor.id

/--
Derive one payload's aggregate live-reference count from its exact owner multiset.
-/
def descriptorReferenceCount (payload : PayloadId) : List PacketStoreEntry → Nat
  | [] => 0
  | entry :: tail =>
      if entry.descriptor.id = payload then
        entry.references
      else
        descriptorReferenceCount payload tail

/-- Number of occurrences of one exact owner in the payload-indexed resident store. -/
def ownedReferenceCount
    (reference : OwnedPacketReference) : List PacketStoreEntry → Nat
  | [] => 0
  | entry :: tail =>
      if entry.descriptor.id = reference.descriptor.id then
        entry.owners.count reference.owner
      else
        ownedReferenceCount reference tail

/-- The future-list hold owned by one exact pending event key. -/
def ownedEventReference
    (image : SimulationImage State)
    (event : Event) : OwnedPacketReference :=
  { descriptor := image.packetIdentity event.payload
    owner := .pendingEvent event.key }

/--
A retransmission timeout contributes no packet owner in the model. An imported
timeout can name a payload even without an active arm or a live descriptor
(`retire_stale_timeout` in `executor/src/scalar/host/timeout.rs`, `validate_timeout_owners` in
`executor/src/validate.rs`).
`TxReady` holds its own wakeup token independently of the selected packet.
The Scalar export rule for a shared ID is specified in `gatherResidents`.
-/
def eventPacketReferences (image : SimulationImage State) (event : Event) :
    List OwnedPacketReference :=
  if event.kind = .retransmissionTimeout then [] else [ownedEventReference image event]

theorem eq_ownedEventReference_of_mem {image : SimulationImage State} {event : Event}
    {reference : OwnedPacketReference} (h : reference ∈ eventPacketReferences image event) :
    reference = ownedEventReference image event := by
  unfold eventPacketReferences at h
  split at h
  · contradiction
  · exact List.mem_singleton.mp h

/-- Exact future-list owners at one LP, excluding packetless timers. -/
def pendingOwnedReferencesFor (image : SimulationImage State) (target : NodeId)
    (pending : List Event) : List OwnedPacketReference :=
  (pending.filter fun event =>
    event.target = target ∧ event.kind ≠ .retransmissionTimeout).map (ownedEventReference image)

/-- The hold owned by one queue residency at an LP. -/
def ownedQueueReference
    (image : SimulationImage State)
    (node : NodeId)
    (payload : PayloadId) : OwnedPacketReference :=
  { descriptor := image.packetIdentity payload
    owner := .queueEntry node payload }

/-- The hold owned by one committed in-service slot at an LP. -/
def ownedInServiceReference
    (image : SimulationImage State)
    (node : NodeId)
    (payload : PayloadId) : OwnedPacketReference :=
  { descriptor := image.packetIdentity payload
    owner := .inService node payload }

/--
Owned queue and in-service holds derived from the public mutable-state projection. Rust validation
rejects duplicate mutable payload residency (`unique_payloads` in
`executor/src/validate/ownership.rs`), so the `(node,payload)` tags identify the corresponding
queue entry or service slot.
-/
def ownedRoleStateReferences
    (image : SimulationImage State)
    (node : NodeDescriptor)
    (state : RoleState State node.kind) : List OwnedPacketReference :=
  state.serviceQueue.map (ownedQueueReference image node.id) ++
    state.committedService.map (ownedInServiceReference image node.id)

/-- Removing the processed event splits the pending owners into the consumed
part and the retained part. A timer consumes the empty list. -/
theorem pendingOwnedReferencesFor_split (image : SimulationImage State)
    (target : NodeId) (pending : List Event) (event : Event)
    (hevent : event ∈ pending) (htarget : event.target = target) :
    (pendingOwnedReferencesFor image target pending).Perm
      (eventPacketReferences image event ++ pendingOwnedReferencesFor image target
        (pending.erase event)) := by
  have h := ((List.perm_cons_erase hevent).filter fun candidate =>
    decide (candidate.target = target ∧ candidate.kind ≠ .retransmissionTimeout)).map
      (ownedEventReference image)
  by_cases htimer : event.kind = .retransmissionTimeout <;>
    simpa [pendingOwnedReferencesFor, eventPacketReferences, htarget, htimer] using h

/-- Initial pending and mutable-state owners assigned to one LP. -/
def initialOwnedReferencesFor
    (image : SimulationImage State)
    (node : NodeDescriptor)
    (state : RoleState State node.kind) : List OwnedPacketReference :=
  pendingOwnedReferencesFor image node.id image.initialEvents ++
    ownedRoleStateReferences image node state

/--
Exact correspondence between live structural holders and an owned resident store. The first
direction rules out missing holds; the second rules out ghost owners that have no pending event,
queue residency, in-service slot, or envelope.
-/
def OwnedReferencesMatchStore
    (references : List OwnedPacketReference)
    (store : List PacketStoreEntry) : Prop :=
  (∀ reference ∈ references,
    references.count reference = ownedReferenceCount reference store) ∧
    ∀ entry ∈ store, ∀ owner ∈ entry.owners,
      references.count { descriptor := entry.descriptor, owner } =
        entry.owners.count owner

/-- Exact finite owner/store correspondence is executable. -/
instance
    (references : List OwnedPacketReference)
    (store : List PacketStoreEntry) :
    Decidable (OwnedReferencesMatchStore references store) := by
  unfold OwnedReferencesMatchStore
  infer_instance

/--
Prepared initial descriptor stores are strictly payload-sorted, contain nonempty duplicate-free
owner multisets and unique oracle values, and contain every future, queue, and in-service owner
derived during CPU preparation (`share_all` in `executor/src/cpu/start.rs`). Aggregate per-payload
counts are therefore derived from the owner multiset rather than supplied independently.
-/
def InitialPacketStoresWellFormed (image : SimulationImage State) : Prop :=
  (∀ node ∈ image.nodes,
    DescriptorStoreSorted (image.initialPacketStore node.id) ∧
      ((image.initialPacketStore node.id).map
        fun entry => entry.descriptor.id).Nodup ∧
        ∀ entry ∈ image.initialPacketStore node.id,
          entry.owners ≠ [] ∧
            entry.owners.Nodup ∧
            entry.descriptor = image.packetIdentity entry.descriptor.id) ∧
    ∀ node ∈ image.nodes, ∀ state,
      stateAt? image node = some state →
      OwnedReferencesMatchStore
        (initialOwnedReferencesFor image node state)
        (image.initialPacketStore node.id)

/-- Imported packet IDs across all LPs, including pins and sender-only segments.
An unowned timeout has no packet to reserve (`owned` in
`executor/src/validate/pfc/reserve.rs` reads only the packet table).
Repeated holds do not change the reservation. -/
def initialPayloadIds (image : SimulationImage State) : List PayloadId :=
  (image.initialEvents.filter fun e => e.kind != .retransmissionTimeout).map Event.payload ++
    image.nodes.flatMap fun node =>
      (image.initialPacketStore node.id).map (fun entry => entry.descriptor.id) ++
      image.pinnedPayloads node.id ++
      (stateAt? image node).toList.flatMap fun state =>
        state.wireCopies ++ (image.tcpSegments node state).map (fun segment => segment.packet.id)

/-- A switch shares its origin cursor with PFC payload allocation. Reservation uses
the ID's residue, independent of the packet kind, its holder or the key of an imported
event (`owned` and `origin` in `executor/src/validate/pfc/reserve.rs`). -/
def SwitchPayloadsReserved (image : SimulationImage State) (cursor : NodeId → Nat)
    (ids : List PayloadId) : Prop :=
  ∀ node ∈ image.nodes, node.kind = .switch →
    ∀ p ∈ ids, p % image.nodes.length = node.id → p / image.nodes.length < cursor node.id

instance (image : SimulationImage State) (cursor : NodeId → Nat) (ids : List PayloadId) :
    Decidable (SwitchPayloadsReserved image cursor ids) := by
  unfold SwitchPayloadsReserved
  infer_instance

/-- Every event origin advances its sequence. In addition the switch cursor
reserves imported payloads (`origin` in `executor/src/validate/pfc/reserve.rs`). -/
def InitialOriginSequencesReserved (image : SimulationImage State) : Prop :=
  (∀ node ∈ image.nodes, ∀ event ∈ image.initialEvents,
    event.key.originNode = node.id →
    event.key.originSeq < image.initialNextOriginSeq node.id) ∧
  SwitchPayloadsReserved image image.initialNextOriginSeq (initialPayloadIds image)

/--
Every directed link has a positive serialization rate, mirroring the checked error of
`serialization_time_ns` in `executor/src/time.rs`.
-/
def PositiveLinkRates (image : SimulationImage State) : Prop :=
  ∀ link ∈ image.links, 0 < link.rateBps

/--
Every directed link endpoint names a declared LP, mirroring `links` in
`executor/src/validate/structure.rs`.
-/
def DeclaredLinkEndpoints (image : SimulationImage State) : Prop :=
  ∀ link ∈ image.links,
    (∃ source ∈ image.nodes, source.id = link.source) ∧
    (∃ target ∈ image.nodes, target.id = link.physicalTarget)

/--
Every channel has positive certified lookahead. Load-time validation rejects a zero routed channel
or notify lane on every backend (`channel` and `accept` in `executor/src/validate/channel.rs`),
and requires the 64-byte link delay on a PFC lane (`lane` in `executor/src/validate/pfc.rs`). The
single-threaded safe-horizon constructor independently rejects zero (`RoundExecutor::new` in
`executor/src/safe_horizon.rs`), and so do the CPU runs (`run_cpu_collecting_metrics` in
`executor/src/cpu.rs`).
-/
def PositiveChannelBounds (image : SimulationImage State) : Prop :=
  ∀ channel ∈ image.channels, 0 < channel.minDelayNs

/--
Every channel endpoint names a declared LP, mirroring `channel` in
`executor/src/validate/channel.rs`.
-/
def DeclaredChannelEndpoints (image : SimulationImage State) : Prop :=
  ∀ channel ∈ image.channels,
    (∃ source ∈ image.nodes, source.id = channel.source) ∧
    (∃ target ∈ image.nodes, target.id = channel.target)

/-- A declared LP of a specified role. -/
def HasRole (image : SimulationImage State) (id : NodeId) (kind : NodeKind) : Prop :=
  ∃ node ∈ image.nodes, node.id = id ∧ node.kind = kind

/-- The source of a header is unique for its entire attempt. A future
cut cannot put a header in a starting queue or an initial event. A
checkpoint can supply one for an existing data attempt. The protocol
proof establishes which senders use selective recovery. -/
def InitialCopiesValid (image : SimulationImage State) : Prop :=
  match image.trimming with
  | none => True
  | some t =>
    0 < t.sizeBytes ∧
    (∀ p c, t.cut p = some c →
      (image.packetIdentity p).kind = .data ∧
      match c with
      | .imported => p ∈ initialPayloadIds image
      | .arrival port k rest =>
        HasRole image port .switch ∧ k.phase = eventPhase .remoteArrival ∧
        k.originNode ∉ port :: rest ∧ (port :: rest).Nodup ∧
        ∀ n ∈ rest, HasRole image n .switch) ∧
    (∀ e ∈ image.initialEvents, e.kind ≠ .retransmissionTimeout →
      EventCopyValid image e ∧
      image.headerAt e.key.originNode e.payload = (t.cut e.payload == some .imported) ∧
      (t.cut e.payload = some .imported →
        HasRole image e.key.originNode .switch ∧ (e.kind = .remoteArrival ∨ e.kind = .txComplete))) ∧
    (∀ n ∈ image.nodes, ∀ s, stateAt? image n = some s → ∀ p ∈ s.wireCopies,
      image.headerAt n.id p = (t.cut p == some .imported) ∧
      (t.cut p = some .imported → n.kind = .switch))

/--
Host identity is the LP itself. Only switch ports can have distinct LP IDs at one physical
location (`NodeId` in `executor/src/event.rs`, `location` in
`executor/src/validate/route.rs`).
-/
def SamePhysicalLocation (image : SimulationImage State) (a b : NodeId) : Prop :=
  a = b ∨ (HasRole image a .switch ∧ HasRole image b .switch ∧
    image.physicalSwitch a = image.physicalSwitch b)

/--
Ordinary transmitters own their egress link. A PFC controller owns the event, but a sibling
port on the same switch may own the reverse link. The recipient owns the controlled link,
including host-link PFC (`lane` in `executor/src/validate/pfc.rs`, `emit` in
`src/scenario/compile.rs`). Notify uses a dedicated positive-latency host pair, independent of
link serialization (`notify_lanes` in `executor/src/validate/channel.rs`, `emit` in
`src/scenario/compile.rs`).
-/
def ChannelLinkValid (image : SimulationImage State) (channel : RemoteChannel)
    (link : LinkDescriptor) : Prop :=
  match channel.lane with
  | .service => link.source = channel.source
  | .pfc controlledLink =>
      HasRole image channel.source .switch ∧
      SamePhysicalLocation image link.source channel.source ∧
      SamePhysicalLocation image link.physicalTarget channel.target ∧
      channel.minDelayNs = linkDelayNs link 64 ∧
      ∃ controlled ∈ image.links, controlled.id = controlledLink ∧
        controlled.source = channel.target ∧
        SamePhysicalLocation image controlled.physicalTarget channel.source
  | .stageNotify =>
      link.source = channel.source ∧ link.physicalTarget = channel.target ∧
      channel.source ≠ channel.target ∧
      HasRole image channel.source .host ∧ HasRole image channel.target .host ∧
      0 < channel.minDelayNs ∧
      (∃ flow ∈ image.notifyFlows, flow.source = channel.source ∧ flow.target = channel.target) ∧
      ∀ other ∈ image.channels, other.lane = .service → other.link ≠ channel.link

instance (image : SimulationImage State) (channel : RemoteChannel) (link : LinkDescriptor) :
    Decidable (ChannelLinkValid image channel link) := by
  unfold ChannelLinkValid SamePhysicalLocation HasRole
  split <;> infer_instance

/--
Routed arrivals may target a different egress LP at the physical receiving switch
(`RemoteChannel::for_packet_link_to` in `executor/src/image.rs`). All three lanes deliver the
same event kind.
-/
def ChannelsReferenceDirectedLinks (image : SimulationImage State) : Prop :=
  ∀ channel ∈ image.channels,
    ∃ link ∈ image.links,
      link.id = channel.link ∧
      ChannelLinkValid image channel link ∧
      channel.eventKind = .remoteArrival

/--
Static accepted-image assumptions checked independently of transition bodies: the load-time checks
that `validate_passes` in `executor/src/validate.rs` runs, including the duplicate-free semantic
projection of Rust's initial `in_service` slots.
-/
def StaticImageWellFormed (image : SimulationImage State) : Prop :=
  UniqueNodeIds image ∧
    ExactStateOwnership image ∧
    InitialCommittedServicesNodup image ∧
    UniqueEventKeys image.initialEvents ∧
    InitialEventsOrdered image ∧
    UniqueLinkIds image ∧
    UniqueChannelRoutes image ∧
    InitialTargetsDeclared image ∧
    InitialKeysCanonical image ∧
    DescriptorOracleWellFormed image ∧
    InitialPacketStoresWellFormed image ∧
    InitialOriginSequencesReserved image ∧
    PositiveLinkRates image ∧
    DeclaredLinkEndpoints image ∧
    PositiveChannelBounds image ∧
    DeclaredChannelEndpoints image ∧
    ChannelsReferenceDirectedLinks image ∧
    InitialMarksValid image ∧
    InitialCopiesValid image

end DaysExecutor
