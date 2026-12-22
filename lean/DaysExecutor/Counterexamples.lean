import DaysExecutor.SafeHorizon

namespace DaysExecutor

/--
Concrete three-LP relay fixture for the unsound direct-predecessor bound, exercising the channel
abstraction `RemoteChannel` in `executor/src/image.rs`.
-/
structure RelayCounterexample where
  m : NodeId
  i : NodeId
  j : NodeId
  mToILink : LinkDescriptor
  iToJLink : LinkDescriptor
  mToI : RemoteChannel
  iToJ : RemoteChannel
  frontier : NodeId → ExtendedTime
  rootTime : Nat
  payloadBytes : Nat
  jPendingTime : Nat

/-- The two declared channels in causal path order. -/
def RelayCounterexample.channels (fixture : RelayCounterexample) : List RemoteChannel :=
  [fixture.mToI, fixture.iToJ]

/-- The two physical directed links in relay path order. -/
def RelayCounterexample.links (fixture : RelayCounterexample) : List LinkDescriptor :=
  [fixture.mToILink, fixture.iToJLink]

/-- Root service event that launches the first remote hop. -/
def RelayCounterexample.rootReady (fixture : RelayCounterexample) : Event :=
  { key :=
      { timeNs := fixture.rootTime
        phase := eventPhase .txReady
        originNode := fixture.m
        originSeq := 0 }
    target := fixture.m
    kind := .txReady
    payload := 0 }

/--
Earliest remote child certified by one declared channel. Using the channel bound here is exact for
this finite witness because `RelayChannelMatchesLink` equates it with the physical link delay that
`validate_packets_and_derive_delays` in `executor/src/validate.rs` derives and `channel` in
`executor/src/validate/channel.rs` compares with the declared bound.
-/
def RemoteChannel.boundArrival
    (channel : RemoteChannel)
    (service : Event)
    (originSeq : Nat) : Event :=
  { key :=
      { timeNs := service.key.timeNs + channel.minDelayNs
        phase := eventPhase channel.eventKind
        originNode := channel.source
        originSeq }
    target := channel.target
    kind := channel.eventKind
    payload := service.payload }

/-- First-hop remote arrival, constructed directly from the first declared channel. -/
def RelayCounterexample.atRelay (fixture : RelayCounterexample) : Event :=
  fixture.mToI.boundArrival fixture.rootReady 1

/-- Same-time service decision scheduled by the relay arrival. -/
def RelayCounterexample.relayReady (fixture : RelayCounterexample) : Event :=
  { key :=
      { timeNs := fixture.atRelay.key.timeNs
        phase := eventPhase .txReady
        originNode := fixture.i
        originSeq := 0 }
    target := fixture.i
    kind := .txReady
    payload := 0 }

/-- Second-hop remote arrival, constructed directly from the second declared channel. -/
def RelayCounterexample.atDestination (fixture : RelayCounterexample) : Event :=
  fixture.iToJ.boundArrival fixture.relayReady 1

/--
Final arrival time obtained by traversing both declared channel bounds. The two remote event
constructors, rather than unrelated fixture timestamps, determine this value.
-/
def RelayCounterexample.relayedArrivalTime (fixture : RelayCounterexample) : Nat :=
  fixture.atDestination.key.timeNs

/--
Static certificate making a channel-bound arrival exact for this witness: the declared lower bound
equals the concrete serialization-plus-propagation delay used by `host_tx_ready` in
`executor/src/scalar/host.rs` and `launch` in `executor/src/scalar/switch.rs`.
-/
def RelayChannelMatchesLink
    (channel : RemoteChannel)
    (link : LinkDescriptor)
    (payloadBytes : Nat) : Prop :=
  channel.link = link.id ∧
    channel.source = link.source ∧
    channel.target = link.physicalTarget ∧
    channel.eventKind = .remoteArrival ∧
    channel.minDelayNs = linkDelayNs link payloadBytes

/-- Local causal edge by which a remote arrival schedules the relay's same-time service decision. -/
def RelayArrivalSchedulesReady
    (arrival ready : Event) : Prop :=
  arrival.target = ready.target ∧
    arrival.payload = ready.payload ∧
    arrival.kind = .remoteArrival ∧
    ready.kind = .txReady ∧
    arrival.key.timeNs = ready.key.timeNs ∧
    arrival.key < ready.key

/--
Minimum executable channel-bound shape of an `m → i → j` relay. This fixture does not claim the
trace of an accepted image: instead, each remote event is constructed from its parent and declared
channel, and the exact link certificates prevent an unrelated timestamp from satisfying the check.
-/
def TwoHopRelayPath (fixture : RelayCounterexample) : Prop :=
  fixture.frontier fixture.m = some fixture.rootTime ∧
    fixture.frontier fixture.j = some fixture.jPendingTime ∧
    fixture.mToI ∈ fixture.channels ∧
    fixture.iToJ ∈ fixture.channels ∧
    fixture.mToILink ∈ fixture.links ∧
    fixture.iToJLink ∈ fixture.links ∧
    fixture.mToI.source = fixture.m ∧
    fixture.mToI.target = fixture.i ∧
    fixture.iToJ.source = fixture.i ∧
    fixture.iToJ.target = fixture.j ∧
    fixture.mToI.eventKind = .remoteArrival ∧
    fixture.iToJ.eventKind = .remoteArrival ∧
    fixture.mToI.minDelayNs = 1 ∧
    fixture.iToJ.minDelayNs = 1 ∧
    RelayChannelMatchesLink fixture.mToI fixture.mToILink fixture.payloadBytes ∧
    RelayArrivalSchedulesReady fixture.atRelay fixture.relayReady ∧
    RelayChannelMatchesLink fixture.iToJ fixture.iToJLink fixture.payloadBytes ∧
    fixture.atDestination.key.timeNs = fixture.relayedArrivalTime ∧
    fixture.relayedArrivalTime =
      (fixture.rootTime + 1) + 1

/-- The finite relay fixture's causal path predicate is executable. -/
instance (fixture : RelayCounterexample) : Decidable (TwoHopRelayPath fixture) := by
  unfold TwoHopRelayPath RelayChannelMatchesLink RelayArrivalSchedulesReady
    RelayCounterexample.channels RelayCounterexample.relayedArrivalTime
    RelayCounterexample.links
    RelayCounterexample.atDestination RelayCounterexample.relayReady
    RelayCounterexample.atRelay RelayCounterexample.rootReady
    RemoteChannel.boundArrival
  infer_instance

/--
The one-hop relay counterexample uses extended-time addition. Here `none` corresponds
to the empty frontier read by `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def extendedAdd (time : ExtendedTime) (delay : Nat) : ExtendedTime :=
  time.map fun finite => finite + delay

/--
Unsound direct-predecessor candidate `min_i (N_i + L_i→j)` deliberately defined for the relay
regression; it is not the policy of `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def oneHopBound
    (channels : List RemoteChannel)
    (frontier : NodeId → ExtendedTime)
    (target : NodeId) : ExtendedTime :=
  channels.foldl
    (fun current channel =>
      if channel.target = target then
        extendedMin current (extendedAdd (frontier channel.source) channel.minDelayNs)
      else
        current)
    none

/--
The `m → i → j` unit-delay relay with frontiers `5, ∞, 100` rules out a one-hop replacement for
the horizon of `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def relayCounterexample : RelayCounterexample :=
  { m := 0
    i := 1
    j := 2
    mToILink :=
      { id := 0, source := 0, physicalTarget := 1
        rateBps := 8_000_000_000, propagationNs := 0 }
    iToJLink :=
      { id := 1, source := 1, physicalTarget := 2
        rateBps := 8_000_000_000, propagationNs := 0 }
    mToI :=
      { source := 0, target := 1, link := 0
        eventKind := .remoteArrival, minDelayNs := 1 }
    iToJ :=
      { source := 1, target := 2, link := 1
        eventKind := .remoteArrival, minDelayNs := 1 }
    frontier := fun node =>
      if node = 0 then some 5
      else if node = 1 then none
      else if node = 2 then some 100
      else none
    rootTime := 5
    payloadBytes := 1
    jPendingTime := 100
  }

/--
Executable relay regression check for the unsound one-hop replacement of the horizon of
`execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def relayOneHopBoundUnsoundCheck : Bool :=
  let fixture := relayCounterexample
  decide (
    oneHopBound fixture.channels fixture.frontier fixture.j = none ∧
    TwoHopRelayPath fixture ∧
    fixture.relayedArrivalTime = 7 ∧
    fixture.relayedArrivalTime < fixture.jPendingTime)

/--
The direct-predecessor bound for `j` is infinity, yet the two-hop event arrives at `7`, before
`j`'s pending event at `100`. This rules out a one-hop bound in `execute_rounds` in
`executor/src/safe_horizon.rs`.
-/
def RelayOneHopBoundUnsound : Prop :=
  relayOneHopBoundUnsoundCheck = true

/--
Event exactly at a round horizon, used by the half-open boundary regression corresponding to the
test `event_exactly_at_horizon_is_not_active` in `executor/src/safe_horizon.rs`.
-/
def eventAtHorizon (horizon : Nat) : Event :=
  { key :=
      { timeNs := horizon
        phase := eventPhase .remoteArrival
        originNode := 0
        originSeq := 0 }
    target := 1
    kind := .remoteArrival
    payload := 0 }

/--
Executable half-open horizon check corresponding to the boundary test
`event_exactly_at_horizon_is_not_active` in `executor/src/safe_horizon.rs`.
-/
def halfOpenBoundaryCheck (horizon : Nat) : Bool :=
  decide (¬ belowBound (fun _ => horizon) (eventAtHorizon horizon))

/--
Executable inclusive-stop translation check. An event at configured stop is accepted by the
scalar endpoint and lies below `stopExclusive stop`, while the exclusive endpoint itself waits.
-/
def inclusiveStopTranslationCheck (stopTimeNs : Nat) : Bool :=
  decide (
    withinInclusiveStop stopTimeNs (eventAtHorizon stopTimeNs) ∧
    belowBound (fun _ => stopExclusive stopTimeNs) (eventAtHorizon stopTimeNs) ∧
    ¬ belowBound
      (fun _ => stopExclusive stopTimeNs)
      (eventAtHorizon (stopExclusive stopTimeNs)))

/-- Largest Rust `u64` timestamp. -/
def u64MaxTimeNs : Nat :=
  18_446_744_073_709_551_615

/--
Executable maximal-stop translation check for Rust's `u128(stop_time_ns) + 1` boundary
(`TIME_AFTER_U64_MAX` and `RoundExecutor::run` in `executor/src/safe_horizon.rs`).
-/
def maximumStopTranslationCheck : Bool :=
  decide (
    stopExclusive u64MaxTimeNs = (2 : Nat) ^ 64 ∧
    withinInclusiveStop u64MaxTimeNs (eventAtHorizon u64MaxTimeNs) ∧
    belowBound
      (fun _ => stopExclusive u64MaxTimeNs)
      (eventAtHorizon u64MaxTimeNs))

/--
Complete boundary witness: an event at a round `H` waits, the configured scenario stop remains
inclusive, and `u64::MAX` translates exactly to the representable `2^64` exclusive boundary.
-/
def HalfOpenBoundaryWitness (horizon : Nat) : Prop :=
  halfOpenBoundaryCheck horizon = true ∧
    inclusiveStopTranslationCheck horizon = true ∧
    maximumStopTranslationCheck = true

/--
Tiny finite-capacity FIFO state capturing the queue-sensitive Rust paths `queued_arrival` and
`switch_tx_ready_with` in `executor/src/scalar/switch.rs`.
-/
structure TinyQueueState where
  capacity : Nat
  waiting : List PayloadId
  inService : Option PayloadId
  accepted : List PayloadId
  dropped : List PayloadId
  deriving DecidableEq, Repr

/--
Private bookkeeping of the fixture. The authoritative waiting queue and committed service slot
live in `RoleState`.
-/
structure TinyQueuePrivateState where
  capacity : Nat
  accepted : List PayloadId
  dropped : List PayloadId
  deriving DecidableEq, Repr

/--
Tiny queue events needed to execute the unsound-reordering shape of `queued_arrival` and
`switch_tx_ready_with` in `executor/src/scalar/switch.rs`.
-/
inductive TinyQueueEvent where
  | remoteArrival (packet : PayloadId)
  | txReady
  deriving DecidableEq, Repr

/--
Executable finite-capacity FIFO step matching the relevant admission and readiness effects
(`arrive` and `start` in `executor/src/scalar/pfc/egress.rs`).
-/
def tinyQueueStep (state : TinyQueueState) : TinyQueueEvent → TinyQueueState
  | .remoteArrival packet =>
      if state.capacity ≠ 0 ∧ state.capacity ≤ state.waiting.length then
        { state with dropped := state.dropped ++ [packet] }
      else
        { state with
          waiting := state.waiting ++ [packet]
          accepted := state.accepted ++ [packet] }
  | .txReady =>
      match state.inService, state.waiting with
      | none, packet :: rest =>
          { state with waiting := rest, inService := some packet }
      | _, _ => state

/--
Executable tiny-queue run used only for permanent counterexample data, corresponding to one call
each of `queued_arrival` and `switch_tx_ready_with` in `executor/src/scalar/switch.rs`.
-/
def runTinyQueue
    (initial : TinyQueueState)
    (events : List TinyQueueEvent) : TinyQueueState :=
  events.foldl tinyQueueStep initial

/--
Capacity-one initial queue used by both counterexample shapes, mirroring a full TailDrop queue just
before `queued_arrival` in `executor/src/scalar/switch.rs`.
-/
def queueCounterexampleInitial : TinyQueueState :=
  { capacity := 1
    waiting := [12]
    inService := none
    accepted := []
    dropped := [] }

/-- Unused source-host bookkeeping in the concrete heterogeneous countermodel. -/
def queueCounterexampleSourceState : TinyQueuePrivateState :=
  { capacity := 0
    accepted := []
    dropped := [] }

/-- Initial switch bookkeeping; its authoritative FIFO is exposed separately in `RoleState`. -/
def queueCounterexamplePrivateState : TinyQueuePrivateState :=
  { capacity := 1
    accepted := []
    dropped := [] }

/--
Canonical Rust order: the earlier arrival observes a full queue before the later service-start
decision (`event_phase` in `executor/src/event.rs`).
-/
def queueCounterexampleCanonicalOrder : List TinyQueueEvent :=
  [.remoteArrival 21, .txReady]

/--
Unsound order: a reordered service choice frees the slot before the arrival, contrary to the
order in which Rust calls `queued_arrival` and `switch_tx_ready_with` in
`executor/src/scalar/switch.rs`.
-/
def queueCounterexampleUnsoundOrder : List TinyQueueEvent :=
  [.txReady, .remoteArrival 21]

/--
Concrete event metadata placing the queue arrival before the actual service-start decision, as
required by `event_phase` in `executor/src/event.rs`.
-/
def queueCounterexampleArrival : Event :=
  { key :=
      { timeNs := 5, phase := eventPhase .remoteArrival
        originNode := 0, originSeq := 0 }
    target := 1
    kind := .remoteArrival
    payload := 21 }

/--
Concrete later `TxReady` decision point, matching `switch_tx_ready_with` in
`executor/src/scalar/switch.rs`.
-/
def queueCounterexampleReady : Event :=
  { key :=
      { timeNs := 10, phase := eventPhase .txReady
        originNode := 1, originSeq := 0 }
    target := 1
    kind := .txReady
    payload := 12 }

/--
Post-exchange start queue of the fixture: the remote arrival is already merged
before the round, matching the exchange at the end of `execute_rounds` in
`executor/src/safe_horizon.rs`.
-/
def queueCounterexampleStartPending : List Event :=
  [queueCounterexampleArrival, queueCounterexampleReady]

/-- Constant role-indexed state family for the concrete modeled queue counterexample. -/
abbrev TinyQueueStateFamily : StateFamily :=
  fun _ => TinyQueuePrivateState

/-- Immutable descriptor data for the two concrete packet IDs. -/
def queueCounterexampleDescriptor (payload : PayloadId) : PacketIdentity :=
  { id := payload
    flow := 0
    sizeBytes := 1
    kind := .data }

/--
Positive owned fixture entry whose aggregate compatibility count is derived from its owner list.
-/
def queueCounterexampleEntry
    (payload : PayloadId)
    (references : Nat := 1) : PacketStoreEntry :=
  { descriptor := queueCounterexampleDescriptor payload
    owners :=
      (List.range references).map fun index =>
        .pendingEvent
          { timeNs := payload
            phase := 0
            originNode := 0
            originSeq := index } }

/-- Owned-store fixture entry with explicitly supplied provenance. -/
def ownedReferenceFixtureEntry
    (payload : PayloadId)
    (owners : List ReferenceOwner) : PacketStoreEntry :=
  { descriptor := queueCounterexampleDescriptor payload, owners }

/--
Concrete heterogeneous image whose canonical initial queue is exactly the two counterexample
events. The source host supplies the remote event's origin; the switch owns the finite-capacity
queue under test, and the terminal host completes the switch's declared route. The incoming
channel satisfies the route check of an initial `RemoteArrival` (`validate_events` in
`executor/src/validate.rs`). Packet IDs 12 and 21 belong to source LP 0 under the three-node
allocation rule (`PayloadId::from_node_sequence` in `executor/src/event.rs`), and the unused third
link lets terminal host 2 name an egress that it owns.
-/
def queueCounterexampleImage : SimulationImage TinyQueueStateFamily :=
  { stopTimeNs := 11
    nodes :=
      [ { id := 0, kind := .host, stateSlot := 0 },
        { id := 1, kind := .switch, stateSlot := 0 },
        { id := 2, kind := .host, stateSlot := 1 } ]
    stateArena := fun kind =>
      match kind with
      | .host =>
          [ { privateState := queueCounterexampleSourceState
              serviceQueue := []
              committedService := [] },
            { privateState := queueCounterexampleSourceState
              serviceQueue := []
              committedService := [] } ]
      | .switch =>
          [ { privateState := queueCounterexamplePrivateState
              serviceQueue := [12]
              committedService := [] } ]
    links :=
      [ { id := 0
          source := 0
          physicalTarget := 1
          rateBps := 8_000_000_000
          propagationNs := 4 },
        { id := 1
          source := 1
          physicalTarget := 2
          rateBps := 8_000_000_000
          propagationNs := 0 },
        { id := 2
          source := 2
          physicalTarget := 0
          rateBps := 8_000_000_000
          propagationNs := 0 } ]
    channels :=
      [ { source := 0
          target := 1
          link := 0
          eventKind := .remoteArrival
          minDelayNs := 5 },
        { source := 1
          target := 2
          link := 1
          eventKind := .remoteArrival
          minDelayNs := 1 } ]
    initialEvents := queueCounterexampleStartPending
    packetIdentity := queueCounterexampleDescriptor
    initialPacketStore := fun node =>
      if node = 1 then
        [ownedReferenceFixtureEntry 12
            [.pendingEvent queueCounterexampleReady.key, .queueEntry 1 12],
          ownedReferenceFixtureEntry 21
            [.pendingEvent queueCounterexampleArrival.key]]
      else
        []
    initialNextOriginSeq := fun _ => 1
    payloadBytes := fun _ => 1 }

/--
Executable owned-store order regression. Distinct descriptor acquisitions have the same derived
counted store, exact-owner releases commute, and acquisition commutes with a foreign-owner release.
The same owner's acquire/release remains sequenced by its lifecycle.
-/
def descriptorStoreOrderIndependenceCheck : Bool :=
  let r1 : OwnedPacketReference :=
    { descriptor := queueCounterexampleDescriptor 1
      owner := .queueEntry 0 1 }
  let r3 : OwnedPacketReference :=
    { descriptor := queueCounterexampleDescriptor 3
      owner := .queueEntry 0 3 }
  let acquired1 : OwnedPacketReference :=
    { descriptor := queueCounterexampleDescriptor 1
      owner := .inService 0 1 }
  let released1 : OwnedPacketReference :=
    { descriptor := queueCounterexampleDescriptor 1
      owner := .queueEntry 0 1 }
  let releasedService1 : OwnedPacketReference :=
    { descriptor := queueCounterexampleDescriptor 1
      owner := .inService 0 1 }
  let r5 : OwnedPacketReference :=
    { descriptor := queueCounterexampleDescriptor 5
      owner := .queueEntry 0 5 }
  let e1 := ownedReferenceFixtureEntry 1 [r1.owner]
  let e1Shared :=
    ownedReferenceFixtureEntry 1 [released1.owner, releasedService1.owner]
  let e3 := ownedReferenceFixtureEntry 3 [r3.owner]
  let e5 := ownedReferenceFixtureEntry 5 [r5.owner]
  decide (
    deriveCountedPacketStore
        (acquireOwnedReference r3 (acquireOwnedReference r1 [])) =
      deriveCountedPacketStore
        (acquireOwnedReference r1 (acquireOwnedReference r3 [])) ∧
      releaseOwnedReference r5 (releaseOwnedReference r1 [e1, e3, e5]) =
        releaseOwnedReference r1 (releaseOwnedReference r5 [e1, e3, e5]) ∧
      releaseOwnedReference releasedService1
          (releaseOwnedReference released1 [e1Shared]) =
        releaseOwnedReference released1
          (releaseOwnedReference releasedService1 [e1Shared]) ∧
      acquireOwnedReference acquired1
          (releaseOwnedReference released1 [e1]) =
        releaseOwnedReference released1
          (acquireOwnedReference acquired1 [e1]) ∧
      releaseOwnedReference r1 (acquireOwnedReference r1 []) = [])

/--
Canonical owned stores are independent of owner-disjoint acquisition/release order.
-/
def DescriptorStoreOrderIndependenceWitness : Prop :=
  descriptorStoreOrderIndependenceCheck = true

/--
The exact events `b`, `p`, `a` and `c` of a round that once broke reference counting. Queue and
in-service ownership follows `serve` and `switch_tx_complete` in `executor/src/scalar/switch.rs`;
CPU emissions and exchange ownership follow `drain_with_mode` and `merge_envelopes` in
`executor/src/cpu.rs`.
-/
def referenceCountBEvent : Event :=
  { key := { timeNs := 1, phase := 0, originNode := 0, originSeq := 0 }
    target := 0
    kind := .packetArrival
    payload := 12 }

def referenceCountPEvent : Event :=
  { key := { timeNs := 2, phase := 2, originNode := 1, originSeq := 0 }
    target := 1
    kind := .txReady
    payload := 12 }

def referenceCountAEvent : Event :=
  { key := { timeNs := 3, phase := 0, originNode := 1, originSeq := 2 }
    target := 2
    kind := .remoteArrival
    payload := 12 }

def referenceCountCEvent : Event :=
  { key := { timeNs := 4, phase := 1, originNode := 1, originSeq := 1 }
    target := 1
    kind := .txComplete
    payload := 12 }

def referenceCountPChildren : List Event :=
  [referenceCountCEvent, referenceCountAEvent]

def referenceCountRoundOneBounds : BoundFamily :=
  fun node => if node = 0 then 1 else 3

def referenceCountRoundOneLPOrder : List NodeId :=
  [1, 0, 2]

def referenceCountRoundTwoBounds : BoundFamily :=
  fun _ => 5

def referenceCountRoundTwoLPOrder : List NodeId :=
  [2, 1, 0]

private def applyReferenceCountBpacEvent
    (event : Event)
    (stores : NodeId → List PacketStoreEntry) :
    NodeId → List PacketStoreEntry :=
  if event = referenceCountPEvent then
    fun node =>
      installChildDescriptorsFor queueCounterexampleImage node referenceCountPChildren
        (if node = event.target then
          acquireOwnedReference
            (ownedInServiceReference queueCounterexampleImage node event.payload)
            (releaseOwnedReference
              (ownedQueueReference queueCounterexampleImage node event.payload)
              (releaseOwnedReference
                (ownedEventReference queueCounterexampleImage event)
                (stores node)))
        else
          stores node)
  else
    fun node =>
      if node = event.target then
        let afterEvent :=
          releaseOwnedReference
            (ownedEventReference queueCounterexampleImage event)
            (stores node)
        if event = referenceCountCEvent then
          releaseOwnedReference
            (ownedInServiceReference queueCounterexampleImage node event.payload)
            afterEvent
        else
          afterEvent
      else
        stores node

/--
Executable owned equality regression for the former countermodel. Before `p`, B holds `b`; S holds
the `p` future and queue residency. CPU emission transfers queue residency to in-service and leaves
three holds at S (in-service, local `c`, outbound-envelope `a`); exchange moves the envelope owner
to A's exact pending-event owner, yielding the same stores as scalar immediate target installation.
Canonical `[b,p,a,c]` and round order `[p,a,c,b]` then consume exactly the same references and
finish with identical empty per-LP stores. Round one retains bounds B↦1/S↦3/A↦3 and LP order S/B/A;
round two retains bound 5 and order A/S/B.
The modeled Rust functions are `serve` and `switch_tx_complete` in
`executor/src/scalar/switch.rs`, and `drain_with_mode` and `merge_envelopes` in
`executor/src/cpu.rs`.
-/
def referenceCountBpacCommutativityCheck : Bool :=
  let initialStores : NodeId → List PacketStoreEntry :=
    fun node =>
      if node = 0 then
        [ownedReferenceFixtureEntry 12
          [(ownedEventReference queueCounterexampleImage referenceCountBEvent).owner]]
      else if node = 1 then
        [ownedReferenceFixtureEntry 12
          [(ownedEventReference queueCounterexampleImage referenceCountPEvent).owner,
           (ownedQueueReference queueCounterexampleImage 1 12).owner]]
      else
        []
  let runFrom :
      (NodeId → List PacketStoreEntry) →
        List Event → (NodeId → List PacketStoreEntry) :=
    fun stores (order : List Event) =>
      order.foldl
        (fun stores event => applyReferenceCountBpacEvent event stores)
        stores
  let scalarAfterP :=
    applyReferenceCountBpacEvent referenceCountPEvent initialStores
  let roundAfterPEmission : NodeId → List PacketStoreEntry :=
    fun node =>
      if node = referenceCountPEvent.target then
        holdEmittedChildReferences queueCounterexampleImage node referenceCountPChildren
          (acquireOwnedReference
            (ownedInServiceReference queueCounterexampleImage node
              referenceCountPEvent.payload)
            (releaseOwnedReference
              (ownedQueueReference queueCounterexampleImage node
                referenceCountPEvent.payload)
              (releaseOwnedReference
                (ownedEventReference queueCounterexampleImage referenceCountPEvent)
                (initialStores node))))
      else
        initialStores node
  let remoteEnvelope : RemoteEnvelope :=
    { source := referenceCountPEvent.target
      event := referenceCountAEvent
      packet := (queueCounterexampleDescriptor referenceCountAEvent.payload).toDescriptor false }
  let roundAfterExchange : NodeId → List PacketStoreEntry :=
    fun node =>
      installRemoteEnvelopesFor node [remoteEnvelope]
        (consumeRemoteEnvelopesFor node [remoteEnvelope] (roundAfterPEmission node))
  let canonical := runFrom initialStores
    [referenceCountBEvent, referenceCountPEvent, referenceCountAEvent, referenceCountCEvent]
  let round := runFrom roundAfterExchange
    [referenceCountAEvent, referenceCountCEvent, referenceCountBEvent]
  decide (
    referenceCountPChildren = [referenceCountCEvent, referenceCountAEvent] ∧
      referenceCountRoundOneLPOrder = [1, 0, 2] ∧
      referenceCountRoundTwoLPOrder = [2, 1, 0] ∧
      ¬ belowBound referenceCountRoundOneBounds referenceCountBEvent ∧
      belowBound referenceCountRoundOneBounds referenceCountPEvent ∧
      ¬ belowBound referenceCountRoundOneBounds referenceCountAEvent ∧
      ¬ belowBound referenceCountRoundOneBounds referenceCountCEvent ∧
      belowBound referenceCountRoundTwoBounds referenceCountBEvent ∧
      belowBound referenceCountRoundTwoBounds referenceCountPEvent ∧
      belowBound referenceCountRoundTwoBounds referenceCountAEvent ∧
      belowBound referenceCountRoundTwoBounds referenceCountCEvent ∧
      descriptorReferenceCount 12 (roundAfterPEmission 0) = 1 ∧
      descriptorReferenceCount 12 (roundAfterPEmission 1) = 3 ∧
      descriptorReferenceCount 12 (roundAfterPEmission 2) = 0 ∧
      descriptorReferenceCount 12 (roundAfterExchange 0) = 1 ∧
      descriptorReferenceCount 12 (roundAfterExchange 1) = 2 ∧
      descriptorReferenceCount 12 (roundAfterExchange 2) = 1 ∧
      ([0, 1, 2] : List NodeId).map scalarAfterP =
        ([0, 1, 2] : List NodeId).map roundAfterExchange ∧
      ([0, 1, 2] : List NodeId).map canonical =
        ([0, 1, 2] : List NodeId).map round ∧
      (([0, 1, 2] : List NodeId).all fun node => (canonical node).isEmpty) = true)

theorem referenceCountBpacCommutativity :
    referenceCountBpacCommutativityCheck = true := by
  decide

theorem reversedDescriptorStoreCountermodel_incoherent :
    ¬ DescriptorStoreCoherent queueCounterexampleImage
      [queueCounterexampleEntry 5, queueCounterexampleEntry 1] := by
  simp [DescriptorStoreCoherent, DescriptorStoreSorted,
    queueCounterexampleImage, queueCounterexampleEntry, queueCounterexampleDescriptor]

/--
Embedding the reversed descriptor store at the switch LP violates the machine invariant required
at every post-exchange round boundary.
-/
theorem reversedDescriptorStoreCountermodel_not_wellFormed
    (machine : MachineState TinyQueueStateFamily)
    (hstore :
      machine.packetStore
          { id := 1, kind := .switch, stateSlot := 0 } =
        [queueCounterexampleEntry 5, queueCounterexampleEntry 1]) :
    ¬ MachineWellFormed queueCounterexampleImage machine := by
  intro hwellFormed
  let node : NodeDescriptor :=
    { id := 1, kind := .switch, stateSlot := 0 }
  have hnode : node ∈ queueCounterexampleImage.nodes := by
    simp [node, queueCounterexampleImage]
  have hcoherent := hwellFormed.2.2.2.2.1 node hnode
  have hstore' :
      machine.packetStore node =
        [queueCounterexampleEntry 5, queueCounterexampleEntry 1] := by
    simpa [node] using hstore
  rw [hstore'] at hcoherent
  exact reversedDescriptorStoreCountermodel_incoherent hcoherent

/-- The reversed-store round countermodel cannot be a valid post-exchange start. -/
theorem reversedDescriptorStoreCountermodel_not_postExchangeStart
    (round : RoundState TinyQueueStateFamily)
    (hstore :
      round.machine.packetStore
          { id := 1, kind := .switch, stateSlot := 0 } =
        [queueCounterexampleEntry 5, queueCounterexampleEntry 1]) :
    ¬ PostExchangeStart queueCounterexampleImage round := by
  intro hstart
  exact
    reversedDescriptorStoreCountermodel_not_wellFormed
      round.machine hstore hstart.2.1

/-- Role-correct initial state selected through the concrete image's state arenas. -/
def queueCounterexampleLocalState
    (node : NodeDescriptor) : RoleState TinyQueueStateFamily node.kind :=
  match node.kind with
  | .host =>
      { privateState := queueCounterexampleSourceState
        serviceQueue := []
        committedService := [] }
  | .switch =>
      { privateState := queueCounterexamplePrivateState
        serviceQueue := [12]
        committedService := [] }

/--
Packet selected at `TxReady`. The FIFO reads only the observable queue and ledger.
-/
def tinyQueueSelectedPacket
    (state : RoleState TinyQueueStateFamily kind) : Option PayloadId :=
  match state.committedService with
  | _ :: _ => none
  | [] => state.serviceQueue.head?

/-- The one service decision introduced by a successful tiny `TxReady`, if any. -/
def tinyQueueDecisions
    (node : NodeDescriptor)
    (event : Event) : Option PayloadId → List ServiceDecision
  | some packet =>
      [ { node := node.id
          decisionKey := event.key
          packet
          committedNonPreemptively := true } ]
  | none => []

/--
The FIFO fixture's successful service start emits completion first and remote arrival second, with
both children carrying the selected packet as in `Suffix::emit` in
`executor/src/scalar/pfc/egress.rs`. The concrete switch sends remotely to terminal host 2;
the unused host cases remain local so the total contract sketch stays role-correct.
-/
def tinyQueueServiceChildren
    (node : NodeDescriptor)
    (event : Event) : Option PayloadId → List Event
  | none => []
  | some packet =>
      let remoteTarget := if node.id = 1 then 2 else node.id
      [ { key :=
            { timeNs := event.key.timeNs + 1
              phase := eventPhase .txComplete
              originNode := node.id
              originSeq := 1 }
          target := node.id
          kind := .txComplete
          payload := packet },
        { key :=
            { timeNs := event.key.timeNs + 1
              phase := eventPhase .remoteArrival
              originNode := node.id
              originSeq := 2 }
          target := remoteTarget
          kind := .remoteArrival
          payload := packet } ]

/-- Arrival effect: a full queue drops the packet. -/
def tinyQueueArrivalState
    (state : RoleState TinyQueueStateFamily kind)
    (packet : PayloadId) : RoleState TinyQueueStateFamily kind :=
  let privateState := state.privateState
  let serviceQueue := state.serviceQueue
  if privateState.capacity ≠ 0 ∧ privateState.capacity ≤ serviceQueue.length then
    { privateState :=
        { privateState with dropped := privateState.dropped ++ [packet] }
      serviceQueue
      committedService := state.committedService }
  else
    { privateState :=
        { privateState with accepted := privateState.accepted ++ [packet] }
      serviceQueue := serviceQueue ++ [packet]
      committedService := state.committedService }

/-- Service-start effect for the selected packet. -/
def tinyQueueReadyState
    (selected : Option PayloadId)
    (state : RoleState TinyQueueStateFamily kind) :
    RoleState TinyQueueStateFamily kind :=
  match selected with
  | none => state
  | some packet =>
      { privateState := state.privateState
        serviceQueue := state.serviceQueue.erase packet
        committedService := [packet] }

/-- Complete transition result of the FIFO. -/
def tinyQueueTransitionResult
    (node : NodeDescriptor)
    (event : Event)
    (state : RoleState TinyQueueStateFamily node.kind) :
    TransitionResult TinyQueueStateFamily node.kind :=
  let selected :=
    if event.kind = .txReady then tinyQueueSelectedPacket state else none
  let nextState :=
    match event.kind with
    | .remoteArrival => tinyQueueArrivalState state event.payload
    | .txReady => tinyQueueReadyState selected state
    | .txComplete =>
        { state with
          committedService := state.committedService.erase event.payload }
    | .packetArrival | .retransmissionTimeout | .pacingTimer => state
  { nextState
    children := tinyQueueServiceChildren node event selected
    packetReferenceIncrements :=
      stateReferenceIncrements queueCounterexampleImage node state nextState
    packetReferenceConsumptions :=
      eventPacketReferences queueCounterexampleImage event ++
        stateReferenceConsumptions queueCounterexampleImage node state nextState
    summaryDelta := RunSummary.zero
    observedPackets := []
    departures := []
    arrivals := []
    decisions := tinyQueueDecisions node event selected }

/--
Executable owned-form regression for the former packet-lifetime removal race. A pending-event
release commutes with acquisition of the distinct envelope owner, both exact holds are available,
and a duplicated event-owner release is rejected.
-/
def packetLifetimeRemovalRaceRejectedCheck : Bool :=
  let payload : PayloadId := 12
  let descriptor := queueCounterexampleDescriptor payload
  let node : NodeDescriptor :=
    { id := 2, kind := .host, stateSlot := 1 }
  let event : Event :=
    { key :=
        { timeNs := 20, phase := eventPhase .remoteArrival
          originNode := 1, originSeq := 2 }
      target := node.id
      kind := .remoteArrival
      payload }
  let envelope : RemoteEnvelope :=
    { source := 1, event, packet := descriptor.toDescriptor false }
  let state := queueCounterexampleLocalState node
  let eventReference := ownedEventReference queueCounterexampleImage event
  let envelopeReference := ownedEnvelopeReference envelope
  let consumption := tinyQueueTransitionResult node event state
  let underConsumption :=
    { consumption with
      packetReferenceConsumptions := [eventReference, eventReference] }
  let held :=
    [ownedReferenceFixtureEntry payload [eventReference.owner]]
  let envelopeHeld :=
    [ownedReferenceFixtureEntry payload [envelopeReference.owner]]
  let consumeThenIncrement :=
    acquireOwnedReference envelopeReference
      (releaseOwnedReference eventReference held)
  let incrementThenConsume :=
    releaseOwnedReference eventReference
      (acquireOwnedReference envelopeReference held)
  decide (consumeThenIncrement = incrementThenConsume) &&
    decide (envelope.packet =
      (queueCounterexampleImage.packetIdentity envelope.event.payload).toDescriptor envelope.event.ecnMarked) &&
    decide (PacketReferencesHeld [eventReference] held) &&
    decide (PacketReferencesHeld [envelopeReference] envelopeHeld) &&
    decide (ReferenceConsumptionsValid
      queueCounterexampleImage node event state consumption held) &&
    decide (¬ ReferenceConsumptionsValid
      queueCounterexampleImage node event state underConsumption held)

/--
The former removal race commutes, while duplicate release of one structural owner remains
impossible.
-/
def PacketLifetimeRemovalRaceRejectedShape : Prop :=
  packetLifetimeRemovalRaceRejectedCheck = true

/--
The witness rejects an attempt to consume and reacquire another event’s holds. Event e2
owns payload 12 and changes no queue or in-service residency, while its forged effects name the
payload-99 completion and envelope holds created by e1. Aggregate source counts permit the update;
the owned lifecycle delta must reject it structurally.
-/
def referenceProvenanceLaundererRejectedCheck : Bool :=
  let node : NodeDescriptor :=
    { id := 1, kind := .host, stateSlot := 1 }
  let e1 : Event :=
    { key :=
        { timeNs := 1, phase := eventPhase .txReady
          originNode := 1, originSeq := 0 }
      target := node.id
      kind := .txReady
      payload := 11 }
  let e2 : Event :=
    { key :=
        { timeNs := 2, phase := eventPhase .remoteArrival
          originNode := 1, originSeq := 1 }
      target := node.id
      kind := .remoteArrival
      payload := 12 }
  let completion : Event :=
    { key :=
        { timeNs := 10, phase := eventPhase .txComplete
          originNode := 1, originSeq := 2 }
      target := node.id
      kind := .txComplete
      payload := 99 }
  let remote : Event :=
    { key :=
        { timeNs := 10, phase := eventPhase .remoteArrival
          originNode := 1, originSeq := 3 }
      target := 2
      kind := .remoteArrival
      payload := 99 }
  let state : RoleState TinyQueueStateFamily .host :=
    { privateState := queueCounterexampleSourceState
      serviceQueue := []
      committedService := [] }
  let foreignCompletion :=
    ownedEventReference queueCounterexampleImage completion
  let foreignEnvelope :=
    ownedEnvelopeReference
      { source := node.id
        event := remote
        packet := (queueCounterexampleDescriptor remote.payload).toDescriptor false }
  let forged :=
    { tinyQueueTransitionResult node e2 state with
      packetReferenceIncrements := [foreignCompletion, foreignEnvelope]
      packetReferenceConsumptions := [foreignCompletion, foreignEnvelope] }
  let store :=
    [ownedReferenceFixtureEntry 12
      [(ownedEventReference queueCounterexampleImage e2).owner],
     ownedReferenceFixtureEntry 99
      [foreignCompletion.owner, foreignEnvelope.owner]]
  decide (e1 ≠ e2) &&
    decide (PacketReferencesHeld
      [foreignCompletion, foreignEnvelope] store) &&
    decide (¬ ReferenceConsumptionsValid
      queueCounterexampleImage node e2 state forged store)

/-- The ownership check rejects the forged consume-and-reacquire transition. -/
theorem referenceProvenanceLaundererRejected :
    referenceProvenanceLaundererRejectedCheck = true := by
  decide

/--
Executable regression for the former cross-LP observation-key countermodel. Two independent LPs
process distinct completion events but are given departure records with the first event's key.
The first transition is coherent, while the aliased second transition violates the
processed-event key binding.
-/
def aliasedObservationKeyRejectedCheck : Bool :=
  let firstNode : NodeDescriptor :=
    { id := 0, kind := .host, stateSlot := 0 }
  let secondNode : NodeDescriptor :=
    { id := 2, kind := .host, stateSlot := 1 }
  let initial : RoleState TinyQueueStateFamily .host :=
    { privateState := queueCounterexampleSourceState
      serviceQueue := []
      committedService := [12, 21] }
  let firstEvent : Event :=
    { key :=
        { timeNs := 5, phase := eventPhase .txComplete
          originNode := 0, originSeq := 0 }
      target := 0
      kind := .txComplete
      payload := 12 }
  let secondEvent : Event :=
    { key :=
        { timeNs := 6, phase := eventPhase .txComplete
          originNode := 2, originSeq := 0 }
      target := 2
      kind := .txComplete
      payload := 21 }
  let firstResult :=
    { tinyQueueTransitionResult firstNode firstEvent initial with
      departures :=
        [ { eventKey := firstEvent.key
            departure := { payload := 12, timeNs := firstEvent.key.timeNs } } ] }
  let aliasedSecondResult :=
    { tinyQueueTransitionResult secondNode secondEvent initial with
      departures :=
        [ { eventKey := firstEvent.key
            departure := { payload := 21, timeNs := secondEvent.key.timeNs } } ] }
  decide (
    firstEvent.key ≠ secondEvent.key ∧
      ObservationRecordsUseEventKey firstEvent firstResult ∧
      ¬ ObservationRecordsUseEventKey secondEvent aliasedSecondResult)

/--
Executable check for the unsound intra-round reversal of the finite-capacity handlers
`queued_arrival` and `switch_tx_ready_with` in `executor/src/scalar/switch.rs`.
-/
def unsoundReorderingCounterexampleCheck : Bool :=
  decide (
    runTinyQueue queueCounterexampleInitial queueCounterexampleCanonicalOrder ≠
      runTinyQueue queueCounterexampleInitial queueCounterexampleUnsoundOrder)

/--
Unsound intra-round reordering shape: reversing a capacity-sensitive arrival and service decision
changes state and observations. It violates the conservative same-queue conflict order required by
the handlers `queued_arrival` and `switch_tx_ready_with` in `executor/src/scalar/switch.rs`.
-/
def UnsoundReorderingCounterexampleShape : Prop :=
  unsoundReorderingCounterexampleCheck = true

end DaysExecutor
