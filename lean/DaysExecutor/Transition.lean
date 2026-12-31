import DaysExecutor.Image

namespace DaysExecutor

/--
Constant-space result counters mirroring every field of `RunSummary` in
`executor/src/scalar.rs`.
-/
structure RunSummary where
  sourcedPackets : Nat
  sourcedBytes : Nat
  departedPackets : Nat
  departedBytes : Nat
  admittedPackets : Nat
  admittedBytes : Nat
  receivedPackets : Nat
  receivedBytes : Nat
  droppedPackets : Nat
  droppedBytes : Nat
  feedbackPackets : Nat
  feedbackBytes : Nat
  deriving DecidableEq, Repr

/-- Zero accumulated output before the first transition. -/
def RunSummary.zero : RunSummary where
  sourcedPackets := 0
  sourcedBytes := 0
  departedPackets := 0
  departedBytes := 0
  admittedPackets := 0
  admittedBytes := 0
  receivedPackets := 0
  receivedBytes := 0
  droppedPackets := 0
  droppedBytes := 0
  feedbackPackets := 0
  feedbackBytes := 0

/-- Checked-success-path counter accumulation corresponding to CPU result assembly. -/
def RunSummary.add (left right : RunSummary) : RunSummary where
  sourcedPackets := left.sourcedPackets + right.sourcedPackets
  sourcedBytes := left.sourcedBytes + right.sourcedBytes
  departedPackets := left.departedPackets + right.departedPackets
  departedBytes := left.departedBytes + right.departedBytes
  admittedPackets := left.admittedPackets + right.admittedPackets
  admittedBytes := left.admittedBytes + right.admittedBytes
  receivedPackets := left.receivedPackets + right.receivedPackets
  receivedBytes := left.receivedBytes + right.receivedBytes
  droppedPackets := left.droppedPackets + right.droppedPackets
  droppedBytes := left.droppedBytes + right.droppedBytes
  feedbackPackets := left.feedbackPackets + right.feedbackPackets
  feedbackBytes := left.feedbackBytes + right.feedbackBytes

/-- Remote-arrival outcome mirroring `ArrivalDisposition` in `executor/src/scalar.rs`. -/
inductive ArrivalDisposition where
  | admitted
  | dropped
  | delivered
  | feedback
  | trimmed
  deriving DecidableEq, Repr, Ord

/-- Completed transmission record mirroring `PacketDeparture` in `executor/src/scalar.rs`. -/
structure PacketDeparture where
  payload : PayloadId
  timeNs : Nat
  deriving DecidableEq, Repr

/-- Processed remote-arrival record mirroring `PacketArrivalObservation` in
`executor/src/scalar.rs`. -/
structure PacketArrivalObservation where
  payload : PayloadId
  timeNs : Nat
  disposition : ArrivalDisposition
  deriving DecidableEq, Repr

/-- Internal canonical key retained while normalizing a departure result. -/
structure RecordedDeparture where
  eventKey : EventKey
  departure : PacketDeparture
  deriving DecidableEq, Repr

/-- Internal canonical key retained while normalizing an arrival result. -/
structure RecordedArrival where
  eventKey : EventKey
  arrival : PacketArrivalObservation
  deriving DecidableEq, Repr

/--
Proof metadata for one state-dependent, committed service selection corresponding to a `TxReady`
handler (`host_tx_ready` in `executor/src/scalar/host.rs`, `switch_tx_ready_with` in
`executor/src/scalar/switch.rs`). Completeness is stated separately, so an implementation cannot
omit a selection from this trace.
-/
structure ServiceDecision where
  node : NodeId
  decisionKey : EventKey
  packet : PayloadId
  committedNonPreemptively : Bool
  deriving DecidableEq, Repr

/--
Abstract result of one role-correct run-to-completion handler, including explicit owned-reference
acquisitions and releases beyond separately derived child ownership, summary, and observation
effects accumulated by `TransitionState::dispatch_inner` and assembled by
`TransitionState::finish` in `executor/src/scalar.rs`. The owners expose the exact pending event,
queue residency, or in-service slot changed by the handler; remote child envelopes are derived
from `children`.
-/
structure TransitionResult (State : StateFamily) (kind : NodeKind) where
  nextState : RoleState State kind
  children : List Event
  packetReferenceIncrements : List OwnedPacketReference
  packetReferenceConsumptions : List OwnedPacketReference
  summaryDelta : RunSummary
  observedPackets : List PacketDescriptor
  departures : List RecordedDeparture
  arrivals : List RecordedArrival
  decisions : List ServiceDecision
  /-- The sender requests eager removal by identity, never by queue position
  (`SupersededTimer` in `executor/src/scalar.rs`, `commit` in `executor/src/scalar/tcp.rs`,
  `supersede` in `executor/src/scalar/host.rs`). -/
  supersededTimer : Option ArmedTimer := none

/-- The feedback flow's own re-arm emits exactly one carrier of the next identity.
Ordinary RoCE feedback can only re-arm an outstanding QP (qp::acknowledge).
A Falcon reply can also bring its first deadline into range (falcon::settle). -/
def timerScheduleMatches (host : NodeId) (old next : Option ArmedTimer)
    (timers : List Event) (firstRoce : Option ArmedTimer := none) : Bool :=
  match next, timers with
  | none, [] => true
  | some timer, [child] =>
      let allowed := match old, timer.token with
        | none, .roce _ => firstRoce == some timer
        | none, .tcp _ => true
        | some previous, _ => previous.token.canRearm timer.token
      allowed && decide (timer.carries host child)
  | _, _ => false

/-- On a completing ACK, every released TCP stage arms one newly queued attempt
(`activate_ready_collectives`, `install_tcp_attempts` and `issue_tcp` in
`executor/src/scalar/host.rs`).
The other arms after dispatch are exactly the earlier ones plus these carriers.
Table order is immaterial. Imported timeouts do not count as emissions. -/
def releasedTcpTimersMatch (image : SimulationImage State) (node : NodeDescriptor)
    (before after : RoleState State node.kind) (parentFlow : FlowId) (timers : List Event) : Bool :=
  let others := fun s => (image.armedTimers node s).filter fun entry => entry.1 != parentFlow
  let released := timers.map fun child =>
    ((image.packetIdentity child.payload).flow, ArmedTimer.mk (.tcp child.payload) child.key.timeNs)
  decide ((others after).Perm (others before ++ released)) &&
    timers.all fun child =>
      let packet := image.packetIdentity child.payload
      let timer : ArmedTimer := ⟨.tcp child.payload, child.key.timeNs⟩
      decide (packet.kind = .data ∧ timer.carries node.id child ∧
        child.payload ∉ before.wireCopies ∧ child.payload ∈ after.serviceQueue ∧
        child.payload ∉ initialPayloadIds image ∧
        child.payload ∉ (image.armedTimers node before).map (fun entry => entry.2.token.payload))

/-- An active TCP attempt may have no packet left. When represented, it belongs
to its data flow and cannot alias a pinned RoCE token (`validate_generators` and
`validate_blocked_tcp_timer` in `executor/src/validate.rs`). A RoCE token stays pinned between
ticks (`share_all` in `executor/src/cpu/start.rs`). -/
def timerTokenOwned (image : SimulationImage State) (node : NodeDescriptor)
    (state : RoleState State node.kind) (flow : FlowId) : TimerToken → Bool
  | .roce id =>
    decide (id ∈ image.pinnedPayloads node.id ∧ (image.packetIdentity id).flow = flow ∧
      (image.packetIdentity id).kind = .rocePacingTimer)
  | .tcp id =>
    decide ((id ∈ initialPayloadIds image ∨ id ∈ state.wireCopies ∨
      id ∈ (image.tcpSegments node state).map (fun segment => segment.packet.id) ∨
      (image.tcpAttempt id).isSome = true) →
        (image.packetIdentity id).flow = flow ∧ (image.packetIdentity id).kind = .data)

/-- One timer per sender and one owner per attempt, even across different deadlines
(`validate_generators` in `executor/src/validate.rs`). -/
def senderTimersValid (image : SimulationImage State) (node : NodeDescriptor)
    (state : RoleState State node.kind) : Bool :=
  let timers := image.armedTimers node state
  decide (timers.map Prod.fst).Nodup &&
    decide (timers.map (fun entry => entry.2.token.payload)).Nodup &&
    timers.all fun entry => timerTokenOwned image node state entry.1 entry.2.token

/-- Exact cancellation interface for host feedback. A stale ACK leaves the timer
alone. A new ACK or fast retransmit (`progress` and `duplicate` in `executor/src/scalar/tcp.rs`)
or a non-stale RoCE ACK/NACK (`acknowledge` in `executor/src/scalar/qp.rs`) retires the old arm,
even when the new deadline and payload coincide. A Falcon reply can shorten the
timeout of a packet already in flight. Its deadline is clamped to now before
the stop check (`settle` in `executor/src/scalar/host/falcon.rs`). -/
def FeedbackTimerEffect (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) : Prop :=
  let packet := image.packetIdentity event.payload
  if node.kind = .host ∧ event.kind = .remoteArrival ∧ packet.kind = .feedback then
    let old := image.armedTimer node state packet.flow
    let next := image.armedTimer node result.nextState packet.flow
    let emitted := result.children.filter fun child => child.kind == .retransmissionTimeout
    let sender := image.tickSenders.lookup packet.flow
    let firstRoce : Option ArmedTimer := match sender with
      | some (.falcon token dueNs) =>
        if event.target = node.id ∧ timerTokenOwned image node state packet.flow (.roce token) = true ∧
            (∀ d ∈ (dueNs node state).toList, image.stopTimeNs < d) then next else none
      | _ => none
    (match sender with
     | some (.falcon token dueNs) =>
       let due := (dueNs node result.nextState).map (max event.key.timeNs)
       next = (due.filter (· ≤ image.stopTimeNs)).map (fun d => ⟨.roce token, d⟩) ∧
         ∀ child ∈ emitted, event.key.timeNs < child.key.timeNs ∨
           (event.key.timeNs = child.key.timeNs ∧ ∃ timer ∈ next.toList, timer.carries node.id child)
     | _ => ∀ child ∈ emitted, event.key.timeNs < child.key.timeNs) ∧
      releasedTcpTimersMatch image node state result.nextState packet.flow
        (if next.isSome then [] else emitted) = true ∧
      if old = next ∧ emitted = [] then result.supersededTimer = none
      else result.supersededTimer = old ∧
        timerScheduleMatches node.id old next (if next.isSome then emitted else []) firstRoce = true
  else result.supersededTimer = none

/--
All completions and exactly the service arrivals carry the decided payloads in order
(`host_tx_ready` in `executor/src/scalar/host.rs`, `Suffix::emit` in
`executor/src/scalar/pfc/egress.rs`). A RESUME may precede the service pair.
`OutOfBandChildrenValid` states the obligations of PFC frames and stage notifies.
-/
def ServiceDecisionChildrenMatch
    (image : SimulationImage State)
    (result : TransitionResult State kind) : Prop :=
  (result.children.filter fun child => child.kind = .txComplete).map Event.payload =
      result.decisions.map ServiceDecision.packet ∧
    (result.children.filter fun child =>
        child.kind = .remoteArrival ∧
          (image.packetIdentity child.payload).kind.deliveryLane = some .service).map Event.payload =
      result.decisions.map ServiceDecision.packet

/-- Exact bidirectional decision/child coverage is executable for finite transition results. -/
instance
    (image : SimulationImage State)
    (result : TransitionResult State kind) :
    Decidable (ServiceDecisionChildrenMatch image result) := by
  unfold ServiceDecisionChildrenMatch
  infer_instance

/-- A sender replaces its own arm. A host completion only wakes the card.
The next ready event can name the *previous* packet, so use the frame the
card actually committed (host_tx_ready and pair::build_frame). A BBR
departure instead queues a fresh retry at SND.UNA (sack::bbr::on_tick). Its
rule, like that of an ACK (`FeedbackTimerEffect`), does not ask who issued the
event or whether the timers of the host name different packets.
Only Falcon drops a replacement past the inclusive stop (falcon::settle). -/
def TickTimerEffect (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) : Prop :=
  match result.supersededTimer with
  | none => False
  | some old =>
    let pin := match old.token with
      | .roce p => p
      | .tcp _ => event.payload
    let flow := (image.packetIdentity pin).flow
    let next := image.armedTimer node result.nextState flow
    let emitted := result.children.filter fun child => child.kind == .retransmissionTimeout
    node.kind = .host ∧ event.target = node.id ∧
      timerTokenOwned image node state flow (.roce pin) = true ∧
      image.armedTimer node state flow = some old ∧
      releasedTcpTimersMatch image node state result.nextState flow [] = true ∧
      (∀ child ∈ emitted, event.key.timeNs < child.key.timeNs) ∧
      timerScheduleMatches node.id (some old) next emitted = true ∧
      ServiceDecisionChildrenMatch image result ∧
      match image.tickSenders.lookup flow, old.token with
      | some (.falcon token dueNs), .roce p =>
        event.kind = .txReady ∧ event.key.originNode = node.id ∧
        senderTimersValid image node state = true ∧
        senderTimersValid image node result.nextState = true ∧
        p = token ∧ old.deadlineNs ≤ image.stopTimeNs ∧
        (∃ frame ∈ result.nextState.committedService,
          result.decisions = [⟨node.id, event.key, frame, true⟩] ∧
          (image.packetIdentity frame).kind = .data ∧ (image.packetIdentity frame).flow = flow ∧
          frame ∉ state.wireCopies ∧ frame ∉ result.nextState.serviceQueue) ∧
        ∃ due ∈ (dueNs node result.nextState).toList,
          event.key.timeNs < due ∧ due ≠ old.deadlineNs ∧
          next = if due ≤ image.stopTimeNs then some ⟨.roce token, due⟩ else none
      | some (.bbr token window), .tcp attempt =>
        let (una, sent) := window node state
        event.kind = .pacingTimer ∧ event.payload = token ∧ result.decisions = [] ∧ una < sent ∧
        ∃ child ∈ emitted,
          (image.packetIdentity child.payload).kind = .data ∧
          (image.packetIdentity child.payload).flow = flow ∧
          image.tcpAttempt child.payload = some una ∧ child.payload ≠ attempt ∧
          child.payload ∉ state.wireCopies ∧ child.payload ∈ result.nextState.serviceQueue
      | _, _ => False

instance (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) :
    Decidable (TickTimerEffect image node event state result) := by
  unfold TickTimerEffect
  split
  · infer_instance
  · dsimp only
    split <;> split <;> infer_instance

/-- Successful queue-owner side of dispatch. Missing requests fail, just as in
`remove_superseded_timer` in `executor/src/scalar.rs`. Only an event still ahead of this LP can
be retired. -/
def TimerUpdateValid (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) (pending : List Event) : Prop :=
  let feedback := FeedbackTimerEffect image node event state result
  (if image.tickSenders.isEmpty then feedback
   else feedback ∨ TickTimerEffect image node event state result) ∧
    (cancelledTimer event result.supersededTimer pending).isSome =
      result.supersededTimer.isSome ∧
    ∀ stale ∈ (cancelledTimer event result.supersededTimer pending).toList, event.key < stale.key

instance (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) (pending : List Event) :
    Decidable (TimerUpdateValid image node event state result pending) := by
  unfold TimerUpdateValid FeedbackTimerEffect
  dsimp only
  cases image.tickSenders.lookup (image.packetIdentity event.payload).flow with
  | none => infer_instance
  | some sender => cases sender <;> infer_instance

theorem TimerUpdateValid.transfer {image : SimulationImage State} {node : NodeDescriptor}
    {event : Event} {state : RoleState State node.kind}
    {result : TransitionResult State node.kind} {before after : List Event}
    (h : TimerUpdateValid image node event state result before)
    (heq : cancelledTimer event result.supersededTimer before =
      cancelledTimer event result.supersededTimer after) :
    TimerUpdateValid image node event state result after := by
  unfold TimerUpdateValid
  rw [← heq]
  exact h

/--
Every full observation emitted by one handler carries the key of the event being processed. Rust
passes the key of the parent event to `departure` and `arrival` in
`executor/src/scalar/record.rs`, and both retain that exact key.
-/
def ObservationRecordsUseEventKey
    (event : Event)
    (result : TransitionResult State kind) : Prop :=
  (∀ record ∈ result.departures, record.eventKey = event.key) ∧
    (∀ record ∈ result.arrivals, record.eventKey = event.key)

/-- Observation provenance is executable for a concrete transition result. -/
instance
    (event : Event)
    (result : TransitionResult State kind) :
    Decidable (ObservationRecordsUseEventKey event result) := by
  unfold ObservationRecordsUseEventKey
  infer_instance

/--
Per-LP abstract transition relation. The `node` argument deliberately permits different LPs and
roles to use different code while retaining Rust's `(NodeKind, EventKind)` dispatch shape
(`TransitionState::dispatch_selected` in `executor/src/scalar.rs`).
-/
abbrev TransitionRelation (State : StateFamily) :=
  (node : NodeDescriptor) →
  (event : Event) →
  RoleState State node.kind →
  TransitionResult State node.kind →
  Prop

/--
Closed role/event support table mirroring `resolve_transition` in `executor/src/model.rs`.
-/
def roleSupports : NodeKind → EventKind → Prop
  | .host, _ => True
  | .switch, .packetArrival | .switch, .retransmissionTimeout | .switch, .pacingTimer => False
  | .switch, .txReady | .switch, .txComplete | .switch, .remoteArrival => True

@[simp] theorem host_supports_pacingTimer : roleSupports .host .pacingTimer := trivial

@[simp] theorem switch_does_not_support_pacingTimer : ¬ roleSupports .switch .pacingTimer :=
  id

/--
Determinism of each LP's abstract handler, matching the single-result dispatch of
`TransitionState::dispatch_selected` in `executor/src/scalar.rs`.
-/
def TransitionDeterministic
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state left right,
    transition node event state left →
    transition node event state right →
    left = right

/--
Role and target correctness of dispatched handlers, matching the checks of `dispatch_target` in
`executor/src/scalar.rs`.
-/
def TransitionRoleCorrect
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    event.target = node.id ∧ roleSupports node.kind event.kind

/--
Every generated child targets a declared LP whose closed role supports the child's event kind,
mirroring the check that `dispatch_target` in `executor/src/scalar.rs` makes when the child runs.
-/
def GeneratedEventsRoleCorrect
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children,
      ∃ target ∈ image.nodes,
        child.target = target.id ∧ roleSupports target.kind child.kind

/--
Every generated child strictly advances its complete parent key, mirroring
`TransitionState::insert_child` in `executor/src/scalar.rs`.
-/
def ChildrenAdvanceParent
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children, event.key < child.key

/--
Every child's key origin is the emitting LP, mirroring per-owner origin allocation by
`ChildEmission::emit` in `executor/src/scalar/switch.rs`.
-/
def ChildrenUseOwnerOrigin
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children, child.key.originNode = node.id

/--
Every generated child uses the canonical phase for its closed event kind, mirroring
`ChildEmission::emit` in `executor/src/scalar/switch.rs`.
-/
def ChildrenUseCanonicalPhase
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children, child.key.phase = eventPhase child.kind

/--
Children of one deterministic transition have unique keys, matching Rust's duplicate-key
diagnostic in `drain_lp_inner` in `executor/src/safe_horizon.rs`.
-/
def TransitionChildrenHaveUniqueKeys
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    UniqueEventKeys result.children

/-- Match the emitting LP, destination, event kind and descriptor-derived lane.
See `validate_events` in `executor/src/validate.rs` and `ChildEmission::emit` in
`executor/src/scalar/switch.rs`. -/
def ChannelCarries (image : SimulationImage State) (source : NodeId)
    (child : Event) (channel : RemoteChannel) : Prop :=
  channel.source = source ∧ channel.target = child.target ∧
    channel.eventKind = child.kind ∧
    some channel.lane = (image.packetIdentity child.payload).kind.deliveryLane

/--
Routed traffic uses the certified payload-size lower bound on its egress link
(`channel` in `executor/src/validate/channel.rs`, `host_tx_ready` in
`executor/src/scalar/host.rs`, `launch` in `executor/src/scalar/switch.rs`).
PFC uses exactly the validated reverse delay for 64 bytes (`deliver` in
`executor/src/scalar/pfc/threshold.rs`, `lane` in `executor/src/validate/pfc.rs`).
StageNotify uses the host-pair latency, without serializing the chunk (`delivery` in
`executor/src/scalar/stage.rs`, `validate_notify_timer` in `executor/src/validate.rs`).
The latter two lanes bypass ordinary service.
-/
def ChannelAdvance (image : SimulationImage State) (parent child : Event)
    (channel : RemoteChannel) : Prop :=
  match channel.lane with
  | .service =>
      ∃ link ∈ image.links, channel.link = link.id ∧ link.source = channel.source ∧
        channel.minDelayNs ≤ linkDelayNs link (image.wireBytes child) ∧
        parent.key.timeNs + channel.minDelayNs ≤ child.key.timeNs
  | .pfc _ | .stageNotify =>
      child.key.timeNs = parent.key.timeNs + channel.minDelayNs

instance (image : SimulationImage State) (parent child : Event) (channel : RemoteChannel) :
    Decidable (ChannelAdvance image parent child channel) := by
  unfold ChannelAdvance
  split <;> infer_instance

/-- Each of the three timing rules supplies the remote arrival lower bound. -/
theorem ChannelAdvance.lowerBound
    {image : SimulationImage State} {parent child : Event} {channel : RemoteChannel}
    (h : ChannelAdvance image parent child channel) :
    parent.key.timeNs + channel.minDelayNs ≤ child.key.timeNs := by
  unfold ChannelAdvance at h
  split at h
  · obtain ⟨_, _, _, _, _, hbound⟩ := h
    exact hbound
  all_goals exact Nat.le_of_eq h.symm

/--
One actual channel witnesses both coverage and timing. Channels with the same endpoint LPs
may describe different physical links and different lower bounds.
-/
def RemoteChildrenCertified (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (result : TransitionResult State node.kind) : Prop :=
  ∀ child ∈ result.children, child.target ≠ node.id →
    ∃ channel ∈ image.channels, ChannelCarries image node.id child channel ∧
      ChannelAdvance image event child channel

instance (image : SimulationImage State) (node : NodeDescriptor) (event : Event)
    (result : TransitionResult State node.kind) :
    Decidable (RemoteChildrenCertified image node event result) := by
  unfold RemoteChildrenCertified ChannelCarries
  infer_instance

def CertifiedBoundSoundness (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result → RemoteChildrenCertified image node event result

/--
PAUSE names the admitted packet's ingress and class. RESUME names those of the selected
packet, which may differ from the ready token (`arrive` and `start` in
`executor/src/scalar/pfc/egress.rs`).
-/
def PfcTrigger (image : SimulationImage State) (controller : NodeId)
    (header : PfcHeader) (flow : FlowId) (trigger : PayloadId) : Prop :=
  (image.packetIdentity trigger).kind.deliveryLane = some .service ∧
    (image.packetIdentity trigger).flow = flow ∧
    image.pfcIngress controller trigger = some (header.controlledLink, header.priority)

/-- A switch emits RESUME, then the selected packet's completion, then
its arrival. The cursor advances in that order, even if the arrival will
execute first (`publish` in `executor/src/scalar/pfc/egress.rs`). -/
def resumeServicePair (controller : NodeId) (packet : PayloadId) : List Event → Bool
  | [done, arrival] =>
    done.kind == .txComplete && done.target == controller && done.payload == packet &&
    arrival.kind == .remoteArrival && arrival.payload == packet
  | _ => false

/-- A PFC frame travels only as a control arrival. A receiving LP consumes
it without enqueueing it (`switch_pfc_remote_arrival` in `executor/src/scalar/switch.rs`,
`host_pfc_remote_arrival` in `executor/src/scalar/host.rs`). -/
def isPfcPayload (image : SimulationImage State) (id : PayloadId) : Bool :=
  match (image.packetIdentity id).kind.deliveryLane with
  | some (.pfc _) => true
  | _ => false

/--
The switch's fresh, 64-byte control frame has the triggering flow and the controller's
per-node payload identity (`PayloadId::from_node_sequence` in `executor/src/event.rs`, `deliver`
in `executor/src/scalar/pfc/threshold.rs`).
PAUSE precedes the optional same-time local wakeup and RESUME precedes service (`publish` in
`executor/src/scalar/pfc/egress.rs`). The ordering is on the handler's vector, before
future-list sorting.
A StageNotify instead transfers the very token of the host's expiring lead timer to the
flow's target before releasing local successors (`host_notify_timer` in
`executor/src/scalar/host.rs`), with the full positive chunk (`validate_notify_timer` in
`executor/src/validate.rs`). Neither consumes service for its own payload.
-/
def OutOfBandChildValid (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (result : TransitionResult State node.kind) (child : Event) : Prop :=
  let packet := image.packetIdentity child.payload
  result.children.head? = some child ∧
    child.kind = .remoteArrival ∧ child.target ≠ node.id ∧ child.ecnMarked = false ∧
    match packet.kind with
    | .pfc header =>
        node.kind = .switch ∧ node.id < image.nodes.length ∧
        child.payload = child.key.originSeq * image.nodes.length + node.id ∧
        header.priority < 8 ∧ packet.sizeBytes = 64 ∧
        if header.pause then
          event.kind = .remoteArrival ∧ event.key.originNode = child.target ∧
          event.payload ∈ result.nextState.serviceQueue ∧
          (∀ record ∈ result.arrivals, record.arrival.disposition = .admitted) ∧
          (result.children.tail = [] ∨
            result.children.tail =
              [⟨⟨event.key.timeNs, eventPhase .txReady, node.id, child.key.originSeq + 1⟩,
                node.id, .txReady, event.payload, false⟩]) ∧
          result.decisions = [] ∧ PfcTrigger image node.id header packet.flow event.payload
        else
          event.kind = .txReady ∧
          ∃ decision ∈ result.decisions, result.decisions = [decision] ∧
            decision.packet ∈ result.nextState.committedService ∧
            resumeServicePair node.id decision.packet result.children.tail = true ∧
            PfcTrigger image node.id header packet.flow decision.packet
    | .stageNotify =>
        node.kind = .host ∧ event.kind = .pacingTimer ∧ result.decisions = [] ∧
        child.payload = event.payload ∧ 0 < packet.sizeBytes ∧
        (∀ successor ∈ result.children.tail, successor.target = node.id) ∧
        ⟨packet.flow, node.id, child.target, packet.sizeBytes⟩ ∈ image.notifyFlows
    | .data | .feedback | .rocePacingTimer | .roceTrimmed => False

instance (image : SimulationImage State) (node : NodeDescriptor) (event : Event)
    (result : TransitionResult State node.kind) (child : Event) :
    Decidable (OutOfBandChildValid image node event result child) := by
  unfold OutOfBandChildValid PfcTrigger
  dsimp only
  split <;> infer_instance

/--
One handler generates at most one out-of-band arrival. An expiring notify token must be
forwarded once (`host_notify_timer` in `executor/src/scalar/host.rs`, `publish` in
`executor/src/scalar/pfc/egress.rs`).
-/
def OutOfBandChildrenValid (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (result : TransitionResult State node.kind) : Prop :=
  let controls := result.children.filter fun child =>
    child.kind = .remoteArrival ∧
      (image.packetIdentity child.payload).kind.deliveryLane ≠ some .service
  controls.length ≤ 1 ∧
    (event.kind = .pacingTimer →
      (image.packetIdentity event.payload).kind.deliveryLane = some .stageNotify →
      ∃ child ∈ controls, child.payload = event.payload) ∧
    (∀ child ∈ controls, OutOfBandChildValid image node event result child) ∧
    (∀ child ∈ result.children, isPfcPayload image child.payload = true →
      child.kind = .remoteArrival) ∧
    ∀ p ∈ result.nextState.wireCopies, isPfcPayload image p = false

instance (image : SimulationImage State) (node : NodeDescriptor) (event : Event)
    (result : TransitionResult State node.kind) :
    Decidable (OutOfBandChildrenValid image node event result) := by
  unfold OutOfBandChildrenValid
  infer_instance

/-- An LP that only saw a header has only that header to contribute.
The cutting switch records the original, and a run starting from an
imported header never saw the intact packet. -/
def ObservationOf (image : SimulationImage State) (d : PacketDescriptor) : Prop :=
  let original := image.packetIdentity d.id
  match image.trimming with
  | none => d.identity = original
  | some t =>
    match t.cut d.id with
    | none => d.identity = original
    | some .imported => d.identity = original.header t.sizeBytes
    | some (.arrival ..) => d.identity = original ∨ d.identity = original.header t.sizeBytes

instance (image : SimulationImage State) (d : PacketDescriptor) :
    Decidable (ObservationOf image d) := by
  unfold ObservationOf
  dsimp only
  split
  · infer_instance
  · split <;> infer_instance

/-- A Full contribution has the form on the incoming wire for both arrival
and completion. In particular, cutting a packet does not change the arrival
record or the upstream completion. The other records of an attempt (source
and data-service marking) precede its cut. -/
def ObservationAt (image : SimulationImage State) (event : Event) (d : PacketDescriptor) : Prop :=
  match image.cut d.id with
  | none => d.identity = image.packetIdentity d.id
  | some cut =>
    if d.id = event.payload ∧ (event.kind = .remoteArrival ∨ event.kind = .txComplete) then
      d.identity = image.wirePacket event
    else
      d.identity = image.packetIdentity d.id ∧
      match cut with
      | .imported => False
      | .arrival _ k _ => event.key < k

instance (image : SimulationImage State) (event : Event) (d : PacketDescriptor) :
    Decidable (ObservationAt image event d) := by
  unfold ObservationAt
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

/-- Every ownership change uses the immutable key. Its physical copy
depends on the holder. Observations record the actual copy. -/
def TransitionDescriptorEffectsCoherent
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    (∀ reference ∈ result.packetReferenceIncrements,
      reference.descriptor =
        image.packetIdentity reference.descriptor.id) ∧
    (∀ reference ∈ result.packetReferenceConsumptions,
      reference.descriptor =
        image.packetIdentity reference.descriptor.id) ∧
    (∀ descriptor ∈ result.observedPackets, ObservationAt image event descriptor)

/--
Every transition result binds all keyed observations to its processed event. Together with
lifetime-global event-key uniqueness, observations produced by distinct events cannot alias a
normalization key.
-/
def TransitionObservationsUseEventKey
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ObservationRecordsUseEventKey event result

/--
Every initial event has a supported handler for its target role, mirroring `header` in
`executor/src/validate/structure.rs`.
-/
def InitialEventsRoleCorrect
    (image : SimulationImage State) : Prop :=
  ∀ event ∈ image.initialEvents,
    ∃ node ∈ image.nodes,
      event.target = node.id ∧ roleSupports node.kind event.kind

/--
Conservative queue-conflict class for all accepted queueing handlers.

In Rust, arrival, readiness and completion at a switch port mutate one queue, whatever its
discipline (`queued_arrival`, `switch_tx_ready_with` and `switch_tx_complete` in
`executor/src/scalar/switch.rs`), so formal "same-type" ordering must mean a shared queue-conflict
class rather than literal equality of `EventKind`. This intentionally restricts same-node
reordering while still permitting same-stage batching across LPs.
-/
def fifoQueueConflictClass (_kind : EventKind) : Nat :=
  0

end DaysExecutor
