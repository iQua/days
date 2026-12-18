import DaysExecutor.Image

namespace DaysExecutor

/--
Constant-space result counters mirroring every field of `executor/src/scalar.rs:49-62`
(`RunSummary`).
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

/-- Remote-arrival outcome mirroring `executor/src/scalar.rs:14-21`. -/
inductive ArrivalDisposition where
  | admitted
  | dropped
  | delivered
  | feedback
  deriving DecidableEq, Repr, Ord

/-- Completed transmission record mirroring `executor/src/scalar.rs:23-29`. -/
structure PacketDeparture where
  payload : PayloadId
  timeNs : Nat
  deriving DecidableEq, Repr

/-- Processed remote-arrival record mirroring `executor/src/scalar.rs:31-37`. -/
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
handler at `executor/src/scalar.rs:863-921,1091-1166`. Completeness is stated separately, so an
implementation cannot omit a selection from this trace.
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
effects accumulated by `TransitionState.dispatch` and finish assembly at
`executor/src/scalar.rs:575-663`. The owners expose the exact pending event, queue residency, or
in-service slot changed by the handler; remote child envelopes are derived from `children`.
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
  (executor/src/scalar.rs:1210–1243,4121–4123,5158–5164). -/
  supersededTimer : Option ArmedTimer := none

/-- The feedback flow's own re-arm emits exactly one carrier of the next identity.
RoCE feedback can only re-arm an already outstanding QP (scalar.rs:5031–5049). -/
def timerScheduleMatches (host : NodeId) (old next : Option ArmedTimer)
    (timers : List Event) : Bool :=
  match next, timers with
  | none, [] => true
  | some timer, [child] =>
      let allowed := match old, timer.token with
        | none, .roce _ => false
        | none, .tcp _ => true
        | some previous, _ => previous.token.canRearm timer.token
      allowed && decide (timer.carries host child)
  | _, _ => false

/-- On a completing ACK, every released TCP stage arms one newly queued attempt
(executor/src/scalar.rs:2204–2238,2316–2318,7183–7203,7233–7237,7250–7262).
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
to its data flow and cannot alias a pinned RoCE token (executor/src/validate.rs:
2727–2778,4868–4899,8734–8759). A RoCE token stays pinned between ticks (2029–2036). -/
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
(executor/src/validate.rs:2738–2761,4853–4867). -/
def senderTimersValid (image : SimulationImage State) (node : NodeDescriptor)
    (state : RoleState State node.kind) : Bool :=
  let timers := image.armedTimers node state
  decide (timers.map Prod.fst).Nodup &&
    decide (timers.map (fun entry => entry.2.token.payload)).Nodup &&
    timers.all fun entry => timerTokenOwned image node state entry.1 entry.2.token

/-- Exact cancellation interface for host feedback. A stale ACK leaves the timer
alone. A new ACK or fast retransmit (scalar.rs:3994–4049,4121–4147) or a non-stale
RoCE ACK/NACK (5022–5052,5158–5199) retires the old arm, even when the new
deadline and payload coincide. RTOs are positive (validate.rs:2642–2647,
scalar.rs:5040–5049,7189–7197), including when a deadline exceeds the stop. -/
def FeedbackTimerEffect (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) : Prop :=
  let packet := image.packetIdentity event.payload
  if node.kind = .host ∧ event.kind = .remoteArrival ∧ packet.kind = .feedback then
    let old := image.armedTimer node state packet.flow
    let next := image.armedTimer node result.nextState packet.flow
    let emitted := result.children.filter fun child => child.kind == .retransmissionTimeout
    senderTimersValid image node state = true ∧
      senderTimersValid image node result.nextState = true ∧
      (∀ child ∈ emitted, event.key.timeNs < child.key.timeNs) ∧
      releasedTcpTimersMatch image node state result.nextState packet.flow
        (if next.isSome then [] else emitted) = true ∧
      if old = next ∧ emitted = [] then result.supersededTimer = none
      else result.supersededTimer = old ∧
        timerScheduleMatches node.id old next (if next.isSome then emitted else []) = true
  else result.supersededTimer = none

/-- Successful queue-owner side of dispatch. Missing requests fail, just as in
scalar.rs:1255–1264. Only an event still ahead of this LP can be retired. -/
def TimerUpdateValid (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) (pending : List Event) : Prop :=
  FeedbackTimerEffect image node event state result ∧
    (cancelledTimer event result.supersededTimer pending).isSome =
      result.supersededTimer.isSome ∧
    ∀ stale ∈ (cancelledTimer event result.supersededTimer pending).toList, event.key < stale.key

instance (image : SimulationImage State) (node : NodeDescriptor)
    (event : Event) (state : RoleState State node.kind)
    (result : TransitionResult State node.kind) (pending : List Event) :
    Decidable (TimerUpdateValid image node event state result pending) := by
  unfold TimerUpdateValid FeedbackTimerEffect
  dsimp only
  infer_instance

/-- Every non-trigger arm survives and every additional arm has exactly one emitted
TCP carrier, independent of the stop time and any pending imported copies. -/
theorem TimerUpdateValid.otherArms {image : SimulationImage State} {node : NodeDescriptor}
    {event : Event} {state : RoleState State node.kind}
    {result : TransitionResult State node.kind} {pending : List Event}
    (h : TimerUpdateValid image node event state result pending)
    (hfeedback : node.kind = .host ∧ event.kind = .remoteArrival ∧
      (image.packetIdentity event.payload).kind = .feedback) :
    let flow := (image.packetIdentity event.payload).flow
    let others := fun s => (image.armedTimers node s).filter fun entry => entry.1 != flow
    let emitted := if (image.armedTimer node result.nextState flow).isSome then []
      else result.children.filter fun child => child.kind == .retransmissionTimeout
    (others result.nextState).Perm (others state ++ emitted.map fun child =>
      ((image.packetIdentity child.payload).flow, ArmedTimer.mk (.tcp child.payload) child.key.timeNs)) := by
  have effect := h.1
  simp only [FeedbackTimerEffect, ite_eq_left hfeedback, Bool.and_eq_true, releasedTcpTimersMatch,
    decide_eq_true_eq] at effect
  exact effect.2.2.2.1.1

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
passes `event.key` at the departure and arrival recording sites
`executor/src/scalar.rs:955,1018,1083,1217`, and the record helpers retain that exact key at
`executor/src/scalar.rs:1577-1635`.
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
roles to use different code while retaining Rust's `(NodeKind, EventKind)` dispatch shape at
`executor/src/scalar.rs:638-663`.
-/
abbrev TransitionRelation (State : StateFamily) :=
  (node : NodeDescriptor) →
  (event : Event) →
  RoleState State node.kind →
  TransitionResult State node.kind →
  Prop

/--
Closed role/event support table mirroring `executor/src/model.rs:41-60`
(`resolve_transition`).
-/
def roleSupports : NodeKind → EventKind → Prop
  | .host, _ => True
  | .switch, .packetArrival | .switch, .retransmissionTimeout | .switch, .pacingTimer => False
  | .switch, .txReady | .switch, .txComplete | .switch, .remoteArrival => True

@[simp] theorem host_supports_pacingTimer : roleSupports .host .pacingTimer := trivial

@[simp] theorem switch_does_not_support_pacingTimer : ¬ roleSupports .switch .pacingTimer :=
  id

/--
Determinism of each LP's abstract handler, matching the single-result dispatch in
`executor/src/scalar.rs:638-663`.
-/
def TransitionDeterministic
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state left right,
    transition node event state left →
    transition node event state right →
    left = right

/--
Role and target correctness of dispatched handlers, matching the checks before
`executor/src/scalar.rs:652-662`.
-/
def TransitionRoleCorrect
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    event.target = node.id ∧ roleSupports node.kind event.kind

/--
Every generated child targets a declared LP whose closed role supports the child's event kind,
mirroring the target-role dispatch guard at `executor/src/scalar.rs:638-663`.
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
`executor/src/scalar.rs:1300-1313`.
-/
def ChildrenAdvanceParent
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children, event.key < child.key

/--
Every child's key origin is the emitting LP, mirroring per-owner origin allocation at
`executor/src/scalar.rs:1236-1297`.
-/
def ChildrenUseOwnerOrigin
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children, child.key.originNode = node.id

/--
Every generated child uses the canonical phase for its closed event kind, mirroring construction at
`executor/src/scalar.rs:1251-1263,1283-1295`.
-/
def ChildrenUseCanonicalPhase
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children, child.key.phase = eventPhase child.kind

/--
Children of one deterministic transition have unique keys, matching Rust's duplicate-key
diagnostic at `executor/src/safe_horizon.rs:422-431`.
-/
def TransitionChildrenHaveUniqueKeys
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    UniqueEventKeys result.children

/-- Match the emitting LP, destination, event kind and descriptor-derived lane.
See `executor/src/validate.rs:6530–6576` and `executor/src/scalar.rs:5987–6063`. -/
def ChannelCarries (image : SimulationImage State) (source : NodeId)
    (child : Event) (channel : RemoteChannel) : Prop :=
  channel.source = source ∧ channel.target = child.target ∧
    channel.eventKind = child.kind ∧
    some channel.lane = (image.packetIdentity child.payload).kind.deliveryLane

/-- Every cross-LP child has a declared channel of the right type. -/
def RemoteEmissionCoverage
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ child ∈ result.children,
      child.target ≠ node.id →
      ∃ channel ∈ image.channels, ChannelCarries image node.id child channel

/--
Routed traffic uses the certified payload-size lower bound on its egress link
(`executor/src/validate.rs:6273–6298`, `executor/src/scalar.rs:2785–2824,5851–5891`).
PFC uses exactly the validated reverse delay for 64 bytes (scalar.rs:6812–6855).
StageNotify uses the host-pair latency, without serializing the chunk (scalar.rs:2544–2562,
validate.rs:4357–4365). The latter two lanes bypass ordinary service.
-/
def ChannelAdvance (image : SimulationImage State) (parent child : Event)
    (channel : RemoteChannel) : Prop :=
  match channel.lane with
  | .service =>
      ∃ link ∈ image.links, channel.link = link.id ∧ link.source = channel.source ∧
        channel.minDelayNs ≤ linkDelayNs link (image.payloadBytes child.payload) ∧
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

theorem CertifiedBoundSoundness.coverage
    {image : SimulationImage State} {transition : TransitionRelation State}
    (h : CertifiedBoundSoundness image transition) :
    RemoteEmissionCoverage image transition := by
  intro node event state result step child hchild hremote
  obtain ⟨channel, hmem, hmatch, _⟩ := h node event state result step child hchild hremote
  exact ⟨channel, hmem, hmatch⟩

/--
PAUSE names the admitted packet's ingress and class. RESUME names those of the selected
packet, which may differ from the ready token (`executor/src/scalar.rs:3013–3026,3136–3165,
5747–5791,6790–6814`).
-/
def PfcTrigger (image : SimulationImage State) (controller : NodeId)
    (header : PfcHeader) (flow : FlowId) (trigger : PayloadId) : Prop :=
  (image.packetIdentity trigger).kind.deliveryLane = some .service ∧
    (image.packetIdentity trigger).flow = flow ∧
    image.pfcIngress controller trigger = some (header.controlledLink, header.priority)

/-- A switch emits RESUME, then the selected packet's completion, then
its arrival. The cursor advances in that order, even if the arrival will
execute first (executor/src/scalar.rs:5906–5931,6066–6103). -/
def resumeServicePair (controller : NodeId) (packet : PayloadId) : List Event → Bool
  | [done, arrival] =>
    done.kind == .txComplete && done.target == controller && done.payload == packet &&
    arrival.kind == .remoteArrival && arrival.payload == packet
  | _ => false

/-- A PFC frame travels only as a control arrival. A receiving LP consumes
it without enqueueing it (executor/src/scalar.rs:2983–2987,3271–3368,3394–3446). -/
def isPfcPayload (image : SimulationImage State) (id : PayloadId) : Bool :=
  match (image.packetIdentity id).kind.deliveryLane with
  | some (.pfc _) => true
  | _ => false

/--
The switch's fresh, 64-byte control frame has the triggering flow and the controller's
per-node payload identity (`executor/src/event.rs:33–48`, `executor/src/scalar.rs:6852–6894`).
PAUSE precedes the optional same-time local wakeup (3247–3262). RESUME precedes service
(5906–5931). The ordering is on the handler's vector, before future-list sorting.
A StageNotify instead transfers the very token of the host's expiring lead timer to the
flow's target before releasing local successors (2533–2604), with the full positive chunk
(`executor/src/validate.rs:4498–4546`). Neither consumes service for its own payload.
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
    | .data | .feedback | .rocePacingTimer => False

instance (image : SimulationImage State) (node : NodeDescriptor) (event : Event)
    (result : TransitionResult State node.kind) (child : Event) :
    Decidable (OutOfBandChildValid image node event result child) := by
  unfold OutOfBandChildValid PfcTrigger
  dsimp only
  split <;> infer_instance

/--
One handler generates at most one out-of-band arrival. An expiring notify token must be
forwarded once (`executor/src/scalar.rs:2591–2604,3247–3262,5906–5931`).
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

def OutOfBandEmissionsMatch (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result, transition node event state result →
    OutOfBandChildrenValid image node event result

/-- Service-only fixtures have no out-of-band obligations. -/
theorem outOfBandEmissionsMatch_of_service (image : SimulationImage State)
    (transition : TransitionRelation State)
    (h : ∀ id, (image.packetIdentity id).kind.deliveryLane = some .service) :
    OutOfBandEmissionsMatch image transition := by
  intro node event state result _
  have hnone : (result.children.filter fun _ => false) = [] := by simp
  simp [OutOfBandChildrenValid, isPfcPayload, h, hnone]

/--
Acquisitions, releases and Full observations agree on immutable attempt identity.
A wire observation can differ in CE (executor/src/cpu.rs:4428–4441).
-/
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
    (∀ descriptor ∈ result.observedPackets,
      descriptor.identity = image.packetIdentity descriptor.id)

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
All global transition-safety assumptions used by the safe-horizon statements, collected without
introducing a runtime certificate; reachable enabledness is stated separately after execution
reachability is defined. These mirror validation plus dispatch at
`executor/src/validate.rs:1010-1080` and `executor/src/scalar.rs:638-663,1300-1313`.
-/
def TransitionAxioms
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  TransitionDeterministic transition ∧
    TransitionRoleCorrect transition ∧
    GeneratedEventsRoleCorrect image transition ∧
    ChildrenAdvanceParent transition ∧
    ChildrenUseOwnerOrigin transition ∧
    ChildrenUseCanonicalPhase transition ∧
    TransitionChildrenHaveUniqueKeys transition ∧
    OutOfBandEmissionsMatch image transition ∧
    CertifiedBoundSoundness image transition ∧
    TransitionDescriptorEffectsCoherent image transition ∧
    TransitionObservationsUseEventKey transition

/--
State-dependent choices occur only at the actual `TxReady`, choose at most one packet, and commit
that transmission non-preemptively, mirroring
`executor/src/scalar.rs:863-921,1091-1166`.
-/
def ActualServiceStartDiscipline
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    result.decisions.length ≤ 1 ∧
      ∀ decision ∈ result.decisions,
        event.kind = .txReady ∧
        decision.node = node.id ∧
        decision.decisionKey = event.key ∧
        decision.committedNonPreemptively = true

/--
A transition newly commits exactly one packet by appending it to the role state's intrinsic
service ledger. Duplicate exclusion is enforced by the committed-service invariant below.
-/
def SelectionIntroduced
    (before after : RoleState State kind)
    (packet : PayloadId) : Prop :=
  after.committedService = before.committedService ++ [packet]

/-- Exact selection introduction is executable for finite committed-service lists. -/
instance
    (before after : RoleState State kind)
    (packet : PayloadId) :
    Decidable (SelectionIntroduced before after packet) := by
  unfold SelectionIntroduced
  infer_instance

/--
Every newly committed service packet has exactly the decision record carrying it, and every
decision record denotes such a newly committed packet. This closes optional metadata for the
observable ledger; `TxReadySelectionPrivateIrrelevant` separately excludes an earlier reservation
hidden only in private state.
-/
def ServiceDecisionTraceComplete
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ∀ packet,
      SelectionIntroduced state result.nextState packet ↔
        ∃ decision ∈ result.decisions, decision.packet = packet

/--
All completions and exactly the service arrivals carry the decided payloads in order
(`executor/src/scalar.rs:2801–2824,5866–5891`). A RESUME may precede the service pair.
PFC and StageNotify obligations are checked separately by `OutOfBandEmissionsMatch`.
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

/-- For ordinary data and feedback this is exactly the original two equalities. -/
theorem ServiceDecisionChildrenMatch.serviceOnly
    (image : SimulationImage State) (result : TransitionResult State kind)
    (h : ∀ id, (image.packetIdentity id).kind.deliveryLane = some .service) :
    ServiceDecisionChildrenMatch image result ↔
      (result.children.filter fun child => child.kind = .txComplete).map Event.payload =
        result.decisions.map ServiceDecision.packet ∧
      (result.children.filter fun child => child.kind = .remoteArrival).map Event.payload =
        result.decisions.map ServiceDecision.packet := by
  simp [ServiceDecisionChildrenMatch, h]

/--
Every transition has exact bidirectional and cardinality-preserving coverage between recorded
service decisions and payload-consistent completion and arrival children.
-/
def ServiceDecisionEmissionsMatch
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    ServiceDecisionChildrenMatch image result

/--
Committed service has exact, duplicate-free deltas. A successful `TxComplete` must match its
payload and produces exactly `old.erase payload`. Every other transition appends exactly its
recorded decision payloads, which is literal list equality when there is no decision and one exact
append under `ActualServiceStartDiscipline`. Every transition preserves the `Nodup` invariant.
This mirrors selection and checked completion at
`executor/src/scalar.rs:876-880,932-940,1123-1127,1193-1200`.
-/
def CommittedServiceTransitionValid
    (event : Event)
    (decisions : List ServiceDecision)
    (before after : RoleState State kind) : Prop :=
  (before.committedService.Nodup → after.committedService.Nodup) ∧
    if event.kind = .txComplete then
      event.payload ∈ before.committedService ∧
        after.committedService = before.committedService.erase event.payload
    else
      after.committedService =
        before.committedService ++ decisions.map ServiceDecision.packet

/-- Exact committed-service delta validity is executable for finite transition data. -/
instance
    (event : Event)
    (decisions : List ServiceDecision)
    (before after : RoleState State kind) :
    Decidable (CommittedServiceTransitionValid event decisions before after) := by
  unfold CommittedServiceTransitionValid
  infer_instance

/--
Every successful handler preserves the exact committed-service list and its duplicate-free
invariant until a matching completion, apart from an exactly traced service append.
-/
def CommittedServiceNonPreemptive
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    CommittedServiceTransitionValid event result.decisions state result.nextState

/--
Two transition results agree on every externally visible effect of service selection. Replacement
private bookkeeping may differ, but the public next state, emitted children, packet-store effects,
summary and observation effects, and decision trace do not. Packet-store effects include exact
reference acquisitions and consumptions from `executor/src/scalar.rs:1645-1683`.
-/
def SameServiceSelectionResult
    (left right : TransitionResult State kind) : Prop :=
  left.nextState.serviceQueue = right.nextState.serviceQueue ∧
    left.nextState.committedService = right.nextState.committedService ∧
    left.children = right.children ∧
    left.packetReferenceIncrements = right.packetReferenceIncrements ∧
    left.packetReferenceConsumptions = right.packetReferenceConsumptions ∧
    left.summaryDelta = right.summaryDelta ∧
    left.observedPackets = right.observedPackets ∧
    left.departures = right.departures ∧
    left.arrivals = right.arrivals ∧
    left.decisions = right.decisions ∧
    left.supersededTimer = right.supersededTimer ∧
    left.nextState.marked = right.nextState.marked

/-- Service-selection result agreement is executable for finite result data. -/
instance
    (left right : TransitionResult State kind) :
    Decidable (SameServiceSelectionResult left right) := by
  unfold SameServiceSelectionResult
  infer_instance

/--
A `TxReady` service choice sees the ordered queue, committed service and their current
wire marks. The alternate transition must exist for every replacement private state,
so a relation cannot make this premise vacuous with a private/ledger consistency guard.

An accepted FIFO instance is satisfiable: arrivals mutate `serviceQueue`, and `TxReady` removes its
head and commits it without consulting private counters or other bookkeeping. The same packet is
placed in both emitted children, and the commitment remains until its matching `TxComplete`.
-/
def TxReadySelectionPrivateIrrelevant
    (transition : TransitionRelation State) : Prop :=
  ∀ node event state result,
    transition node event state result →
    event.kind = .txReady →
    ∀ privateState,
      ∃ alternateResult,
        transition node event
          { privateState
            serviceQueue := state.serviceQueue
            committedService := state.committedService
            marked := state.marked }
          alternateResult ∧
        SameServiceSelectionResult result alternateResult

/-- The service contract constrains scheduling separately from the replay premises. -/
def CompleteActualServiceStartDiscipline
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ActualServiceStartDiscipline transition ∧
    ServiceDecisionTraceComplete transition ∧
    TxReadySelectionPrivateIrrelevant transition ∧
    ServiceDecisionEmissionsMatch image transition ∧
    CommittedServiceNonPreemptive transition

/--
Every initial event has a supported handler for its target role, mirroring validation before
`executor/src/scalar.rs:638-650`.
-/
def InitialEventsRoleCorrect
    (image : SimulationImage State) : Prop :=
  ∀ event ∈ image.initialEvents,
    ∃ node ∈ image.nodes,
      event.target = node.id ∧ roleSupports node.kind event.kind

/--
Conservative queue-conflict class for all accepted queueing handlers.

Rust's FIFO, SP, and WFQ arrival, readiness, and completion handlers mutate one discipline-owned
queue (`executor/src/scalar.rs`), so formal "same-type" ordering must mean a shared queue-conflict
class rather than literal equality of `EventKind`. This intentionally restricts same-node
reordering while still permitting same-stage batching across LPs. The SP/WFQ coverage obligations
are discharged explicitly in `DaysExecutor.SchedulerInstances`.
-/
def fifoQueueConflictClass (_kind : EventKind) : Nat :=
  0

end DaysExecutor
