import DaysExecutor.Execution

namespace DaysExecutor

/--
Per-LP exclusive time-bound family generalizing Rust's one global horizon argument to
`drain_lp` at `executor/src/safe_horizon.rs:381-385`.
-/
abbrev BoundFamily := NodeId → Nat

/--
Finite time or infinity representation for empty LP frontiers, formalizing the `Option` frontier
used around `executor/src/safe_horizon.rs:248-264`.
-/
abbrev ExtendedTime := Option Nat

/--
Minimum of two finite-or-infinite times, where `none` represents infinity, matching empty frontier
handling at `executor/src/safe_horizon.rs:248-264`.
-/
def extendedMin : ExtendedTime → ExtendedTime → ExtendedTime
  | none, right => right
  | left, none => left
  | some left, some right => some (Nat.min left right)

/--
Minimum time in a finite event list, or infinity for no events, corresponding to the owner frontier
index at `executor/src/safe_horizon.rs:131-145`.
-/
def minimumEventTime (events : List Event) : ExtendedTime :=
  events.foldl
    (fun current event => extendedMin current (some event.key.timeNs))
    none

/--
Least pending event time for one LP, or infinity if it is idle, corresponding to
`executor/src/safe_horizon.rs:108-127`.
-/
def leastPendingTimeFor (pending : List Event) (node : NodeId) : ExtendedTime :=
  minimumEventTime (pending.filter fun event => event.target = node)

/--
Global least pending event time, or infinity when the run has no work, mirroring the frontier read
at `executor/src/safe_horizon.rs:248-255`.
-/
def globalLeastPendingTime (machine : MachineState State) : ExtendedTime :=
  minimumEventTime machine.pending

/--
Explicit `min_i N_i` reduction over per-LP frontiers, corresponding to the global frontier used at
`executor/src/safe_horizon.rs:248-264`.
-/
def minimumLPFrontier
    (image : SimulationImage State)
    (machine : MachineState State) : ExtendedTime :=
  image.nodes.foldl
    (fun current node =>
      extendedMin current (leastPendingTimeFor machine.pending node.id))
    none

/--
Minimum declared remote lookahead, or infinity for an image with no channels, mirroring
`executor/src/safe_horizon.rs:200-204`.
-/
def minimumChannelDelay (image : SimulationImage State) : ExtendedTime :=
  image.channels.foldl
    (fun current channel => extendedMin current (some channel.minDelayNs))
    none

/--
Finite frontier-plus-lookahead candidate; infinity propagates as in Rust's
`TIME_AFTER_U64_MAX` fallback at `executor/src/safe_horizon.rs:259-263`.
-/
def frontierPlusLookahead
    (frontier lookahead : ExtendedTime) : ExtendedTime :=
  match frontier, lookahead with
  | some next, some delay => some (next + delay)
  | _, _ => none

/--
V1 global horizon `min(stopExclusive, min_i N_i + L)`, mirroring
`executor/src/safe_horizon.rs:231-236,248-264`.

The image stores an inclusive stop, so `stopExclusive` is the formal `S`; this intentionally does
not identify the Rust `stop_time_ns` field itself with the half-open boundary.
-/
def globalHorizon
    (image : SimulationImage State)
    (machine : MachineState State) : Nat :=
  let endpoint := stopExclusive image.stopTimeNs
  match frontierPlusLookahead
      (minimumLPFrontier image machine)
      (minimumChannelDelay image) with
  | none => endpoint
  | some candidate => Nat.min endpoint candidate

/--
Constant per-LP instance of the V1 global horizon, preserving the bound-family theorem shape while
matching `executor/src/safe_horizon.rs:264-271`.
-/
def constantGlobalBounds
    (image : SimulationImage State)
    (machine : MachineState State) : BoundFamily :=
  fun _ => globalHorizon image machine

/--
Predicate identifying a constant bound family, used to state Rust's global-horizon specialization
at `executor/src/safe_horizon.rs:264-271`.
-/
def IsConstantBoundFamily (bounds : BoundFamily) (horizon : Nat) : Prop :=
  bounds = fun _ => horizon

/--
The constructed V1 bound family is definitionally the constant global horizon instance from
`executor/src/safe_horizon.rs:264-271`.
-/
theorem constantGlobalBounds_isConstant
    (image : SimulationImage State)
    (machine : MachineState State) :
    IsConstantBoundFamily
      (constantGlobalBounds image machine)
      (globalHorizon image machine) := by
  rfl

/--
Validity condition for any future per-LP bound policy: no transitively reachable unseen remote
event destined for `j` lies below `B_j`. This generalizes the runtime check for immediate outbox
events at `executor/src/safe_horizon.rs:322-327`.
-/
def BoundFamilyValid
    (transition : TransitionRelation State)
    (start : MachineState State)
    (bounds : BoundFamily) : Prop :=
  ∀ target event,
    UnseenRemoteAt transition start.pending target event →
    ¬ belowBound bounds event

/--
Named obligation that the V1 constant instance satisfies the general bound-family validity
condition; T12 proves it from the accepted channel assumptions behind
`executor/src/safe_horizon.rs:200-207,259-264`.
-/
def ConstantGlobalBoundsValid
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (start : MachineState State) : Prop :=
  BoundFamilyValid transition start (constantGlobalBounds image start)

/--
A bound makes progress whenever work remains through the inclusive stop, corresponding to the
nonempty active-set advance at `executor/src/safe_horizon.rs:248-274`.
-/
def BoundFamilyMakesProgress
    (image : SimulationImage State)
    (machine : MachineState State)
    (bounds : BoundFamily) : Prop :=
  (∃ event ∈ machine.pending, withinInclusiveStop image.stopTimeNs event) →
    ∃ event ∈ machine.pending, belowBound bounds event

/--
Every per-LP round bound is capped by the exclusive endpoint derived from Rust's inclusive stop,
mirroring `run_end.min(lookahead_end)` at `executor/src/safe_horizon.rs:231-236,264`.
-/
def BoundFamilyWithinStop
    (image : SimulationImage State)
    (bounds : BoundFamily) : Prop :=
  ∀ node ∈ image.nodes, bounds node.id ≤ stopExclusive image.stopTimeNs

/--
CPU exchange payload (`executor/src/cpu.rs:1199–1202,1236–1239`). The proof
retains the source LP as part of the outbox owner and checks the packet
against both the immutable identity and the transmitted CE snapshot.
-/
structure RemoteEnvelope where
  source : NodeId
  event : Event
  packet : PacketDescriptor
  deriving DecidableEq, Repr

/-- An envelope carries exactly the descriptor belonging to its event payload. -/
def RemoteEnvelope.Coherent
    (image : SimulationImage State)
    (envelope : RemoteEnvelope) : Prop :=
  envelope.packet =
    (image.packetIdentity envelope.event.payload).toDescriptor envelope.event.ecnMarked

/-- Exact hold owned by one buffered remote envelope. -/
def ownedEnvelopeReference
    (envelope : RemoteEnvelope) : OwnedPacketReference :=
  { descriptor := envelope.packet.identity
    owner := .envelope envelope.source envelope.event.key }

/--
Descriptor-carrying envelopes built in child-emission order from their exact source-owned holds.
Rust builds and moves this `{event,packet}` pair at `executor/src/cpu.rs:1199–1202,5674–5681`.
-/
def RemoteEnvelopesFromStore
    (image : SimulationImage State)
    (source : NodeId)
    (store : List PacketStoreEntry) :
    List Event → List RemoteEnvelope → Prop
  | [], [] => True
  | event :: events, envelope :: envelopes =>
      envelope.source = source ∧
        envelope.event = event ∧
        0 < ownedReferenceCount (ownedEnvelopeReference envelope) store ∧
        envelope.packet.id = event.payload ∧
        RemoteEnvelope.Coherent image envelope ∧
        RemoteEnvelopesFromStore image source store events envelopes
  | _, _ => False

/--
Round-local machine plus one descriptor-carrying outbox per source LP, mirroring per-LP buffering
at `executor/src/cpu.rs:586-698`.
-/
structure RoundState (State : StateFamily) where
  machine : MachineState State
  outboxes : NodeId → List RemoteEnvelope
  /-- Proof-only log of actual removals from the LP futures. A round reads only its own
  suffix, so earlier cancellations cannot suppress pending import residue. -/
  cancelled : List Event := []

/--
The LP holds exactly the packet-bearing futures, queue entries, in-service
slots and buffered envelopes. Retransmission timeouts need no packet hold.
-/
def RoundReferencesHeld
    (image : SimulationImage State)
    (state : RoundState State) : Prop :=
  ∀ node ∈ image.nodes,
    OwnedReferencesMatchStore
      (machineOwnedReferencesFor image state.machine node ++
        (state.outboxes node.id).map ownedEnvelopeReference)
      (state.machine.packetStore node)

/--
Local children produced by one LP, corresponding to immediate local insertion at
`executor/src/safe_horizon.rs:426-432`.
-/
def localChildren (node : NodeId) (children : List Event) : List Event :=
  children.filter fun child => child.target = node

/--
Remote children produced by one LP, corresponding to outbox buffering at
`executor/src/safe_horizon.rs:433-435`.
-/
def remoteChildren (node : NodeId) (children : List Event) : List Event :=
  children.filter fun child => child.target ≠ node

/--
All source outboxes are empty, the barrier condition established after complete exchange at
`executor/src/safe_horizon.rs:309-336`.
-/
def AllOutboxesEmpty
    (image : SimulationImage State)
    (state : RoundState State) : Prop :=
  ∀ node ∈ image.nodes, state.outboxes node.id = []

/--
Post-exchange round-start premise: every earlier remote event has been merged, no outbox remains,
and the future-event list is canonical, mirroring the barrier boundary between
`executor/src/safe_horizon.rs:309-336` and the next iteration at line 245.
-/
def PostExchangeStart
    (image : SimulationImage State)
    (state : RoundState State) : Prop :=
  AllOutboxesEmpty image state ∧
    MachineWellFormed image state.machine ∧
      RoundReferencesHeld image state

/--
One sequential LP step below its half-open bound. The queue owner removes any superseded
timeout and records that exact event before local insertion or outbox buffering
(`executor/src/safe_horizon.rs:437–498`, `executor/src/cpu.rs:1158–1164`).
-/
def LocalRoundStep
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (bounds : BoundFamily)
    (node : NodeDescriptor)
    (before : RoundState State)
    (event : Event)
    (after : RoundState State) : Prop :=
  node ∈ image.nodes ∧
    IsLeastEligible
      (fun candidate => candidate.target = node.id ∧ belowBound bounds candidate)
      event
      before.machine.pending ∧
    ∃ result,
      transition node event (before.machine.localState node) result ∧
      FreshEventKeys result.children
        (before.machine.pending ++
          (image.nodes.flatMap fun owner => before.outboxes owner.id).map
            RemoteEnvelope.event) ∧
      AllocatesChildrenInOrder node result.children before.machine after.machine ∧
      AppliesTransitionResult image node event result before.machine after.machine ∧
      DescriptorStoreCoherent image (after.machine.packetStore node) ∧
      ChildDescriptorsAvailable image node.id
        (after.machine.packetStore node) result.children ∧
      after.machine.pending =
        insertEvents
          (localChildren node.id result.children)
          (dispatchResidue event result.supersededTimer before.machine.pending) ∧
      after.machine.emissions =
        before.machine.emissions ++
          (result.children.map fun child => (event, child)) ∧
      RoundReferencesHeld image after ∧
      ∃ emittedRemote,
        RemoteEnvelopesFromStore image
          node.id
          (after.machine.packetStore node)
          (remoteChildren node.id result.children)
          emittedRemote ∧
        after.outboxes node.id =
          before.outboxes node.id ++ emittedRemote ∧
        (∀ other ∈ image.nodes,
          other.id ≠ node.id →
          after.outboxes other.id = before.outboxes other.id) ∧
        after.cancelled = before.cancelled ++
          (cancelledTimer event result.supersededTimer before.machine.pending).toList

/--
Sequential least-local-key drain for one LP until no event remains below that LP's bound, mirroring
the half-open loop at `executor/src/safe_horizon.rs:381-448`.
-/
inductive SequentialDrainLP
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (bounds : BoundFamily)
    (node : NodeDescriptor) :
    RoundState State → List Event → RoundState State → Prop
  | done
      (empty :
        NoEligibleEvent
          (fun event => event.target = node.id ∧ belowBound bounds event)
          state.machine.pending) :
      SequentialDrainLP image transition bounds node state [] state
  | step
      (first : LocalRoundStep image transition bounds node before event middle)
      (rest : SequentialDrainLP image transition bounds node middle events after) :
      SequentialDrainLP image transition bounds node before (event :: events) after

/--
Sequential composition of complete LP drains in a chosen LP schedule, formalizing whole-LP
ownership in `executor/src/safe_horizon.rs:281-290`.
-/
inductive DrainLPsInOrder
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (bounds : BoundFamily) :
    List NodeId → RoundState State → List Event → RoundState State → Prop
  | nil (state) :
      DrainLPsInOrder image transition bounds [] state [] state
  | cons
      (nodeMember : node ∈ image.nodes)
      (first : SequentialDrainLP image transition bounds node before localEvents middle)
      (rest :
        DrainLPsInOrder image transition bounds order middle later after) :
      DrainLPsInOrder image transition bounds
        (node.id :: order) before (localEvents ++ later) after

/--
All LPs drain sequentially below their own bounds; their scheduling order may vary but must cover
the one-image LP set exactly once, mirroring the active-LP loop at
`executor/src/safe_horizon.rs:268-290`.
-/
def SequentialRoundDrain
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (bounds : BoundFamily)
    (before : RoundState State)
    (drained : List Event)
    (after : RoundState State) : Prop :=
  ∃ order,
    order.Perm (image.nodes.map NodeDescriptor.id) ∧
    DrainLPsInOrder image transition bounds order before drained after

/--
Strict canonical exchange order `(target_lp, EventKey)`, mirroring
`executor/src/cpu.rs:3545-3642,4453-4500`.
-/
def exchangeLT (left right : RemoteEnvelope) : Prop :=
  left.event.target < right.event.target ∨
    (left.event.target = right.event.target ∧ left.event.key < right.event.key)

/--
Flattened per-source outboxes awaiting the common barrier exchange at
`executor/src/cpu.rs:4453-4463`.
-/
def flattenedOutboxes
    (image : SimulationImage State)
    (state : RoundState State) : List RemoteEnvelope :=
  image.nodes.flatMap fun node => state.outboxes node.id

/--
Transfer target-side ownership to the exact pending event inserted with each envelope at
`executor/src/cpu.rs:4485-4500`.
-/
def installRemoteEnvelopesFor
    (target : NodeId)
    (ordered : List RemoteEnvelope)
    (store : List PacketStoreEntry) : List PacketStoreEntry :=
  ordered.foldl
    (fun current envelope =>
      if envelope.event.target = target then
        acquireOwnedReference
          { descriptor := envelope.packet.identity
            owner := .pendingEvent envelope.event.key }
          current
      else
        current)
    store

/--
Release all exact outgoing envelope owners for one source LP before their target pending-event
owners are installed. Rust performs this as a move of the envelope value.
-/
def consumeRemoteEnvelopesFor
    (source : NodeId)
    (ordered : List RemoteEnvelope)
    (store : List PacketStoreEntry) : List PacketStoreEntry :=
  ordered.foldl
    (fun current envelope =>
      if envelope.source = source then
        releaseOwnedReference (ownedEnvelopeReference envelope) current
      else
        current)
    store

/--
For one exchanged envelope, the source-owned hold is released and the exact target pending-event
hold is acquired. This is the owned store operation performed by Rust's move-and-install sequence
at `executor/src/cpu.rs:4453-4500`.
-/
theorem singleRemoteEnvelopeTransfersOwnership
    (envelope : RemoteEnvelope)
    (store : List PacketStoreEntry) :
    installRemoteEnvelopesFor envelope.event.target [envelope]
        (consumeRemoteEnvelopesFor envelope.source [envelope] store) =
      acquireOwnedReference
        { descriptor := envelope.packet.identity
          owner := .pendingEvent envelope.event.key }
        (releaseOwnedReference (ownedEnvelopeReference envelope) store) := by
  simp [installRemoteEnvelopesFor, consumeRemoteEnvelopesFor]

/--
Complete exactly-once canonical exchange: every envelope-owned hold moves to the matching target
pending-event owner before future insertion, and every outbox is emptied.
-/
def CompleteCanonicalExchange
    (image : SimulationImage State)
    (drained next : RoundState State) : Prop :=
  ∃ ordered,
    (flattenedOutboxes image drained).Perm ordered ∧
    ordered.Pairwise exchangeLT ∧
    (∀ envelope ∈ ordered, RemoteEnvelope.Coherent image envelope) ∧
    (∀ node ∈ image.nodes,
      PacketReferencesHeld
        ((ordered.filter fun envelope => envelope.source = node.id).map
          ownedEnvelopeReference)
        (drained.machine.packetStore node)) ∧
    (∀ node ∈ image.nodes,
      next.machine.localState node = drained.machine.localState node ∧
        next.machine.packetStore node =
          installRemoteEnvelopesFor node.id ordered
            (consumeRemoteEnvelopesFor node.id ordered
              (drained.machine.packetStore node))) ∧
    next.machine.pending =
      insertEvents (ordered.map RemoteEnvelope.event) drained.machine.pending ∧
    next.machine.summary = drained.machine.summary ∧
    next.machine.observedPackets = drained.machine.observedPackets ∧
    next.machine.departures = drained.machine.departures ∧
    next.machine.arrivals = drained.machine.arrivals ∧
    next.machine.nextOriginSeq = drained.machine.nextOriginSeq ∧
    next.machine.allocatedKeys = drained.machine.allocatedKeys ∧
    next.machine.emissions = drained.machine.emissions ∧
    RoundReferencesHeld image next ∧
      AllOutboxesEmpty image next

/--
One valid safe-horizon round over a drained consistent cut: post-exchange start, valid progressive
per-LP bounds, sequential local drains, and one complete barrier exchange, mirroring
`executor/src/safe_horizon.rs:241-365`.
-/
def SafeHorizonRound
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (bounds : BoundFamily)
    (cut : Event → Prop)
    (start : RoundState State)
    (drainedEvents : List Event)
    (finish : RoundState State) : Prop :=
  PostExchangeStart image start ∧
    BoundFamilyValid transition start.machine bounds ∧
    BoundFamilyMakesProgress image start.machine bounds ∧
    BoundFamilyWithinStop image bounds ∧
    ∃ afterDrain,
      SequentialRoundDrain image transition bounds start drainedEvents afterDrain ∧
      ∃ roundEmissions,
        RoundEmissionDelta start.machine afterDrain.machine roundEmissions ∧
        DrainedConsistentCut roundEmissions
          start.machine.pending drainedEvents bounds cut
          (afterDrain.cancelled.drop start.cancelled.length) ∧
      CompleteCanonicalExchange image afterDrain finish ∧
      PostExchangeStart image finish

/--
Evidence for an event excluded from the live prefix. The responsible event is earlier
feedback to the same host. The removed event carries that sender's armed timer
(`executor/src/scalar.rs:3955–4010,4082–4084,4985–5016,5121–5127`).
-/
def SupersededByFeedback (image : SimulationImage State) (parent stale : Event) : Prop :=
  parent.kind = .remoteArrival ∧ (image.packetIdentity parent.payload).kind = .feedback ∧
    parent.key < stale.key ∧
    ∃ node ∈ image.nodes, node.id = parent.target ∧ node.kind = .host ∧
      ∃ sender timer, image.armedTimer node sender
          (image.packetIdentity parent.payload).flow = some timer ∧
        timer.carries parent.target stale

private def CancellationHistory (image : SimulationImage State)
    (start finish : RoundState State) (drained : List Event) : Prop :=
  ∃ delta, finish.cancelled = start.cancelled ++ delta ∧
    ∀ stale ∈ delta, ∃ parent ∈ drained, SupersededByFeedback image parent stale

private theorem CancellationHistory.append
    {image : SimulationImage State} {start middle finish : RoundState State}
    {first later : List Event}
    (hfirst : CancellationHistory image start middle first)
    (hlater : CancellationHistory image middle finish later) :
    CancellationHistory image start finish (first ++ later) := by
  obtain ⟨a, ha, hleft⟩ := hfirst
  obtain ⟨b, hb, hright⟩ := hlater
  refine ⟨a ++ b, by rw [hb, ha, List.append_assoc], ?_⟩
  intro stale hstale
  rcases List.mem_append.mp hstale with hin | hin
  · obtain ⟨parent, hm, hp⟩ := hleft stale hin
    exact ⟨parent, List.mem_append_left _ hm, hp⟩
  · obtain ⟨parent, hm, hp⟩ := hright stale hin
    exact ⟨parent, List.mem_append_right _ hm, hp⟩

private theorem LocalRoundStep.cancellationHistory
    {image : SimulationImage State} {transition : TransitionRelation State}
    {bounds : BoundFamily} {node : NodeDescriptor} {start finish : RoundState State}
    {event : Event} (h : LocalRoundStep image transition bounds node start event finish) :
    CancellationHistory image start finish [event] := by
  obtain ⟨hnode, hleast, result, _, _, _, happly, _, _, _, _, _, _, _, _, _, hlog⟩ := h
  refine ⟨_, hlog, ?_⟩
  intro stale hmem
  obtain ⟨_, timer, hrequest, hcarrier⟩ := cancelledTimer_spec (Option.mem_toList.mp hmem)
  have hvalid := happly.2.2.2.2.2.2.1
  have heffect := hvalid.1
  simp only [FeedbackTimerEffect, hrequest] at heffect
  split at heffect
  next hfeedback =>
    obtain ⟨_, _, _, _, hretire⟩ := heffect
    split at hretire
    · contradiction
    · exact ⟨event, by simp, hfeedback.2.1, hfeedback.2.2, hvalid.2.2 stale hmem,
        node, hnode, hleast.2.1.1.symm, hfeedback.1, start.machine.localState node,
        timer, hretire.1.symm, hcarrier⟩
  next => contradiction

private theorem DrainLPsInOrder.cancellationHistory
    {image : SimulationImage State} {transition : TransitionRelation State}
    {bounds : BoundFamily} {start finish : RoundState State} {order : List NodeId}
    {events : List Event} (h : DrainLPsInOrder image transition bounds order start events finish) :
    CancellationHistory image start finish events := by
  induction h with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons _ first rest ih =>
    refine CancellationHistory.append ?_ ih
    clear rest ih
    induction first with
    | done => exact ⟨[], by simp, by simp⟩
    | step hstep _ ih => exact hstep.cancellationHistory.append ih

/-- An in-bound root missing from a successful round must be a superseded owner timer.
Only this drain's log suffix can justify the omission, even with a nonempty start log. -/
theorem SafeHorizonRound.omitted_seed
    {image : SimulationImage State} {transition : TransitionRelation State}
    {bounds : BoundFamily} {cut : Event → Prop} {start finish : RoundState State}
    {events : List Event} {stale : Event}
    (round : SafeHorizonRound image transition bounds cut start events finish)
    (hseed : stale ∈ start.machine.pending) (hbound : belowBound bounds stale)
    (homitted : ¬ cut stale) :
    ∃ parent ∈ events, SupersededByFeedback image parent stale := by
  obtain ⟨_, _, _, _, afterDrain, ⟨_, _, hdrain⟩, _, _, hcut, _⟩ := round
  obtain ⟨delta, heq, hsource⟩ := hdrain.cancellationHistory
  by_cases hnone : stale ∈ delta
  · exact hsource stale hnone
  exfalso
  apply homitted
  apply (hcut.2.2 stale).mpr
  rw [heq, List.drop_left, liveReachableEvent_iff]
  exact ⟨⟨.seed hseed, hnone⟩, hbound⟩

/--
Finite composition of valid safe-horizon rounds, corresponding to the repeated barrier loop at
`executor/src/safe_horizon.rs:241-365`.
-/
inductive SafeHorizonRounds
    (image : SimulationImage State)
    (transition : TransitionRelation State) :
    RoundState State → List BoundFamily → RoundState State → Prop
  | refl (state) :
      SafeHorizonRounds image transition state [] state
  | step
      (round :
        SafeHorizonRound image transition bounds cut start drained middle)
      (rest :
        SafeHorizonRounds image transition middle boundsTail finish) :
      SafeHorizonRounds image transition start (bounds :: boundsTail) finish

/--
No pending event remains through the inclusive scenario endpoint, matching scalar termination at
`executor/src/scalar.rs:344-359`.
-/
def StoppedThroughInclusiveStop
    (image : SimulationImage State)
    (state : RoundState State) : Prop :=
  NoEligibleEvent (withinInclusiveStop image.stopTimeNs) state.machine.pending

end DaysExecutor
