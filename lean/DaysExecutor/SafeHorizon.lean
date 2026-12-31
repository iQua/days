import DaysExecutor.Execution

namespace DaysExecutor

/--
Per-LP exclusive time-bound family generalizing Rust's one global horizon argument to `drain_lp`
in `executor/src/safe_horizon.rs`.
-/
abbrev BoundFamily := NodeId → Nat

/--
Finite time or infinity representation for empty LP frontiers, formalizing the `Option` frontier
that `execute_rounds` in `executor/src/safe_horizon.rs` reads.
-/
abbrev ExtendedTime := Option Nat

/--
Minimum of two finite-or-infinite times, where `none` represents infinity, matching empty frontier
handling in `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def extendedMin : ExtendedTime → ExtendedTime → ExtendedTime
  | none, right => right
  | left, none => left
  | some left, some right => some (Nat.min left right)

/--
Minimum time in a finite event list, or infinity for no events, corresponding to the owner frontier
index (`OwnerFrontierIndex::peek_min` in `executor/src/safe_horizon.rs`).
-/
def minimumEventTime (events : List Event) : ExtendedTime :=
  events.foldl
    (fun current event => extendedMin current (some event.key.timeNs))
    none

/--
Least pending event time for one LP, or infinity if it is idle, corresponding to
`OwnerFrontierIndex::update` in `executor/src/safe_horizon.rs`.
-/
def leastPendingTimeFor (pending : List Event) (node : NodeId) : ExtendedTime :=
  minimumEventTime (pending.filter fun event => event.target = node)

/--
Explicit `min_i N_i` reduction over per-LP frontiers, corresponding to the global frontier used by
`execute_rounds` in `executor/src/safe_horizon.rs`.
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
`RoundExecutor::new` in `executor/src/safe_horizon.rs`.
-/
def minimumChannelDelay (image : SimulationImage State) : ExtendedTime :=
  image.channels.foldl
    (fun current channel => extendedMin current (some channel.minDelayNs))
    none

/--
Finite frontier-plus-lookahead candidate; infinity propagates as in Rust's
`TIME_AFTER_U64_MAX` fallback (`execute_rounds` in `executor/src/safe_horizon.rs`).
-/
def frontierPlusLookahead
    (frontier lookahead : ExtendedTime) : ExtendedTime :=
  match frontier, lookahead with
  | some next, some delay => some (next + delay)
  | _, _ => none

/--
Global horizon `min(stopExclusive, min_i N_i + L)`, mirroring `RoundExecutor::run` and
`execute_rounds` in `executor/src/safe_horizon.rs`.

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
Constant per-LP instance of the global horizon, preserving the bound-family theorem shape while
matching `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def constantGlobalBounds
    (image : SimulationImage State)
    (machine : MachineState State) : BoundFamily :=
  fun _ => globalHorizon image machine

/--
Predicate identifying a constant bound family, used to state Rust's global-horizon specialization
(`execute_rounds` in `executor/src/safe_horizon.rs`).
-/
def IsConstantBoundFamily (bounds : BoundFamily) (horizon : Nat) : Prop :=
  bounds = fun _ => horizon

/--
The constructed bound family is definitionally the constant global horizon instance of
`execute_rounds` in `executor/src/safe_horizon.rs`.
-/
theorem constantGlobalBounds_isConstant
    (image : SimulationImage State)
    (machine : MachineState State) :
    IsConstantBoundFamily
      (constantGlobalBounds image machine)
      (globalHorizon image machine) := by
  rfl

/--
Validity condition for any per-LP bound policy: no transitively reachable unseen remote
event destined for `j` lies below `B_j`. This generalizes the runtime check for immediate outbox
events in `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def BoundFamilyValid
    (transition : TransitionRelation State)
    (start : MachineState State)
    (bounds : BoundFamily) : Prop :=
  ∀ target event,
    UnseenRemoteAt transition start.pending target event →
    ¬ belowBound bounds event

/--
The constant horizon satisfies the general bound-family validity condition under the
accepted channel assumptions (`RoundExecutor::new` and `execute_rounds` in
`executor/src/safe_horizon.rs`).
-/
def ConstantGlobalBoundsValid
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (start : MachineState State) : Prop :=
  BoundFamilyValid transition start (constantGlobalBounds image start)

/--
A bound makes progress whenever work remains through the inclusive stop, corresponding to the
nonempty active-set advance of `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def BoundFamilyMakesProgress
    (image : SimulationImage State)
    (machine : MachineState State)
    (bounds : BoundFamily) : Prop :=
  (∃ event ∈ machine.pending, withinInclusiveStop image.stopTimeNs event) →
    ∃ event ∈ machine.pending, belowBound bounds event

/--
Every per-LP round bound is capped by the exclusive endpoint derived from Rust's inclusive stop,
mirroring `run_end.min(lookahead_end)` in `execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def BoundFamilyWithinStop
    (image : SimulationImage State)
    (bounds : BoundFamily) : Prop :=
  ∀ node ∈ image.nodes, bounds node.id ≤ stopExclusive image.stopTimeNs

/--
CPU exchange payload (`RemoteEnvelope` in `executor/src/cpu.rs`). The proof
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
    (image.wirePacket envelope.event).toDescriptor envelope.event.ecnMarked

/-- Only the reference ledger uses the original key. The buffered
envelope itself and the received event keep the sender's copy. -/
def RemoteEnvelope.forLedger (image : SimulationImage State) (e : RemoteEnvelope) :
    RemoteEnvelope :=
  match image.trimming with
  | none => e
  | some _ => { e with packet :=
      (image.packetIdentity e.event.payload).toDescriptor e.packet.ecnMarked }

def ledgerEnvelopes (image : SimulationImage State) (es : List RemoteEnvelope) : List RemoteEnvelope :=
  match image.trimming with
  | none => es
  | some _ => es.map (RemoteEnvelope.forLedger image)

/-- Exact hold owned by one buffered remote envelope. -/
def ownedEnvelopeReference
    (envelope : RemoteEnvelope) : OwnedPacketReference :=
  { descriptor := envelope.packet.identity
    owner := .envelope envelope.source envelope.event.key }

/--
Descriptor-carrying envelopes built in child-emission order from their exact source-owned holds.
Rust builds and moves this `{event,packet}` pair in `run_process` and `merge_envelopes` in
`executor/src/cpu/rounds.rs`.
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
        0 < ownedReferenceCount (ownedEnvelopeReference (envelope.forLedger image)) store ∧
        envelope.packet.id = event.payload ∧
        RemoteEnvelope.Coherent image envelope ∧
        RemoteEnvelopesFromStore image source store events envelopes
  | _, _ => False

/--
Round-local machine plus one descriptor-carrying outbox per source LP, mirroring per-LP buffering
in `run_process` in `executor/src/cpu/rounds.rs`.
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
        (ledgerEnvelopes image (state.outboxes node.id)).map ownedEnvelopeReference)
      (state.machine.packetStore node)

/--
Local children produced by one LP, corresponding to immediate local insertion in `drain_lp_inner`
in `executor/src/safe_horizon.rs`.
-/
def localChildren (node : NodeId) (children : List Event) : List Event :=
  children.filter fun child => child.target = node

/--
Remote children produced by one LP, corresponding to outbox buffering in `drain_lp_inner` in
`executor/src/safe_horizon.rs`.
-/
def remoteChildren (node : NodeId) (children : List Event) : List Event :=
  children.filter fun child => child.target ≠ node

/--
All source outboxes are empty, the barrier condition established after complete exchange in
`execute_rounds` in `executor/src/safe_horizon.rs`.
-/
def AllOutboxesEmpty
    (image : SimulationImage State)
    (state : RoundState State) : Prop :=
  ∀ node ∈ image.nodes, state.outboxes node.id = []

/--
Post-exchange round-start premise: every earlier remote event has been merged, no outbox remains,
and the future-event list is canonical, mirroring the boundary between the exchange that ends one
iteration of `execute_rounds` in `executor/src/safe_horizon.rs` and the next iteration.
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
(`drain_lp_inner` in `executor/src/safe_horizon.rs`, `run_process` in
`executor/src/cpu/rounds.rs`).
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
the half-open loop of `drain_lp_inner` in `executor/src/safe_horizon.rs`.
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
ownership in `execute_rounds` in `executor/src/safe_horizon.rs`.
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
the one-image LP set exactly once, mirroring the active-LP loop of `execute_rounds` in
`executor/src/safe_horizon.rs`.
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
Strict canonical exchange order `(target_lp, EventKey)`, mirroring `radix_sort_remote_events` in
`executor/src/safe_horizon.rs`. The CPU merges its envelopes unsorted (`merge_envelopes` in
`executor/src/cpu.rs`), because each target LP orders its future-event list by `EventKey`.
-/
def exchangeLT (left right : RemoteEnvelope) : Prop :=
  left.event.target < right.event.target ∨
    (left.event.target = right.event.target ∧ left.event.key < right.event.key)

/--
Flattened per-source outboxes awaiting the common barrier exchange of `execute_rounds` in
`executor/src/safe_horizon.rs`.
-/
def flattenedOutboxes
    (image : SimulationImage State)
    (state : RoundState State) : List RemoteEnvelope :=
  image.nodes.flatMap fun node => state.outboxes node.id

/--
Transfer target-side ownership to the exact pending event inserted with each envelope by
`merge_envelopes` in `executor/src/cpu.rs`.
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
        (((ledgerEnvelopes image ordered).filter fun envelope => envelope.source = node.id).map
          ownedEnvelopeReference)
        (drained.machine.packetStore node)) ∧
    (∀ node ∈ image.nodes,
      next.machine.localState node = drained.machine.localState node ∧
        next.machine.packetStore node =
          installRemoteEnvelopesFor node.id (ledgerEnvelopes image ordered)
            (consumeRemoteEnvelopesFor node.id (ledgerEnvelopes image ordered)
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
per-LP bounds, sequential local drains, and one complete barrier exchange, mirroring one iteration
of `execute_rounds` in `executor/src/safe_horizon.rs`.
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

/-- Evidence for an event excluded from the live prefix. The historical
name is retained for `SafeHorizonRound.omitted_seed`. With no tick senders
the parent must be feedback. Otherwise a host transmission may also retire
its own arm, with the same checks as at dispatch. -/
def SupersededByFeedback (image : SimulationImage State) (parent stale : Event) : Prop :=
  let feedback := parent.kind = .remoteArrival ∧
    (image.packetIdentity parent.payload).kind = .feedback ∧ parent.key < stale.key ∧
    ∃ node ∈ image.nodes, node.id = parent.target ∧ node.kind = .host ∧
      ∃ sender timer, image.armedTimer node sender
          (image.packetIdentity parent.payload).flow = some timer ∧
        timer.carries parent.target stale
  if image.tickSenders.isEmpty then feedback else feedback ∨
    (parent.key < stale.key ∧ ∃ node ∈ image.nodes, ∃ sender result timer,
      TickTimerEffect image node parent sender result ∧
      result.supersededTimer = some timer ∧ timer.carries parent.target stale)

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
  have hearlier := hvalid.2.2 stale hmem
  refine ⟨event, by simp, ?_⟩
  suffices reply : FeedbackTimerEffect image node event (start.machine.localState node) result →
      SupersededByFeedback image event stale by
    have heffect := hvalid.1
    split at heffect
    · exact reply heffect
    next enabled =>
      rcases heffect with feedback | tick
      · exact reply feedback
      · simp only [SupersededByFeedback, ite_eq_right enabled]
        exact Or.inr ⟨hearlier, node, hnode, start.machine.localState node, result, timer,
          tick, hrequest, hcarrier⟩
  intro heffect
  simp only [FeedbackTimerEffect, hrequest] at heffect
  split at heffect
  next hfeedback =>
    obtain ⟨_, _, hretire⟩ := heffect
    split at hretire
    · contradiction
    · simp only [SupersededByFeedback]
      split
      case' isFalse => left
      all_goals exact ⟨hfeedback.2.1, hfeedback.2.2, hearlier, node, hnode, hleast.2.1.1.symm,
        hfeedback.1, start.machine.localState node, timer, hretire.1.symm, hcarrier⟩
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
Finite composition of valid safe-horizon rounds, corresponding to the repeated barrier loop of
`execute_rounds` in `executor/src/safe_horizon.rs`.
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
No pending event remains through the inclusive scenario endpoint, matching scalar termination
(`drive` in `executor/src/scalar.rs`).
-/
def StoppedThroughInclusiveStop
    (image : SimulationImage State)
    (state : RoundState State) : Prop :=
  NoEligibleEvent (withinInclusiveStop image.stopTimeNs) state.machine.pending

end DaysExecutor
