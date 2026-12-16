import DaysExecutor.Counterexamples

namespace DaysExecutor

/--
V1 policy obligation missing from the generic bound-family lemma: the actual
`min(stopExclusive, G + L)` family computed at `executor/src/safe_horizon.rs:231-264` is valid at
every well-formed post-exchange start.
-/
def ConstantGlobalBoundPolicySound
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  AcceptedModel image transition →
    ∀ start,
      PostExchangeStart image start →
      ConstantGlobalBoundsValid image transition start.machine

/--
The first conjunct establishes Rust's concrete `G + L` policy. The second gives the remote
arrival bound for any valid family and the runtime outbox assertion at
`executor/src/safe_horizon.rs:322-327`.
-/
def RemoteLowerBound
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ConstantGlobalBoundPolicySound image transition ∧
    (AcceptedModel image transition →
      ∀ bounds start drainedEvents afterDrain,
        PostExchangeStart image start →
        BoundFamilyValid transition start.machine bounds →
        SequentialRoundDrain image transition bounds start drainedEvents afterDrain →
        (∀ target event,
          UnseenRemoteAt transition start.machine.pending target event →
          bounds target ≤ event.key.timeNs) ∧
        (∀ envelope ∈ flattenedOutboxes image afterDrain,
          ¬ belowBound bounds envelope.event))

/--
Post-exchange boundary reached by zero or more actual safe-horizon rounds from an initial machine.
Run composition constructs the execution prefix from the initial machine.
Round serializability needs only the successful round being replayed.
-/
def ReachablePostExchangeStart
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (start : RoundState State) : Prop :=
  ∃ initial : RoundState State, ∃ prefixBounds : List BoundFamily,
    InitialMachine image initial.machine ∧
      PostExchangeStart image initial ∧
      SafeHorizonRounds image transition initial prefixBounds start

/--
A successful round takes a reachable post-exchange boundary to another reachable boundary.
Run composition uses this fact to apply round serializability repeatedly.
-/
def ReachablePostExchangeStartAfterRound
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ∀ bounds cut start drainedEvents finish,
    ReachablePostExchangeStart image transition start →
    SafeHorizonRound image transition bounds cut start drainedEvents finish →
    ReachablePostExchangeStart image transition finish

/-- The safety conditions used in serialization. A successful round already
supplies valid bounds, local effects, steps and exchange. Progress on other
inputs, a particular scheduler and handlers beyond the stop are unnecessary. -/
def ReplayAssumptions (image : SimulationImage State) (transition : TransitionRelation State) :
    Prop :=
  UniqueNodeIds image ∧ DescriptorOracleWellFormed image ∧
    TransitionDeterministic transition ∧ GeneratedEventsRoleCorrect image transition ∧
    ChildrenAdvanceParent transition ∧ TransitionDescriptorEffectsCoherent image transition ∧
    TransitionObservationsUseEventKey transition

theorem AcceptedModel.replayAssumptions
    {image : SimulationImage State} {transition : TransitionRelation State}
    (h : AcceptedModel image transition) : ReplayAssumptions image transition := by
  obtain ⟨⟨hu, _, _, _, _, _, _, _, _, hd, _⟩, _,
    ⟨hdet, _, hroles, ha, _, _, _, _, _, hc, ho⟩, _⟩ := h
  exact ⟨hu, hd, hdet, hroles, ha, hc, ho⟩

/-- A successful drain and exchange can be replayed from any post-exchange start.
This gives no progress guarantee for arbitrary machine states. -/
def RoundSerializabilityOverCut
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ReplayAssumptions image transition →
    ∀ bounds cut start drainedEvents finish,
      SafeHorizonRound image transition bounds cut start drainedEvents finish →
      ∃ serialOrder serialFinish,
        CanonicalSerialRestricted image transition cut
          start.machine serialOrder serialFinish ∧
        (∀ event, event ∈ serialOrder ↔ event ∈ drainedEvents) ∧
        SameMachineResult image serialFinish finish.machine

/--
Under `B_j = (H,0,0,0)` the cut is the reachable global time prefix below `H`
excluding the exact events cancelled during the drain (`executor/src/safe_horizon.rs:437–464`).
The empty cancellation list recovers the ordinary time prefix.
-/
def GlobalTimePrefixCorollary : Prop :=
  ∀ emissions startPending drainedEvents bounds horizon cut cancelled,
    IsConstantBoundFamily bounds horizon →
    DrainedConsistentCut emissions startPending drainedEvents bounds cut cancelled →
    ∀ event,
      cut event ↔ TimePrefix emissions startPending horizon event cancelled

/--
Round serializability covers per-LP consistent cuts and includes the global-horizon
time-prefix corollary. The schedules follow `executor/src/scalar.rs:335-359` and
`executor/src/safe_horizon.rs:241-365`. Both use Scalar's resident-packet projection.
-/
def RoundSerializability
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  RoundSerializabilityOverCut image transition ∧
    GlobalTimePrefixCorollary

/--
Run composition covers successful rounds through the inclusive stop. `SameMachineResult` compares
each LP's modeled role state, counted descriptor store and the six `RunResultView` fields
(summary, resident packets, observed packets, departures, arrivals and pending events).
Both executions use Scalar (the oracle) for resident export. The theorem does not establish
that the Rust CPU or Metal implementation exports the same residents.
The projection of `executor/src/scalar.rs::RunResult` excludes `DiagnosticPlanes` (Full TCP,
AQM and mechanism records). It does not specify a byte encoding or checkpoint reconstruction.
-/
def RunComposition
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  ReplayAssumptions image transition →
    ∀ start bounds finish,
      InitialMachine image start.machine →
      PostExchangeStart image start →
      SafeHorizonRounds image transition start bounds finish →
      StoppedThroughInclusiveStop image finish →
      ∃ serialOrder serialFinish,
        CanonicalSerialThroughStop image transition
          start.machine serialOrder serialFinish ∧
        SameMachineResult image serialFinish finish.machine

/--
The service contract ties an actual commitment to the unique decision made at `TxReady`
and its completion and service arrival (executor/src/scalar.rs:2757–2824,5851–5891).
Round and run proofs compare schedules of the same transition relation. The eager witness
distinguishes *different* policies. The remaining witnesses refute incomplete service
contracts. None establishes that this contract is necessary for serialization.
-/
def DecisionPointScope
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  (CompleteActualServiceStartDiscipline image transition →
      RoundSerializability image transition ∧
      RunComposition image transition ∧
      ∀ node event state result,
        transition node event state result →
        ∀ packet, SelectionIntroduced state result.nextState packet →
          event.kind = .txReady ∧
          result.decisions.map ServiceDecision.packet = [packet] ∧
          ServiceDecisionChildrenMatch image result) ∧
    ReachableEagerSelectionCountermodel ∧
    PrivatePayloadSmugglerCountermodel ∧
    CommittedServiceErasurePreemptorCountermodel ∧
    CommittedServiceMultiplicityCounterexamples

/--
A packet's parent and child transitions determine its causal order
in `executor/src/scalar.rs:351-356`.
-/
def PacketCausalBefore
    (emissions : List (Event × Event))
    (left right : Event) : Prop :=
  left.payload = right.payload ∧ RecordedCausalBefore emissions left right

/--
Events in one queue conflict class at the same node retain key order because they can
mutate the same queue in `executor/src/scalar.rs:975-1016,1091-1233`.
-/
def SameNodeSameQueueTypeBefore
    (left right : Event) : Prop :=
  left.target = right.target ∧
    fifoQueueConflictClass left.kind = fifoQueueConflictClass right.kind ∧
    left.key < right.key

/--
An intra-round schedule must preserve packet causality and key order within each
queue conflict class at a node, as required by
`executor/src/scalar.rs:975-1233`.
-/
def RequiredIntraRoundBefore
    (emissions : List (Event × Event))
    (left right : Event) : Prop :=
  PacketCausalBefore emissions left right ∨
    SameNodeSameQueueTypeBefore left right

/--
One event appears strictly before another in a proposed round order, the list-level analogue of
Rust's canonical event sequence at `executor/src/scalar.rs:344-356`.
-/
def AppearsBefore (left right : Event) (events : List Event) : Prop :=
  ∃ beforePart middle afterPart,
    events = beforePart ++ left :: middle ++ right :: afterPart

/--
A candidate schedule may batch events from the drained cut if the permutation preserves
all dependencies required by the chronological loop in
`executor/src/safe_horizon.rs:381-448`.
-/
def PreservesRequiredIntraRoundOrder
    (emissions : List (Event × Event))
    (drained candidate : List Event) : Prop :=
  candidate.Perm drained ∧
    ∀ left ∈ drained, ∀ right ∈ drained,
      RequiredIntraRoundBefore emissions left right →
      AppearsBefore left right candidate

/--
Two events are independent only when neither required order relates them, matching the
disjoint-LP scheduling freedom around `executor/src/safe_horizon.rs:281-290`.
-/
def IntraRoundIndependent
    (emissions : List (Event × Event))
    (left right : Event) : Prop :=
  ¬ RequiredIntraRoundBefore emissions left right ∧
    ¬ RequiredIntraRoundBefore emissions right left

/--
The conservative one-conflict-class ruling still licenses same-kind clustering across distinct
LPs when there is no packet-causal edge. Within one LP it deliberately retains canonical order.
-/
def CrossLPSameKindClusteringLicensed : Prop :=
  ∀ emissions left right,
    left.kind = right.kind →
    left.target ≠ right.target →
    ¬ PacketCausalBefore emissions left right →
    ¬ PacketCausalBefore emissions right left →
    IntraRoundIndependent emissions left right

/--
The exact child-emission suffix of one quantified materialized step is present in the supplied
round emission trace. This prevents a commutation license from naming an unrelated trace while
silently omitting a child that makes two consecutive events causally dependent.
-/
def StepEmissionsRecorded
    (emissions : List (Event × Event))
    (event : Event)
    (before after : MachineState State) : Prop :=
  ∃ children : List Event,
    after.emissions =
      before.emissions ++ children.map (fun child => (event, child)) ∧
    ∀ child ∈ children,
      RecordedEmissionEdge emissions event child

/--
Explicit scoped commutation premise required for abstract heterogeneous handlers.

The first clause is dependency completeness: an independent consecutive pair whose actual child
suffix is recorded must have been co-pending before the first step. The second clause is the
unchanged commutation conclusion, now restricted to well-formed, co-pending steps tied to that
actual emission trace.

The scope is necessary. Without well-formed co-pendingness, arbitrary machines permit equal-key,
different-payload arrivals that no concrete executor can contain, and a proposed reversal may put
a child before the step that creates it. The theorem covers well-formed states and the actual
emissions of the steps being swapped.
-/
def IndependentStepsCommute
    (image : SimulationImage State)
    (transition : TransitionRelation State)
    (emissions : List (Event × Event)) : Prop :=
  (∀ before left right afterLeft afterLeftRight,
      MachineWellFormed image before →
      StepEmissionsRecorded emissions left before afterLeft →
      StepEmissionsRecorded emissions right afterLeft afterLeftRight →
      IntraRoundIndependent emissions left right →
      AvailableEventStep image transition left before afterLeft →
      AvailableEventStep image transition right afterLeft afterLeftRight →
      right ∈ before.pending) ∧
    ∀ before left right afterLeft afterLeftRight,
      MachineWellFormed image before →
      left ∈ before.pending →
      right ∈ before.pending →
      StepEmissionsRecorded emissions left before afterLeft →
      StepEmissionsRecorded emissions right afterLeft afterLeftRight →
      IntraRoundIndependent emissions left right →
      AvailableEventStep image transition left before afterLeft →
      AvailableEventStep image transition right afterLeft afterLeftRight →
      ∃ afterRight afterRightLeft,
        AvailableEventStep image transition right before afterRight ∧
        AvailableEventStep image transition left afterRight afterRightLeft ∧
        SameMachineResult image afterLeftRight afterRightLeft

/--
When dependencies are complete and independent steps commute,
any permutation preserving per-packet causality and per-node same queue-type order produces the
same complete normalized result, and the statement itself constructs an execution for every
permitted order. It also retains the concrete unsound reversal shape forced by the finite-capacity
handlers at
`executor/src/scalar.rs:975-1016,1091-1128`.

The commutation premise records an implementation/specification tension: those two base orders are
not consequences of deterministic abstract handlers, and literal `EventKind` equality would miss
arrival-versus-service capacity conflicts. The premise is scoped to well-formed, co-pending actual
steps because unrestricted arbitrary-machine quantification admits the malformed countermodels
described above.
-/
def IntraRoundReordering
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  (AcceptedModel image transition →
    ∀ bounds cut start drainedEvents roundFinish
        canonicalOrder canonicalFinish candidateOrder roundEmissions,
      SafeHorizonRound image transition bounds cut
        start drainedEvents roundFinish →
      CanonicalSerialRestricted image transition cut
        start.machine canonicalOrder canonicalFinish →
      RoundEmissionDelta start.machine canonicalFinish roundEmissions →
      IndependentStepsCommute image transition roundEmissions →
      (∀ event, event ∈ canonicalOrder ↔ event ∈ drainedEvents) →
      PreservesRequiredIntraRoundOrder roundEmissions
        drainedEvents candidateOrder →
      ∃ candidateFinish,
        ExecutionInOrder image transition
          start.machine candidateOrder candidateFinish ∧
        SameMachineResult image canonicalFinish candidateFinish) ∧
    CrossLPSameKindClusteringLicensed ∧
    UnsoundReorderingCounterexampleShape

end DaysExecutor
