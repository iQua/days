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
F1 theorem statement from plan §8. Its first conjunct proves Rust's concrete `G + L` policy rather
than assuming its conclusion; the second retains the general bound-family consequence and the
runtime outbox assertion at `executor/src/safe_horizon.rs:322-327`.

This is intentionally a `Prop`-valued definition for T11; T12 supplies the proof.
-/
def F1RemoteLowerBound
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
Unlike `PostExchangeStart`, this predicate supplies an execution prefix. F3 constructs one
from its initial machine, while F2 only needs the successful round being replayed.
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
Reachability glue for iterating F2 inside F3: completing one valid round from an actual
post-exchange boundary produces the next actual post-exchange boundary.

This is intentionally a `Prop`-valued definition for T11; T12 supplies the proof.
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

/-- F2 replays an actual successful drain and exchange at any post-exchange
start. It makes no progress claim from arbitrary machine states. -/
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
def F2GlobalTimePrefixCorollary : Prop :=
  ∀ emissions startPending drainedEvents bounds horizon cut cancelled,
    IsConstantBoundFamily bounds horizon →
    DrainedConsistentCut emissions startPending drainedEvents bounds cut cancelled →
    ∀ event,
      cut event ↔ TimePrefix emissions startPending horizon event cancelled

/--
F2 pairs round serializability over per-LP consistent cuts with the global-horizon
time-prefix corollary. The schedules follow `executor/src/scalar.rs:335-359` and
`executor/src/safe_horizon.rs:241-365`. Both use Scalar's resident-packet projection.

This is intentionally a `Prop`-valued definition for T11; T12 supplies the proof.
-/
def F2RoundSerializability
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  RoundSerializabilityOverCut image transition ∧
    F2GlobalTimePrefixCorollary

/--
F3 composes successful rounds through the inclusive stop. `SameMachineResult` compares
each LP's modeled role state, counted descriptor store and the six `RunResultView` fields
(summary, resident packets, observed packets, departures, arrivals and pending events).
Both executions use Scalar (the oracle) for resident export. F3 does not establish
that the Rust CPU or Metal implementation exports the same residents.
The projection of `executor/src/scalar.rs::RunResult` excludes `DiagnosticPlanes` (Full TCP,
AQM and mechanism records). It does not specify a byte encoding or checkpoint reconstruction.
-/
def F3RunComposition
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
F2 and F3 compare two schedules of the same transition relation. The eager witness
distinguishes *different* policies. The remaining witnesses refute incomplete service
contracts. None establishes that this contract is necessary for serialization.
-/
def F4DecisionPointScope
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  (CompleteActualServiceStartDiscipline image transition →
      F2RoundSerializability image transition ∧
      F3RunComposition image transition ∧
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
Per-packet causal order required by F5, corresponding to a packet's parent/child transition chain
through `executor/src/scalar.rs:351-356`.
-/
def PacketCausalBefore
    (emissions : List (Event × Event))
    (left right : Event) : Prop :=
  left.payload = right.payload ∧ RecordedCausalBefore emissions left right

/--
Per-node same queue-conflict-type order required by F5, conservatively reflecting the shared queue
mutations in `executor/src/scalar.rs:975-1016,1091-1233`.
-/
def SameNodeSameQueueTypeBefore
    (left right : Event) : Prop :=
  left.target = right.target ∧
    fifoQueueConflictClass left.kind = fifoQueueConflictClass right.kind ∧
    left.key < right.key

/--
Complete mandatory dependency order for F5: packet causality or per-node same-type queue order,
formalizing the orders that an intra-round schedule must retain around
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
A candidate round order is a permutation of the drained cut that preserves all mandatory F5
dependencies, the formal policy seam for batching beyond the chronological loop in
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
Two events are independent only when neither mandatory F5 order relates them, matching the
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
F5 theorem statement from plan §8: under an explicit dependency-completeness/commutation premise,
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
def F5IntraRoundReordering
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
