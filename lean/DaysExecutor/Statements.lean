import DaysExecutor.Counterexamples

namespace DaysExecutor

/--
The remote lower bound. The first conjunct is Rust's concrete `min(stopExclusive, G + L)` policy
(`execute_rounds` in `executor/src/safe_horizon.rs`). It needs three facts about the handlers: an
event runs at its target, no child precedes its parent, and each remote child has a channel that
covers it. The second conjunct gives the remote arrival bound for any valid family, and the
runtime outbox assertion of `execute_rounds`.
-/
def RemoteLowerBound
    (image : SimulationImage State)
    (transition : TransitionRelation State) : Prop :=
  (TransitionRoleCorrect transition →
    ChildrenAdvanceParent transition →
    CertifiedBoundSoundness image transition →
    ∀ start,
      PostExchangeStart image start →
      ConstantGlobalBoundsValid image transition start.machine) ∧
    ∀ bounds start drainedEvents afterDrain,
      PostExchangeStart image start →
      BoundFamilyValid transition start.machine bounds →
      SequentialRoundDrain image transition bounds start drainedEvents afterDrain →
      (∀ target event,
        UnseenRemoteAt transition start.machine.pending target event →
        bounds target ≤ event.key.timeNs) ∧
      (∀ envelope ∈ flattenedOutboxes image afterDrain,
        ¬ belowBound bounds envelope.event)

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
excluding the exact events cancelled during the drain (`drain_lp_inner` in
`executor/src/safe_horizon.rs`).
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
time-prefix corollary. The schedules follow `drive` in `executor/src/scalar.rs` and
`execute_rounds` in `executor/src/safe_horizon.rs`. Both use Scalar's resident-packet projection.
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
Events in one queue conflict class at the same node retain key order because they can
mutate the same queue (`queued_arrival`, `switch_tx_ready_with` and `switch_tx_complete` in
`executor/src/scalar/switch.rs`).
-/
def SameNodeSameQueueTypeBefore
    (left right : Event) : Prop :=
  left.target = right.target ∧
    fifoQueueConflictClass left.kind = fifoQueueConflictClass right.kind ∧
    left.key < right.key

/--
A schedule must keep every recorded cause before its effect, and the key order
within each queue conflict class at a node, as required by the switch and host handlers
(`executor/src/scalar/switch.rs`, `executor/src/scalar/host.rs`).
-/
def RequiredIntraRoundBefore
    (emissions : List (Event × Event))
    (left right : Event) : Prop :=
  RecordedCausalBefore emissions left right ∨
    SameNodeSameQueueTypeBefore left right

/--
One event appears strictly before another in a proposed round order, the list-level analogue of
Rust's canonical event sequence (`drive` in `executor/src/scalar.rs`).
-/
def AppearsBefore (left right : Event) (events : List Event) : Prop :=
  ∃ beforePart middle afterPart,
    events = beforePart ++ left :: middle ++ right :: afterPart

/--
A candidate schedule may batch events from the drained cut if the permutation preserves
all dependencies required by the chronological loop of `drain_lp_inner` in
`executor/src/safe_horizon.rs`.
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
disjoint-LP scheduling freedom of `execute_rounds` in `executor/src/safe_horizon.rs`.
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
    ¬ RecordedCausalBefore emissions left right →
    ¬ RecordedCausalBefore emissions right left →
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
Two steps that the required order does not relate commute. `independentStepsCommute` proves it
from `ReplayAssumptions`; the sorting proof in `IntraRoundReordering.lean` uses it.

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

end DaysExecutor
