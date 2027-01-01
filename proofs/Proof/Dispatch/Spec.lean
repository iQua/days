import Proof.Fel.Spec

/-!
# Scalar dispatch, call order and cuts

The reference is DaysExecutor.Execution (AvailableEventStep through
CanonicalSerialThroughStop) and DaysExecutor.Transition (the handler and
channel contracts). The trace is the parent and ordered children exposed
to the Scalar callback in executor/src/scalar.rs, run_scalar_event_loop.
The six public result fields come from projectRunResult. The source of
the key and phase order is Days, *Events and their order*, “The key of an event”.

## Differences from the standard

This is a Days scheduling convention. Protocol-specific behavior belongs
to the supplied role relation. A successful call may emit no children.
Feedback may retire one timeout before insertion, even beyond the cut.
The callback sees the list in emission order, while the queue uses full
key order. The summary and packet observations use the executor model's
normalization. Diagnostic planes and encodings of checkpoints are outside
this result. No progress or finite termination assumption follows from a
bound on timestamps alone.
-/

namespace DispatchSpec

open DaysExecutor

variable {S : StateFamily}

/-- The frame exposed by a dispatch, with a ghost witness of the selected
    role input and its returned state, inventory changes and decisions. -/
structure Frame (S : StateFamily) where
  node : NodeDescriptor
  parent : Event
  input : RoleState S node.kind
  result : TransitionResult S node.kind

def Frame.edges (f : Frame S) : List (Event × Event) :=
  f.result.children.map (fun child => (f.parent, child))

/-- A remote child uses the same declared channel for coverage and delay. -/
def Frame.Valid (image : SimulationImage S) (step : TransitionRelation S)
    (f : Frame S) : Prop :=
  f.node ∈ image.nodes ∧ f.parent.target = f.node.id ∧
    roleSupports f.node.kind f.parent.kind ∧ step f.node f.parent f.input f.result ∧
    ∀ child ∈ f.result.children,
      f.parent.key < child.key ∧ child.key.originNode = f.node.id ∧
      child.key.phase = eventPhase child.kind ∧
      (child.target ≠ f.node.id →
        ∃ c ∈ image.channels, ChannelCarries image f.node.id child c ∧
          ChannelAdvance image f.parent child c ∧
          f.parent.key.timeNs + c.minDelayNs ≤ child.key.timeNs)

/-- Ordered trace effects, independent of the worklist representation. -/
structure Observations where
  summary : RunSummary
  packets : List PacketDescriptor
  departures : List RecordedDeparture
  arrivals : List RecordedArrival

def observe (s : MachineState S) : Observations :=
  ⟨s.summary, s.observedPackets, s.departures, s.arrivals⟩

def record (o : Observations) (f : Frame S) : Observations :=
  ⟨o.summary.add f.result.summaryDelta,
   f.result.observedPackets.foldl (fun xs d => installDescriptor d xs) o.packets,
   f.result.departures.foldl (fun xs d => insertDeparture d xs) o.departures,
   f.result.arrivals.foldl (fun xs d => insertArrival d xs) o.arrivals⟩

/-- One step at a constant exclusive cut, including the unbounded case. -/
def Step (image : SimulationImage S) (step : TransitionRelation S) (cut : Option Nat)
    (before : MachineState S) (f : Frame S) (after : MachineState S) : Prop :=
  CanonicalSerialStep image step (FelSpec.Eligible image.stopTimeNs cut) before f.parent after ∧
    MachineWellFormed image after ∧ Frame.Valid image step f ∧
    f.input = before.localState f.node ∧
    AppliesScalarTransitionResult image f.node f.parent f.result before after ∧
    AllocatesChildrenInOrder f.node f.result.children before after ∧
    after.pending = insertEvents f.result.children
      (dispatchResidue f.parent f.result.supersededTimer before.pending) ∧
    after.emissions = before.emissions ++ f.edges ∧
    observe after = record (observe before) f

/-- The complete stopped prefix. A nonempty pending suffix is permitted. -/
def Run (image : SimulationImage S) (step : TransitionRelation S) (cut : Option Nat)
    (before : MachineState S) (trace : List (Frame S)) (after : MachineState S) : Prop :=
  CanonicalSerialRestricted image step (FelSpec.Eligible image.stopTimeNs cut)
      before (trace.map Frame.parent) after ∧
    MachineWellFormed image after ∧
    (∀ f ∈ trace, Frame.Valid image step f) ∧
    after.emissions = before.emissions ++ trace.flatMap Frame.edges ∧
    observe after = trace.foldl record (observe before)

end DispatchSpec
