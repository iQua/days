import Proof.Dispatch.Spec

/-!
# Observable execution from an admitted image

The starting relation is DaysExecutor.Execution.InitialMachine, including
the image arena, packet ownership, pending keys and source cursors. The
execution and stopping semantics are DispatchSpec.Run. Each observation
pairs the parent with the ordered children of that transition, as in the
Days Scalar capture interface. The pending suffix is in total key order.

## Differences from the standard

These are Days conventions. The trace describes calls to the observer
even when the observer counts events or discards its inputs. It does
not require a particular encoding for a capture file. A run to a cut
can stop while work remains. No liveness claim is made.
-/

namespace DispatchSpec

open DaysExecutor

abbrev Observation := Event × List Event

def Frame.observation {S : StateFamily} (f : Frame S) : Observation :=
  (f.parent, f.result.children)

/-- From image initialization to the first failed eligibility test.
    The same execution explains the observed batches and the live suffix. -/
def Completed {S : StateFamily} (image : SimulationImage S) (step : TransitionRelation S)
    (cut : Option Nat) (before after : MachineState S)
    (calls : List Observation) (pending : List Event) : Prop :=
  InitialMachine image before ∧
  ∃ frames, Run image step cut before frames after ∧
    calls = frames.map Frame.observation ∧ pending = after.pending

end DispatchSpec
