import Proof.Stage.Spec

/-!
# Deterministic release and progress observations

Sources are the Chakra parent rule and MPI 4.1 §6.1 cited in `StageSpec`,
Days' “Stages” in `docs/content/docs/workloads/collectives.mdx`, “What waits
for what” in `workloads/order.mdx` and “collective.csv” in
`reference/transitions.mdx`, and the ordinal and cause
contract in `LeanGuard.Days.CollectiveEventLog` (`checkOrdinals`, `checkProgress`).

## Differences from the standard

* A ready stage must be unreleased with its generator blocked. Ties at a
  host use generator position, independently of the predecessor that woke it.
* A release starts one transport or one delay timer. The transport determines
  its own initial window or armed status. The notification delay column covers
  both the source and the lane even if no timer was scheduled.
* The observations concern one host event. They record the two counters before
  and after it, including zero advances. Encoding and whole-run joins are separate.
-/

namespace StageSpec

open LeanGuard.Days.Collective

/-- Positions can be sparse. A winner has no earlier eligible competitor. -/
def First (eligible : Nat → Prop) : Option Nat → Prop
  | none => ∀ i, ¬ eligible i
  | some i => eligible i ∧ ∀ j, eligible j → i ≤ j

/-- The indexed set is independent of generator status. Activation retires an
entry permanently, even on a transport that is still blocked upon opening. -/
def member (released : Bool) (required current : Counts) : Bool :=
  !released && ready required current

/-- The observable effect of the last parent of a blocked stage. -/
inductive Opening
  | tcp
  | roce
  | timer (t : Timer)
  deriving DecidableEq, Repr

/-- The timer and transport columns of a progress record, before CSV enrichment. -/
structure Columns where
  kind : StageKind
  size : Nat
  interval : Nat
  duration : Nat
  deriving DecidableEq, Repr

def columns (transportSize pacing : Nat) : Opening → Columns
  | .tcp => ⟨.tcp, transportSize, 0, 0⟩
  | .roce => ⟨.roce, transportSize, pacing, 0⟩
  | .timer (.compute d) => ⟨.compute, 0, 0, d⟩
  | .timer (.notify lead lane bytes) => ⟨.notify, bytes, lead, lead + lane⟩

end StageSpec
