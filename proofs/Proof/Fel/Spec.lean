import DaysExecutor.Execution

/-!
# The Scalar future-event set

Sources: Days, *Events and their order*, “The key of an event”
(`docs/content/docs/design/events.mdx`), and `executor/src/event.rs`,
`EventKey`. The lexicographic key consists of time, phase, origin node and
origin sequence. The specification uses the very same `MachineState.pending`
type and `CanonicalPending` invariant as `DaysExecutor.Execution`, together
with `insertEvent`, `IsLeastEligible` and `NoEligibleEvent`. Cancellation is
`DaysExecutor.Timers.cancelledTimer`. The endpoints are `withinInclusiveStop`
and `belowBound` from `DaysExecutor.Event`.

## Differences from the standard

* This queue is a Days scheduling convention. It has no external protocol
  standard. A timestamp alone does not identify an event. A full key does.
* The set rejects a repeated key. The initial image is checked in input
  order. During execution the model requires fresh child keys. A concrete
  queue may diagnose an invalid duplicate at removal or final drain.
* Supersession retires one carrier, the first in canonical order. Later
  carriers with the same timer identity but other keys remain pending.
* The stop is inclusive. An optional cut or round horizon is exclusive.
  Ordering leaves the transported CE bit and all other event data intact.
-/

namespace FelSpec

open DaysExecutor

/-- The finite set is presented in strict key order for direct use in F1–F5. -/
abbrev Valid := CanonicalPending

/-- The error identifies the repeated full key, even for distinct payloads. -/
def insert (e : Event) (pending : List Event) : Except EventKey (List Event) :=
  if e.key ∈ pending.map Event.key then .error e.key
  else .ok (insertEvent e pending)

/-- Empty at startup. Fail on the first repeated key in the image. -/
def load (image : List Event) : Except EventKey (List Event) :=
  image.foldlM (fun pending e => insert e pending) []

/-- Eager cancellation returns the retired carrier and leaves the other events.
    Absence of the requested identity is an error. -/
def cancel (parent : Event) (timer : ArmedTimer) (pending : List Event) :
    Option (Event × List Event) :=
  (cancelledTimer parent (some timer) pending).map fun e => (e, pending.erase e)

/-- The least key is first in the canonical presentation. -/
def pop : List Event → Option (Event × List Event)
  | [] => none
  | first :: rest => some (first, rest)

def Eligible (stop : Nat) (horizon : Option Nat) (e : Event) : Prop :=
  withinInclusiveStop stop e ∧
    match horizon with
    | none => True
    | some h => belowBound (fun _ => h) e

/-- A stopped caller leaves *all* pending events in place. -/
def Next (stop : Nat) (horizon : Option Nat) (pending : List Event)
    (out : Option Event) (after : List Event) : Prop :=
  match out with
  | none => NoEligibleEvent (Eligible stop horizon) pending ∧ after = pending
  | some e => IsLeastEligible (Eligible stop horizon) e pending ∧ after = pending.erase e

end FelSpec
