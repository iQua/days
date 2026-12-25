import Proof.Pfc.ValidatedOrigin
import Proof.Pfc.ValidatedReconcile

/-! How many control frames can still arrive at a host. The validator adds,
for each lane into the host, the frames that the monitor can still send and
the frames that are on the way. -/

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.reserve

/-- The pending assignments of a lane and a priority, in event order. -/
abbrev Commands := Nat → Nat → List Bool

/-- No history means that the table of pending commands is empty. Otherwise
a lookup returns the assignments of its key. -/
def ReadsCommands {H : Type} (ops : History H) (history : Option H) (v : Commands) : Prop :=
  match history with
  | none => ∀ lane p, v lane p = []
  | some ctx => ∀ lane p xs, ops.call ctx (lane, p) = ok xs → xs.val = v lane.val p.val

/-- The assignments of a lane that have not arrived, over all priorities. -/
def onTheWay (v : Commands) (lane : Nat) : Nat :=
  ((List.range 8).map fun p => (v lane p).length).sum

end PfcControl.Validated
