import Proof.Pfc.PortState
import Proof.Pfc.Preservation

/-! The physical host inventory shared by reception and sender events. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std RustTime.event RustTime.image
open LeanGuard.Days.Semantics

def Contains {W : Type} (entries : W → List Nat) (sets : Sets W) (c i : Nat) : Prop :=
  ∃ s, sets.val[c]? = some s ∧ i ∈ entries s

def Inventory {W : Type} (entries : W → List Nat) (sets : Sets W) (table : Host.Generators)
    (stages : Slice (Option CollectiveStage)) (classes : FlowId → Option U8)
    (mask : Pfc.PauseMask) : Prop :=
  ∀ c i, Contains entries sets c i ↔ Host.Selected table.items stages classes mask c i

end PfcControl.Reception
