import Proof.Dispatch.SwitchState
import Proof.Pfc.InventoryMember
import Proof.Pfc.SettlementTransport
import Proof.Pfc.Threshold

/-! # What the PFC specification needs of a switch port

A PFC port of a switch has one monitor for each incoming link and class, and one set of controllers for each class. The link of a
host has the sets of controllers only. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime
open PfcControl PfcControl.Switch

/-- A set of controllers with its members in ascending order. -/
def Ascending (s : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global) : Prop :=
  s.entries.Pairwise fun a b => a.val < b.val

/-- **What the PFC specification needs of a port.** Each enabled monitor has its thresholds in order and counts no more than
    its capacity, and it asks for a pause above XOFF and for none below XON. The sets of controllers are in order. -/
structure PauseSound (p : image.PfcQueueState) : Prop where
  monitors : ∀ m ∈ p.ingresses.val, ∀ (i : Usize) (h : i.val < 8), Threshold.Valid (Threshold.monitor m i h)
  sets : ∀ s ∈ p.paused_by_controller.val, Ascending s

end DispatchProof.SwitchArm
