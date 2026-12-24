import Proof.Dispatch.SwitchState
import Proof.Dispatch.RoceFeedback
import Proof.Pfc.InventoryMember
import Proof.Pfc.SettlementTransport
import Proof.Pfc.Threshold
import Proof.Hpcc.Sender

/-! # What the PFC specification needs of a switch port and of the link of a host

A PFC port of a switch has one monitor for each incoming link and class, and one set of controllers for each class. The link
of a host has the sets of controllers, and for each class the set of the queue pairs that wait for the link (`HostSound`). -/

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

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open PfcControl

/-- **The queue pair waits for the link**: it has data to send, no tick is armed or stopped, and it does not wait for its
    window. -/
def Stalled (g : image.FlowGeneratorState) (r : image.RoceGenerator) : Prop :=
  HostRole.ParkedWork (Grid.senderConfig r) (Grid.senderState g r) ∧ r.window_parked = false

/-- **The HPCC sender waits for the link**: it has data to send, and its pacer rests. A sender that waits for its window has another pacer. -/
def Halted (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : Prop :=
  (HpccProof.senderOf g q []).pacer = .idle ∧ (HpccProof.senderOf g q []).waits (HpccProof.flowOf q) = true

/-- The queue pairs of each class that wait for the link, by position. -/
abbrev Rooms := Array (alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 8#usize

/-- **The link `l` of a host is in a good state.** Its sets are in ascending order. The Go-back-N pairs and the HPCC pairs in the set of a class
    are exactly the pairs of this class that wait for the link. A pair whose stage has not started waits for nothing.
    `first` is the host in the image, which says what the pairs are, and `gens` and `stages` are the present tables. -/
structure LinkSound (net : image.SimulationImage) (first : image.HostState) (gens : List image.FlowGeneratorState)
    (stages : Slice (Option image.CollectiveStage)) (l : image.HostPfcState) : Prop where
  sets : ∀ c ∈ l.paused_by_controller.val, SwitchArm.Ascending c
  order : ∀ w ∈ l.pause_parked.val, (w.entries.map (·.val)).Pairwise (· < ·)
  stalled : ∀ (i : Nat) g₀ r₀ g r cls, first.generators.val[i]? = some g₀ → g₀.kind = .Roce r₀ → Bare first.roce_selective g₀.flow →
    scalar.image_flow_priority net g₀.flow = ok (.Ok cls) → gens[i]? = some g → g.kind = .Roce r →
      ∀ (c : Nat) w, l.pause_parked.val[c]? = some w →
        (i ∈ w.entries.map (·.val) ↔ c = cls.val ∧ Host.activeAt stages i = true ∧ Stalled g r)
  halted : ∀ (i : Nat) g₀ q₀ g q cls, first.generators.val[i]? = some g₀ → g₀.kind = .Hpcc q₀ →
    scalar.image_flow_priority net g₀.flow = ok (.Ok cls) → gens[i]? = some g → g.kind = .Hpcc q →
      ∀ (c : Nat) w, l.pause_parked.val[c]? = some w →
        (i ∈ w.entries.map (·.val) ↔ c = cls.val ∧ Host.activeAt stages i = true ∧ Halted g q)

end DispatchProof.HostArm
