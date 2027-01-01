import Proof.Dispatch.AdaptiveDelivery
import Proof.Dispatch.OnSpec.Indexed
import Proof.Dispatch.OnSpec.SprayMemory

/-! # The port that receives a packet in a multi-port switch

The two sides of the routing decision refer to this event in the
execution log. The queue at index j has exactly the link specified by
the route, and the decision is still visible after admission. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm

def AtOutput (im : image.SimulationImage) (x w : Rust) (n : image.NodeDescriptor)
    (plan : spray.SprayImage) (d : image.PacketDescriptor) (input : RoleState Rows .switch) (j : Nat) : Prop :=
  ∃ q l, input.privateState.rest.queues[j]? = some q ∧ q.egress_link = some l ∧
    Delivered im x w n plan d l

/-- The control branch bypasses both rank selection and queue lookup.
    The data branch witnesses the same physical output as before. -/
def DecisionAt (x w : Rust) (d : image.PacketDescriptor) (data : Prop) : Prop :=
  (∃ header, d.kind = .Pfc header ∧ w = x) ∨ (d.kind.is_control_frame = ok false ∧ data)

def RoutedAt {H M A Y : Type} (r : Setting H M A Y) (a : Raw) (mark : Bool)
    (input : RoleState Rows .switch) (j : Nat) : Prop :=
  ∃ i v x w s n plan time d, r.log[i]? = some v ∧ v.parent = a ∧
    eventCall r.log a = some v ∧ Into.emptied (beforeEvent r.x₀ r.log a) = x ∧
    StartsAt r.d r.x₀ r.log i x ∧ Synced r.image r.shape x s ∧
    wire a mark ∈ s.pending ∧ n.id = a.target ∧ n.kind = .Switch ∧
    input = s.localState ⟨n.id.val, .switch, n.state_slot.val⟩ ∧
    r.net.spray = some plan ∧ plan.config.mode = .Adaptive ∧
    d.id = a.payload ∧ r.values.content a.payload.val a.target.val = some (time, d) ∧
    scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w) ∧
    DecisionAt x w d (AtOutput r.net x w n plan d input j) ∧ memories v.shown = memories w

end DispatchProof.OnSpec.Adaptive
