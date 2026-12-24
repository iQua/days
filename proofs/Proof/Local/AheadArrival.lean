import Proof.Local.AheadRoce
import Proof.Local.Chosen

/-! # The arrival of a packet at a host, with and without the telemetry records that are on their way

A host takes the record of the packet that arrives, and stores it again under the number of the reply. So the record of this packet must not
be on its way. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {W : Way} {g k : State} {n : Node} {net : image.SimulationImage} {F : Moving} {l : Option image.HostPfcState} {parent : event.Event} {children : alloc.vec.Vec event.Event}

@[agree] theorem take_int_follow {p : event.PayloadId} (f : Full F (linkRecords l)) (own : F p.val = none) :
    Follow (Calls fun x y => ∃ r l', x = (r, l') ∧ y = (r, thinLink F l') ∧ Full F (linkRecords l')) (scalar.host.take_int l p) (scalar.host.take_int (thinLink F l) p) := by
  unfold scalar.host.take_int
  walk

@[agree] theorem history_follow {flow} (f : Full F (linkRecords l)) :
    Follow (Calls fun x y => ∃ o b, x = (o, b) ∧ y = (o, fun c => thinLink F (b c)) ∧ ∀ c, Full F (linkRecords (b c))) (scalar.host.hpcc_history l flow) (scalar.host.hpcc_history (thinLink F l) flow) := by
  unfold scalar.host.hpcc_history
  walk

@[agree] theorem hpcc_data_follow {packet : Packet} {header} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val packet.id.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_hpcc_data_arrival g n parent packet header children)
      (scalar.host.TransitionState.host_hpcc_data_arrival k n parent packet header children) := by
  unfold scalar.host.TransitionState.host_hpcc_data_arrival
  walk

@[agree] theorem hpcc_feedback_follow {packet : Packet} {header nack} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val packet.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.hpcc_feedback g n parent packet header nack children)
      (scalar.host.TransitionState.hpcc_feedback k n parent packet header nack children) := by
  unfold scalar.host.TransitionState.hpcc_feedback
  walk

@[agree] theorem feedback_arrival_follow {packet : Packet} {header nack} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.host (home n).val packet.id.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_hpcc_feedback_arrival g n parent packet header nack children)
      (scalar.host.TransitionState.host_hpcc_feedback_arrival k n parent packet header nack children) := by
  unfold scalar.host.TransitionState.host_hpcc_feedback_arrival
  walk

@[agree] theorem host_arrival_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : W.host (home n).val parent.payload.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_remote_arrival true false g n parent children)
      (scalar.host.TransitionState.host_remote_arrival true false k n parent children) := by
  unfold scalar.host.TransitionState.host_remote_arrival
  walk <;> exact (congrArg _ (congrArg UScalar.val ‹_ = parent.payload›)).trans own

end LocalProof
