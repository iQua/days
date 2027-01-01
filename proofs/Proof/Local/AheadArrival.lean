import Proof.Local.AheadRoce
import Proof.Local.AheadServe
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

/-! ## A trimmed header, and TCP with SACK -/

set_option maxHeartbeats 800000 in
@[agree] theorem trimmed_follow {packet : Packet} {header} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_trimmed false g n parent packet header children)
      (scalar.host.TransitionState.host_trimmed false k n parent packet header children) := by
  unfold scalar.host.TransitionState.host_trimmed
  walk

@[agree] theorem sack_host_follow (A : Ahead W g k) (whole : g.local_node = none) :
    Follow (Tries Eq) (scalar.sack.TransitionState.sack_host g n) (scalar.sack.TransitionState.sack_host k n) := by
  unfold scalar.sack.TransitionState.sack_host
  walk

@[agree] theorem sack_endpoint_follow {flow sender} (A : Ahead W g k) (whole : g.local_node = none) :
    Follow (Tries Eq) (scalar.sack.TransitionState.sack_endpoint g n flow sender) (scalar.sack.TransitionState.sack_endpoint k n flow sender) := by
  unfold scalar.sack.TransitionState.sack_endpoint
  walk

@[agree] theorem sack_step_follow {flow now input} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.sack.TransitionState.sack_step g n flow now input) (scalar.sack.TransitionState.sack_step k n flow now input) := by
  unfold scalar.sack.TransitionState.sack_step
  walk

@[agree] theorem sack_ack_follow {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_sack_ack false g n parent packet children)
      (scalar.host.TransitionState.host_sack_ack false k n parent packet children) := by
  unfold scalar.host.TransitionState.host_sack_ack
  walk

@[agree] theorem bbr_ack_follow {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.bbr.TransitionState.host_bbr_ack false g n parent packet children)
      (scalar.host.bbr.TransitionState.host_bbr_ack false k n parent packet children) := by
  unfold scalar.host.bbr.TransitionState.host_bbr_ack
  walk

@[agree] theorem attach_sack_follow {ack : Packet} {blocks} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.sack.TransitionState.attach_sack g n ack blocks) (scalar.sack.TransitionState.attach_sack k n ack blocks) := by
  unfold scalar.sack.TransitionState.attach_sack
  walk

@[agree] theorem sack_receive_follow {p : Packet} {h} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.sack.TransitionState.sack_receive g n p h) (scalar.sack.TransitionState.sack_receive k n p h) := by
  unfold scalar.sack.TransitionState.sack_receive
  walk

@[agree] theorem tcp_data_follow {DCTCP SACK : Bool} {packet : Packet} {header} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.tcp_data_with false DCTCP SACK g n parent packet header children)
      (scalar.host.TransitionState.tcp_data_with false DCTCP SACK k n parent packet header children) := by
  unfold scalar.host.TransitionState.tcp_data_with
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem try_sack_follow {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.try_sack_arrival false g n parent packet children)
      (scalar.host.TransitionState.try_sack_arrival false k n parent packet children) := by
  unfold scalar.host.TransitionState.try_sack_arrival
  walk

set_option maxHeartbeats 1600000 in
@[agree] theorem host_arrival_follow {C : Bool} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : W.host (home n).val parent.payload.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_remote_arrival true false C g n parent children)
      (scalar.host.TransitionState.host_remote_arrival true false C k n parent children) := by
  unfold scalar.host.TransitionState.host_remote_arrival
  walk <;> exact (congrArg _ (congrArg UScalar.val ‹_ = parent.payload›)).trans own

end LocalProof
