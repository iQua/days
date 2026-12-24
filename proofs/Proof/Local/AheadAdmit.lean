import Proof.Local.AheadServe
import Proof.Local.AheadPause

/-! # The arrival of a packet at a switch, with and without the telemetry records that are on their way

A switch that drops the packet takes its record from the table of the port. So the record of this packet must not be on its way. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {W : Way} {g k : State} {n : Node} {net : image.SimulationImage} {parent : event.Event} {children : alloc.vec.Vec event.Event}

@[agree] theorem admit_credit_follow {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.switch.TransitionState.admit_credit true false g n parent packet i c)
      (scalar.switch.TransitionState.admit_credit true false k n parent packet i c) := by
  unfold scalar.switch.TransitionState.admit_credit
  walk

@[agree] theorem decide_follow {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.switch.TransitionState.decide_arrival true false g n parent packet i c)
      (scalar.switch.TransitionState.decide_arrival true false k n parent packet i c) := by
  unfold scalar.switch.TransitionState.decide_arrival
  walk

@[agree] theorem drop_follow {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.port i.val c.val packet.id.val = none) :
    Follow (Steps fun _ _ x y => Beside W net x y) (scalar.switch.TransitionState.drop_arrival true false g i c packet)
      (scalar.switch.TransitionState.drop_arrival true false k i c packet) := by
  unfold scalar.switch.TransitionState.drop_arrival
  walk

@[agree] theorem credit_arrival_follow {packet : Packet} {i c : Usize} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : W.port i.val c.val packet.id.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_credit_remote_arrival true false g n parent packet i c children)
      (scalar.switch.TransitionState.switch_credit_remote_arrival true false k n parent packet i c children) := by
  unfold scalar.switch.TransitionState.switch_credit_remote_arrival
  walk

@[agree] theorem queued_follow {packet : Packet} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (own : ∀ c, W.port (home n).val c packet.id.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.queued_arrival true false g n parent packet children)
      (scalar.switch.TransitionState.queued_arrival true false k n parent packet children) := by
  unfold scalar.switch.TransitionState.queued_arrival
  walk <;> exact own _

@[agree] theorem switch_arrival_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ c, W.port (home n).val c parent.payload.val = none) :
    Follow (Steps fun _ _ x y => ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_remote_arrival true false g n parent children)
      (scalar.switch.TransitionState.switch_remote_arrival true false k n parent children) := by
  unfold scalar.switch.TransitionState.switch_remote_arrival
  walk <;> exact (congrArg _ (congrArg UScalar.val ‹_ = parent.payload›)).trans (own _)

end LocalProof
