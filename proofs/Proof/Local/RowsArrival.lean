import Proof.Local.RowsId

/-! # Host remote arrival with any HPCC and spray flags -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {HPCC S : Bool} {R : Owed} {g k : State} {n : Node} {parent : event.Event} {children : alloc.vec.Vec event.Event}

@[agree] theorem hpcc_data {packet : Packet} {header} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_hpcc_data_arrival g n parent packet header children)
      (scalar.host.TransitionState.host_hpcc_data_arrival k n parent packet header children) := by
  unfold scalar.host.TransitionState.host_hpcc_data_arrival
  walk

@[agree] theorem hpcc_feedback {packet : Packet} {header nack} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.hpcc_feedback g n parent packet header nack children)
      (scalar.host.TransitionState.hpcc_feedback k n parent packet header nack children) := by
  unfold scalar.host.TransitionState.hpcc_feedback
  walk

@[agree] theorem feedback_arrival {packet : Packet} {header nack} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_hpcc_feedback_arrival g n parent packet header nack children)
      (scalar.host.TransitionState.host_hpcc_feedback_arrival k n parent packet header nack children) := by
  unfold scalar.host.TransitionState.host_hpcc_feedback_arrival
  walk

/-! ## A trimmed header, and TCP with SACK -/

set_option maxHeartbeats 800000 in
@[agree] theorem trimmed {packet : Packet} {header} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_trimmed S g n parent packet header children)
      (scalar.host.TransitionState.host_trimmed S k n parent packet header children) := by
  unfold scalar.host.TransitionState.host_trimmed
  walk

@[agree] theorem sack_ack {packet : Packet} (O : Owing R g k) (own : R.host (home n).val false packet.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_sack_ack S g n parent packet children)
      (scalar.host.TransitionState.host_sack_ack S k n parent packet children) := by
  unfold scalar.host.TransitionState.host_sack_ack
  walk

@[agree] theorem bbr_ack {packet : Packet} (O : Owing R g k) (own : R.host (home n).val false packet.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.bbr.TransitionState.host_bbr_ack S g n parent packet children)
      (scalar.host.bbr.TransitionState.host_bbr_ack S k n parent packet children) := by
  unfold scalar.host.bbr.TransitionState.host_bbr_ack
  walk

@[agree] theorem tcp_data {DCTCP SACK : Bool} {packet : Packet} {header} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.tcp_data_with S DCTCP SACK g n parent packet header children)
      (scalar.host.TransitionState.tcp_data_with S DCTCP SACK k n parent packet header children) := by
  unfold scalar.host.TransitionState.tcp_data_with
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem try_sack {packet : Packet} (O : Owing R g k) (own : R.host (home n).val false packet.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.try_sack_arrival S g n parent packet children)
      (scalar.host.TransitionState.try_sack_arrival S k n parent packet children) := by
  unfold scalar.host.TransitionState.try_sack_arrival
  walk

set_option maxHeartbeats 1600000 in
@[agree] theorem host_arrival {C : Bool} (O : Owing R g k) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets)
    (own : ∀ b, R.host (home n).val b parent.payload.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_remote_arrival HPCC S C g n parent children)
      (scalar.host.TransitionState.host_remote_arrival HPCC S C k n parent children) := by
  unfold scalar.host.TransitionState.host_remote_arrival
  walk <;> exact (congrArg _ (congrArg UScalar.val ‹_ = parent.payload›)).trans (own false)

end LocalProof.Rows
