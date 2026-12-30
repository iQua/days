import Proof.Local.RowsId

/-! # HPCC telemetry uses different fields from SACK, even at the same port -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.TransitionState
variable {R : Owed} {g k : State} {n : Node} {p : Packet}

@[agree] theorem install_int {record} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (install_hpcc_int_at g n p record) (install_hpcc_int_at k n p record) := by
  unfold install_hpcc_int_at
  walk <;> exact (‹¬_ ≥ _› (le_refl _)).elim

@[agree] theorem deliver_int {target record out} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (deliver_hpcc_int g target p record out) (deliver_hpcc_int k target p record out) := by
  unfold deliver_hpcc_int
  walk

open scalar.host.TransitionState

@[agree] theorem take_int {q} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (take_host_int g n q) (take_host_int k n q) := by
  unfold take_host_int
  walk

@[agree] theorem transfer_int {target out} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (transfer_host_hpcc_int g n target p out) (transfer_host_hpcc_int k n target p out) := by
  unfold transfer_host_hpcc_int
  walk

@[agree] theorem send_int {HPCC target out} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (send_host_int HPCC g n target p out) (send_host_int HPCC k n target p out) := by
  unfold send_host_int
  walk

end LocalProof.Rows
