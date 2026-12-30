import Proof.Local.RowsServe

/-! # Launching a packet, recording a departure mark and serving a credit port -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {HPCC S : Bool} {R : Owed} {g k : State} {n : Node} {parent : event.Event} {port : scalar.switch.SwitchPort}

open scalar.switch.TransitionState

variable {p : Packet} {out : Option Outgoing}

@[agree] theorem dequeue_int {node target now} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (switch_hpcc_dequeue g node port target p now out) (switch_hpcc_dequeue k node port target p now out) := by
  unfold switch_hpcc_dequeue
  walk

@[agree] theorem launch_packet {target} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (launch HPCC g n parent port p target out) (launch HPCC k n parent port p target out) := by
  unfold launch
  walk

@[agree] theorem departure_mark {policy} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ ∃ z w m, x = (z, { p with ecn_marked := m }) ∧
      y = (w, { p with ecn_marked := m }) ∧ Owing R z w)
      (mark_leaving g parent port p policy) (mark_leaving k parent port p policy) := by
  unfold mark_leaving scalar.record.marked
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem credit_ready {children} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (switch_credit_tx_ready HPCC S g n parent port children out)
      (switch_credit_tx_ready HPCC S k n parent port children out) := by
  unfold switch_credit_tx_ready
  walk

end LocalProof.Rows
