import Proof.Local.RowsLaunch

/-! # Service, optional marking and the handover to the next LP -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.switch.TransitionState
open StoreProof (StoreInv payloadOf)

variable {HPCC S T : Bool} {R : Owed} {g k : State} {n : Node} {parent : event.Event}

set_option maxHeartbeats 1200000 in
@[agree] theorem switch_ready {children out} (O : Owing R g k) (store : StoreInv payloadOf g.packets)
    (own : Undue R n g parent.payload .SwitchTxReady) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (switch_tx_ready_with HPCC S T g n parent children out)
      (switch_tx_ready_with HPCC S T k n parent children out) := by
  have waiting := Waiting.of_undue own
  have := @serve_port HPCC S T (R.at n)
  unfold switch_tx_ready_with
  walk <;> first | exact waiting _ | exact ‹Clear _ _› _ rfl

end LocalProof.Rows
