import Proof.Local.AheadPause
import Proof.Local.RowsSwitch

/-! # Pause reception updates one port while retaining the SACK table -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.pfc.reception

variable {R : Owed} {g k : State}

local notation "store" => scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global

@[agree] theorem find_port {slot at' link q} (O : Owing R g k) : Follow (Tries Eq) (locate_loop store g slot at' link q) (locate_loop store k slot at' link q) := by
  refine locate_loop.fixpoint_induct store g slot at' link (fun f => ∀ q, Follow (Tries Eq) (f q) (locate_loop store k slot at' link q)) Follow.loop₁ (fun f ih q => ?_) q
  rw [locate_loop]
  walk

@[agree] theorem port_read {i q} (O : Owing R g k) : Follow (Calls Eq)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read g i q)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read k i q) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read
  walk

/-- Both states lend the same pause state and take back the same update. -/
@[agree] theorem port_write {i q} (O : Owing R g k) :
    Follow (Calls fun x y => ∃ p b b', x = (p, b) ∧ y = (p, b') ∧ ∀ v, Owing R (b v) (b' v))
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write g i q)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write k i q) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write
  walk

@[agree] theorem note {at' i q r} (O : Owing R g k) : Follow (Calls (Owing R))
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note g at' i q r)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note k at' i q r) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note
  walk

@[agree] theorem order_install {i q v} (O : Owing R g k) : Follow (Calls (Owing R))
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install g i q v)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install k i q v) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install
  walk

theorem class_same (O : Owing R g k) (p : event.PayloadId) : packet_class store k p = packet_class store g p := by
  rw [O.rest]; rfl

@[agree] theorem ensure_order {i q} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (ensure store g i q) (ensure store k i q) := by
  have same (p : event.PayloadId) := class_same O p
  unfold ensure
  walk

@[agree] theorem prepare {i node parent header children} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ x = y) (scalar.pfc.reception.prepare store g i node parent header children) (scalar.pfc.reception.prepare store k i node parent header children) := by
  have same (p : event.PayloadId) := class_same O p
  unfold scalar.pfc.reception.prepare wake_order
  walk

@[agree] theorem switch_pfc_remote_arrival {node : image.NodeDescriptor} {parent : event.Event} {header : image.PfcHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.switch.TransitionState.switch_pfc_remote_arrival g node parent header children) (scalar.switch.TransitionState.switch_pfc_remote_arrival k node parent header children) := by
  unfold scalar.switch.TransitionState.switch_pfc_remote_arrival scalar.pfc.reception.switch Receipt.finish
  walk

end LocalProof.Rows
