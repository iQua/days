import Proof.Local.AheadSwitch

/-! # A pause frame at a switch, with and without the telemetry records that are on their way

The reception reads and writes one port through the trait `SwitchStore`. It neither reads nor changes the telemetry of the port. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.pfc.reception

section next
variable {S : Type} {F : core.ops.function.Fn S event.PayloadId (core.result.Result Usize scalar.ExecutionError)} {c c' : S}

@[agree] theorem receive_follow {port : scalar.pfc.Port} {parent header waiting children} (same : ∀ p, F.call c' p = F.call c p) :
    Follow (Steps fun a b x y => a = b ∧ x = y) (scalar.pfc.Port.receive F port parent header waiting c children) (scalar.pfc.Port.receive F port parent header waiting c' children) := by
  unfold scalar.pfc.Port.receive scalar.pfc.Waiting.first
  walk

@[agree] theorem build_follow {left right t i} (same : ∀ p, F.call c' p = F.call c p) : Follow (Tries Eq)
    (scalar.pfc.order.PfcClassOrder.build_loop alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane F left right c t i)
    (scalar.pfc.order.PfcClassOrder.build_loop alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane F left right c' t i) := by
  refine scalar.pfc.order.PfcClassOrder.build_loop.fixpoint_induct _ F left right c (fun f => ∀ t i, Follow (Tries Eq) (f t i)
    (scalar.pfc.order.PfcClassOrder.build_loop alloc.collections.vec_deque.VecDequeU64Global.Insts.Days_executorScalarPfcOrderLane F left right c' t i))
    Follow.loop₂ (fun f ih t i => ?_) t i
  rw [scalar.pfc.order.PfcClassOrder.build_loop]
  simp only [same]
  walk

end next

variable {W : Way} {g k : State} {net : image.SimulationImage}

local notation "store" => scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global

@[agree] theorem port_read_follow {i q} (A : Ahead W g k) : Follow (Calls Eq)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read g i q)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read k i q) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.read
  walk

/-- The port that both states lend: they take back the same port. -/
@[agree] theorem port_write_follow {i q} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Calls fun x y => ∃ p b b', x = (p, b) ∧ y = (p, b') ∧ ∀ v, Beside W net (b v) (b' v))
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write g i q)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write k i q) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.write
  walk

@[agree] theorem note_follow {at' i q r} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) : Follow (Calls (Beside W net))
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note g at' i q r)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note k at' i q r) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.note
  walk

@[agree] theorem order_install_follow {i q v} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) : Follow (Calls (Beside W net))
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install g i q v)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install k i q v) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global.install
  walk

theorem class_same (A : Ahead W g k) (p : event.PayloadId) : packet_class store k p = packet_class store g p := by
  rw [A.rest]; rfl

@[agree] theorem ensure_follow {i q} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (ensure store g i q) (ensure store k i q) := by
  have same (p : event.PayloadId) := class_same A p
  unfold ensure
  walk

@[agree] theorem prepare_follow {i node parent header children} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ x = y) (scalar.pfc.reception.prepare store g i node parent header children) (scalar.pfc.reception.prepare store k i node parent header children) := by
  have same (p : event.PayloadId) := class_same A p
  unfold scalar.pfc.reception.prepare wake_order
  walk

@[agree] theorem extend_follow {rows} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) : Follow (Calls (Beside W net))
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.extend g rows)
    (scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.extend k rows) := by
  unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.extend
  walk

@[agree] theorem switch_switch_pfc_remote_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {header : image.PfcHeader} {children : alloc.vec.Vec event.Event} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.switch.TransitionState.switch_pfc_remote_arrival g node parent header children) (scalar.switch.TransitionState.switch_pfc_remote_arrival k node parent header children) := by
  unfold scalar.switch.TransitionState.switch_pfc_remote_arrival scalar.pfc.reception.switch Receipt.finish
  walk

end LocalProof
