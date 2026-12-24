import Proof.Local.AheadRecord

/-! # Loops over a state, with and without the telemetry records that are on their way -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.pfc.reception

section scan
variable {C : Type} {F : core.ops.function.Fn C event.PayloadId (core.result.Result Usize scalar.ExecutionError)} {c c' : C}

/-- A search that reads the same classes finds the same packet. -/
@[agree] theorem scan_follow {part : Slice event.PayloadId} {base paused i} (same : ∀ p, F.call c' p = F.call c p) :
    Follow (Tries Eq) (scalar.pfc.scan_slice_loop F part base paused c i) (scalar.pfc.scan_slice_loop F part base paused c' i) := by
  refine scalar.pfc.scan_slice_loop.fixpoint_induct F part base paused c (fun f => ∀ i, Follow (Tries Eq) (f i) (scalar.pfc.scan_slice_loop F part base paused c' i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.pfc.scan_slice_loop]
  simp only [same]
  walk

end scan

section append
variable {A T C X Y : Type} {a : scalar.wfq.Arithmetic A X Y} {t : scalar.wfq.Tags T X} {F : core.ops.function.Fn C event.PayloadId (core.result.Result (Packet × U8) scalar.ExecutionError)} {c c' : C}

/-- A list of packets that are read in the same way is the same. -/
@[agree] theorem append_follow {tags at'} {block : Slice event.PayloadId} {rows i} (same : ∀ p, F.call c' p = F.call c p) :
    Follow (Steps fun a b x y => a = b ∧ x = y) (scalar.wfq.append_loop a t F tags at' block c rows i) (scalar.wfq.append_loop a t F tags at' block c' rows i) := by
  refine scalar.wfq.append_loop.fixpoint_induct a t F tags at' block c (fun f => ∀ rows i, Follow (Steps fun a b x y => a = b ∧ x = y) (f rows i) (scalar.wfq.append_loop a t F tags at' block c' rows i)) Follow.loop₂ (fun f ih rows i => ?_) rows i
  rw [scalar.wfq.append_loop]
  simp only [same]
  walk

end append

variable {W : Way} {g k : State}

local notation "store" => scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSwitchStoreBTreeSetNodeIdGlobalVecDequeU64Global

@[agree] theorem locate_follow {slot at' link q} (A : Ahead W g k) : Follow (Tries Eq) (locate_loop store g slot at' link q) (locate_loop store k slot at' link q) := by
  refine locate_loop.fixpoint_induct store g slot at' link (fun f => ∀ q, Follow (Tries Eq) (f q) (locate_loop store k slot at' link q)) Follow.loop₁ (fun f ih q => ?_) q
  rw [locate_loop]
  walk

end LocalProof
