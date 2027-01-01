import Proof.Pfc.Requests

/-! # The request count only reads the PFC state of each port

Moving telemetry or acknowledgment records between a packet and a
switch leaves the monitor projection of every queue unchanged. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime PfcControl
open AdaptiveProof (readSlice viewVec)

private theorem count_eq {a b : Slice image.SwitchQueueState}
    (eq : a.val.map queuePfc = b.val.map queuePfc)
    (l : event.LinkId) (p i : Usize) (k : Usize) :
    adaptive.pause_requests_loop a l p k i = adaptive.pause_requests_loop b l p k i := by
  rw [adaptive.pause_requests_loop.eq_def, adaptive.pause_requests_loop.eq_def b]
  have len : a.val.length = b.val.length := by simpa using congrArg List.length eq
  by_cases inside : i.val < a.val.length
  · have left : i < Slice.len a := inside
    have there : i.val < b.val.length := len ▸ inside
    have right : i < Slice.len b := there
    have at' := congrArg (·[i.val]?) eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem there,
      Option.map_some, Option.some.injEq] at at'
    have ask : adaptive.port_asks (getElem a.val i.val inside) l p =
        adaptive.port_asks (getElem b.val i.val there) l p := by
      rw [port_asks_refines, port_asks_refines, atLink, atLink, at']
    obtain ⟨j, inc, val⟩ := Validated.increment i (Nat.lt_of_lt_of_le inside a.property)
    have next := count_eq eq l p j
    simp only [left, right, ↓reduceIte, readSlice (i := i) (v := a) (List.getElem?_eq_getElem inside),
      readSlice (i := i) (v := b) (List.getElem?_eq_getElem there), bind_ok, ask, inc, next]
  · have left : ¬ i < Slice.len a := inside
    have there : ¬ i.val < b.val.length := len ▸ inside
    have right : ¬ i < Slice.len b := there
    simp only [left, right, ↓reduceIte]
termination_by a.val.length - i.val
decreasing_by omega

theorem pause_requests_eq {a b : alloc.vec.Vec image.SwitchQueueState}
    (eq : a.val.map queuePfc = b.val.map queuePfc) (l : event.LinkId) (p : Usize) :
    adaptive.pause_requests a.deref l p = adaptive.pause_requests b.deref l p :=
  count_eq (by simp only [viewVec, eq]) l p _ _

end LocalProof
