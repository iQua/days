import Proof.TcpTimer.Order
import Proof.Words

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar
open private LeanGuard.Days.Transport.keyLt from LeanGuard.Days.Transport

abbrev Children := alloc.vec.Vec Event

theorem parent_order (a b : EventKey) :
    core.cmp.PartialOrd.le.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey a b =
      ok (!LeanGuard.Days.Transport.keyLt (witnessKey b) (witnessKey a)) := by
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp,
    cmp_refines, order_refines, bind_tc_ok, bind_ok]
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  split_ifs <;> simp [lt, DaysExecutor.EventKey.lexLT, key] at * <;> omega

theorem child_rejected (parent child : Event) (children : Children)
    (h : ¬ key parent.key < key child.key) :
    TransitionState.insert_child parent child children =
      ok (.Err (.NonMonotoneChild parent.key child.key), children) := by
  simp [TransitionState.insert_child, parent_order, order_refines, h]

theorem child_added (parent child : Event) (children : Children)
    (h : key parent.key < key child.key) (room : children.val.length < Usize.max) :
    ∃ out, TransitionState.insert_child parent child children = ok (.Ok (), out) ∧
      out.val = children.val ++ [child] := by
  obtain ⟨out, push, val⟩ := Protocols.success (alloc.vec.Vec.push_spec children child room)
  exact ⟨out, by simp [TransitionState.insert_child, parent_order, order_refines, h, push], val⟩

/-- The Aeneas Vec size guard is reached only on a strictly later child. -/
theorem child_full (parent child : Event) (children : Children)
    (h : key parent.key < key child.key) (full : children.val.length = Usize.max) :
    TransitionState.insert_child parent child children = fail .maximumSizeExceeded := by
  have h32 : U32.max ≤ Usize.max := by scalar_tac
  have push : children.push child = fail .maximumSizeExceeded := by
    unfold alloc.vec.Vec.push
    simp [full, Nat.not_le.mpr (Nat.lt_succ_of_le h32)]
  simp [TransitionState.insert_child, parent_order, order_refines, h, push]

end TcpTimerProof
