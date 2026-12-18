import Proof.Round.Class

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result RustRound.scalar Aeneas.Std.alloc.vec
open LeanGuard.Days.Semantics

abbrev ordinary :=
  TransitionState.switch_tx_ready.closure_8.closure.Insts.CoreOpsFunctionFnOnceTupleShared6ResidentPacketBool.call_once
abbrev creditPort :=
  TransitionState.switch_credit_tx_ready.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleShared6ResidentPacketBool.call_once

def descriptor (r : ResidentPacket) := packet r.descriptor

/-- Both post-removal predicates read the count of quanta, not an
    eligibility-filtered view of the remaining class members. -/
theorem resident_class_refines (q : Vec U64) (i : Usize) (r : ResidentPacket) :
    ordinary (q, i) r = ok (belongs q.len i r.descriptor) ∧
    creditPort (q, i) r = ok (belongs q.len i r.descriptor) := by
  have cls := scheduler_class_refines r.descriptor.flow q.len
    r.descriptor.id.val r.descriptor.size_bytes.val
  suffices h : ordinary (q, i) r = ok (belongs q.len i r.descriptor) by exact ⟨h, h⟩
  change (do
    let c ← scheduler_class r.descriptor.flow q.len
    RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      c (some i)) = _
  simp only [belongs, packet]
  split at cls
  · rename_i zero
    simp [cls, zero, RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq_loop]
    change ¬(1#isize).val = 0
    simp
  · obtain ⟨k, found, small, eq⟩ := cls
    have iff : (packetClass (descriptor r) q.len.val = i.val ∧ i.val < q.len.val) ↔
        k.val = i.val := by unfold descriptor packet; omega
    simp only [descriptor, packet] at iff
    simp only [found, bind_tc_ok, RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      RustRound.core.option.Option.Insts.CoreCmpPartialEqOption.eq_loop,
      core.cmp.impls.PartialEqUsize.eq, liftFun2, UScalar.eq_equiv, iff]

def nonempty (n selected : Nat) (p : Packet) (waiting : List Packet) : Bool :=
  waiting.any fun x => x.id != p.id && packetClass x n == selected

def inClass (n selected : Nat) (r : ResidentPacket) : Bool :=
  packetClass (descriptor r) n == selected

theorem drain_scan (q : Vec U64) (i : Usize) (xs : List ResidentPacket) (valid : i.val < q.len.val) :
    xs.anyM (ordinary (q, i)) = ok (xs.any (inClass q.len.val i.val)) ∧
    xs.anyM (creditPort (q, i)) = ok (xs.any (inClass q.len.val i.val)) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have eq : belongs q.len i x.descriptor = inClass q.len.val i.val x := by
      apply Bool.eq_iff_iff.mpr
      simp only [belongs, inClass, descriptor, decide_eq_true_eq, beq_iff_eq, valid, and_true]
    obtain ⟨left, right⟩ := resident_class_refines q i x
    simp only [List.anyM_cons, left, right, bind_tc_ok, eq, List.any_cons]
    cases inClass q.len.val i.val x
    · exact ih
    · exact ⟨rfl, rfl⟩

/-- Once the selected position has been removed from the physical queue,
    any remaining packet of its class retains the grant, even when paused.
    Only collisions with the selected payload need exclusion. -/
theorem drain_refines (q : Vec U64) (i : Usize) (p : Packet) (left right : List ResidentPacket)
    (valid : i.val < q.len.val)
    (unique : ∀ x ∈ left ++ right, (descriptor x).id ≠ p.id) :
    let before := left.map descriptor ++ p :: right.map descriptor
    (left ++ right).anyM (ordinary (q, i)) = ok (nonempty q.len.val i.val p before) ∧
    (left ++ right).anyM (creditPort (q, i)) = ok (nonempty q.len.val i.val p before) := by
  have eq : nonempty q.len.val i.val p (left.map descriptor ++ p :: right.map descriptor) =
      (left ++ right).any (inClass q.len.val i.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [nonempty, inClass, List.any_eq_true, List.mem_append, List.mem_cons, List.mem_map,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    grind
  dsimp only
  rw [eq]
  exact drain_scan q i _ valid

end RoundProof.Drr
