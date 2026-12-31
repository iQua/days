import Proof.Accept.Together
import Proof.Accept.Interpret
import Proof.Accept.FalconPair
import Proof.Accept.Images.Falcon

/-! # The unsent Falcon pair in the compiled image -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Host 1 has one generator and holds the sender for flow 1. -/
def source : FalconSource compiled :=
  ⟨nodes[1], hosts[1], 0, _, _, List.mem_of_getElem? (i := 1) rfl, rfl, rfl, rfl, rfl⟩

theorem fresh : source.Unsent := rfl

def tx : falcon.FalconSender :=
  (FalconProof.senderAt hosts[1].swift_receivers 1#u64).get (by rfl)

def rx : falcon.FalconReceiver :=
  (falconReceiver compiled flows[1]).get (by rfl)

attribute [local simp] source tx rx hosts flows compiled packets nodes FalconProof.senderAt FalconProof.receiverAt
attribute [local simp] FalconProof.endsOf FalconProof.entry falconReceiver

/-- At the first cut both bitmaps and every leaf of the four-place ring are empty. -/
theorem window : WindowRows.Checked tx.window tx.window where
  shape := by compute
  scan := by
    refine ⟨[], rfl, by simp, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#usize,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rfl
    · compute
  nodes := by
    intro i lo hi
    change i < 4 at hi
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact ⟨1#usize, rfl, by compute [core.cmp.impls.OrdU64.min]⟩
    · exact ⟨2#usize, rfl, by compute [core.cmp.impls.OrdU64.min]⟩
    · exact ⟨3#usize, rfl, by compute [core.cmp.impls.OrdU64.min]⟩

/-- The window builder stops at the smaller of the next power of two and this limit. -/
theorem places_limit : (1#usize <<< 20#i32 : Result Usize) = ok 1048576#usize := by
  obtain ⟨v, run, val, _⟩ := Protocols.success (Usize.ShiftLeft_IScalar_spec 1#usize 20#i32
    (by decide) (by rcases System.Platform.numBits_eq with h | h <;> simp [h]))
  rw [run]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [val]
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, UScalarTy.numBits, h]

theorem word_copies (x : U64) (n : Usize) :
    alloc.vec.from_elem_global core.clone.CloneU64 x n = ok ⟨lit (List.replicate n.val x)⟩ := by
  rw [clones _ _ (by simp), vslice]

theorem repeat_copies (x : falcon_window.FalconRepeats) (n : Usize) :
    alloc.vec.from_elem_global falcon_window.FalconRepeats.Insts.CoreCloneClone x n =
      ok ⟨lit (List.replicate n.val x)⟩ := by
  rw [clones _ _ rfl, vslice]

theorem reservation_copies (x : image.SwiftRxReservation) (n : Usize) :
    alloc.vec.from_elem_global image.SwiftRxReservation.Insts.CoreCloneClone x n =
      ok ⟨lit (List.replicate n.val x)⟩ := by
  rw [clones _ _ rfl, vslice]

/-- Check the two tables, both timer tokens and the fresh pair against the extracted start function. -/
theorem initial : FalconEnds.Checked compiled flows[1] source.generator source.handle tx rx false where
  start := by
    refine ⟨4#u32, tx, ?_, ?_, window⟩
    · compute [alloc.vec.Vec.into_boxed_slice, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref,
        core.cmp.impls.OrdU64.min, core.cmp.impls.OrdU64.max, lit_sat, lit_max, lit_sum, closedShl, closedShr,
        places_limit, word_copies, repeat_copies, reservation_copies, core.num.U64.MAX, eight, array_val]
    · compute
  later sent := absurd rfl sent
  timeout d set := by cases set
  token := ⟨packets[2], List.mem_of_getElem? (i := 2) rfl, rfl, by compute⟩

end DispatchProof.Accept.Falcon
