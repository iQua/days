import Proof.Dispatch.SmallImage

/-! # The terms of compiled images

`tests/accept_images.rs` writes each image as the `Debug` text of Rust. Here the numbers and the lists of
that text get their Lean types from the place where they stand: `#5` is a word of the width that the field
has, `list![..]` a vector, slice, array, queue or set, and `#none` a missing value or the constructor `None`. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std RustTime
open Lean Elab Term Meta

/-- The type that a term must have. -/
def wanted (ty : Option Expr) : TermElabM Expr := do
  let some ty := ty | throwError "no type is known here"
  whnf (← instantiateMVars ty)

scoped syntax (name := word) "#" noWs num : term
scoped syntax (name := listed) "list![" term,* "]" : term
scoped syntax (name := missing) "#none" : term

elab_rules : term <= ty
  | `(#$n:num) => do
    let is ← wanted ty
    if is.isAppOfArity ``UScalar 1 then
      let stx ← match is.appArg!.constName! with
        | ``UScalarTy.U8 => `($n#u8)
        | ``UScalarTy.U16 => `($n#u16)
        | ``UScalarTy.U32 => `($n#u32)
        | ``UScalarTy.U64 => `($n#u64)
        | ``UScalarTy.U128 => `($n#u128)
        | ``UScalarTy.Usize => `($n#usize)
        | width => throwError "no literal of {width}"
      elabTerm stx ty
    else if is.isAppOfArity ``IScalar 1 && is.appArg!.isConstOf ``IScalarTy.I64 then
      elabTerm (← `($n#i64)) ty
    else elabTerm n ty

private theorem lengthParts {α : Type} (xs ys : List α) :
    (List.append xs ys).length = xs.length + ys.length := List.length_append

/-- The filter of BBR for the aggregation of ACKs. -/
def ten {T : Type} (l : List T) (all : l.length = 10 := by rfl) : Aeneas.Std.Array T 10#usize := Aeneas.Std.Array.from l (by simpa using all)

open DispatchProof.Small (vec slice) in
elab_rules : term <= ty
  | `(list![$rows,*]) => do
    let is ← wanted ty
    let head := is.getAppFn.constName?.getD Name.anonymous
    let stx ←
      if head == ``Slice then `(slice [$rows,*])
      else if head == ``image.TcpReceivers then `(.Plain (slice [$rows,*]))
      else if head == ``Aeneas.Std.Array then
        if rows.getElems.size == 10 then `(ten [$rows,*]) else `(DispatchProof.Small.eight [$rows,*])
      else if head == ``alloc.vec.Vec then do
        -- Large list literals introduce untyped local bindings. Keep the
        -- element type available when the length proof is elaborated.
        let items := rows.getElems
        if items.size ≤ 32 then `(vec [$rows,*])
        else
          let mut values ← `([])
          for start in [0:items.size:24] do
            let chunk := items.extract start (start + 24)
            values ← `(List.append $values [$chunk,*])
          `(vec $values (by simp only [lengthParts]; decide))
      else if head == ``alloc.collections.vec_deque.VecDeque then `(⟨[$rows,*], 0⟩)
      else `(⟨[$rows,*]⟩)
    elabTerm stx ty

elab_rules : term <= ty
  | `(#none) => do
    if (← wanted ty).isAppOf ``Option then elabTerm (← `(none)) ty else elabTerm (← `(.None)) ty

/-- Initial SACK rows in the compiled image use the same empty rings as Rust. -/
def emptyRanges : sack.ring.RangeRing := ⟨alloc.vec.Vec.new _, 0#usize, 0#usize⟩

def freshSender : sack.SackSender := ⟨emptyRanges, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

def freshReceiver : sack.SackReceiver := ⟨emptyRanges, emptyRanges⟩

/-- A flow with BBR that has not started has no place for the records of its packets. -/
def freshPackets : bbr.packets.Packets := ⟨alloc.vec.Vec.new _⟩

theorem freshSender_new : sack.SackSender.new = Result.ok freshSender := by
  simp only [sack.SackSender.new, sack.ring.RangeRing.new, bind_ok, freshSender, emptyRanges]

theorem freshReceiver_new : sack.SackReceiver.new = Result.ok freshReceiver := by
  simp only [sack.SackReceiver.new, sack.ring.RangeRing.new, bind_ok, freshReceiver, emptyRanges]

end DispatchProof.Accept
