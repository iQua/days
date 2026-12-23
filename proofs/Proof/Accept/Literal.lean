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
    else elabTerm n ty

open DispatchProof.Small (vec slice) in
elab_rules : term <= ty
  | `(list![$rows,*]) => do
    let is ← wanted ty
    let head := is.getAppFn.constName?.getD Name.anonymous
    let stx ←
      if head == ``Slice then `(slice [$rows,*])
      else if head == ``Aeneas.Std.Array then `(DispatchProof.Small.eight [$rows,*])
      else if head == ``alloc.vec.Vec then `(vec [$rows,*])
      else if head == ``alloc.collections.vec_deque.VecDeque then `(⟨[$rows,*], 0⟩)
      else `(⟨[$rows,*]⟩)
    elabTerm stx ty

elab_rules : term <= ty
  | `(#none) => do
    if (← wanted ty).isAppOf ``Option then elabTerm (← `(none)) ty else elabTerm (← `(.None)) ty

end DispatchProof.Accept
