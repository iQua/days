module
public import Proof.DepthStore.Types
@[expose] public section

namespace RustDepthStore
open Aeneas.Std Result

/-- Residual of Option::branch. Its sole inhabitant is None. -/
scoped instance : Discriminant (Option Never) Isize where
  read_discriminant
    | none => 0#isize
    | some x => nomatch x

def core.intrinsics.assume (b : Bool) : Result Unit := massert b

end RustDepthStore
