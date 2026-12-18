module
public import Proof.Nvlink.Types
@[expose] public section

open Aeneas.Std Result

namespace RustNvlink

/-- Model the intrinsic in rust-src core/src/intrinsics/mod.rs:653–669
    as a checked operation. The only caller has an Option of the empty type. -/
def core.intrinsics.assume (b : Bool) : Result Unit :=
  if b then ok () else fail .undef

/-- The two match arms in rust-src core/src/result.rs:709–718. The only
    instantiation discards a TryFromIntError, which has no destructor. -/
def core.result.Result.ok {T E : Type _} :
    Aeneas.Std.core.result.Result T E → Result (Option T)
  | .Ok x => .ok (some x)
  | .Err _ => .ok none

end RustNvlink
