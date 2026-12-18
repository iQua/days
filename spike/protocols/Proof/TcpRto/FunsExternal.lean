module
public import Proof.TcpRto.Types
@[expose] public section

namespace RustTcpRto
open Aeneas.Std Result

/-- Rust's branch-frequency hint carries no value (rust-src core/src/intrinsics/mod.rs:684). -/
def core.intrinsics.cold_path : Result Unit := ok ()

/-- The extracted u64::saturating_mul calls the compiler intrinsic at u64.
    Use Aeneas's overflowing unsigned multiplication with its own overflow bit. -/
def core.intrinsics.mul_with_overflow {ty : UScalarTy}
    (_ : core.marker.Copy (UScalar ty)) (x y : UScalar ty) : Result (UScalar ty × Bool) :=
  ok (UScalar.overflowing_mul x y)

end RustTcpRto
