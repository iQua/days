module
public import Proof.Tcp.Types
public import Proof.TcpRto.FunsExternal
@[expose] public section

namespace RustTcp
open Aeneas.Std Result

abbrev core.intrinsics.cold_path := RustTcpRto.core.intrinsics.cold_path

abbrev core.intrinsics.mul_with_overflow {ty : UScalarTy} :=
  RustTcpRto.core.intrinsics.mul_with_overflow (ty := ty)

/-- uint_macros.rs:2494. Rust checked exponentiation returns None
    precisely when the natural power exceeds the unsigned bound. -/
def core.num.U128.checked_pow (x : U128) (n : U32) : Result (Option U128) :=
  ok (UScalar.tryMkOpt .U128 (x.val ^ n.val))

/-- uint_macros.rs:3729. Use checked arithmetic. The K proof establishes
    that the exponent-three call never overflows. -/
def core.num.U128.pow (x : U128) (n : U32) : Result U128 :=
  UScalar.tryMk .U128 (x.val ^ n.val)

end RustTcp
