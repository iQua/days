module
public import Proof.Roce.Types
@[expose] public section

namespace RustRoce
open Aeneas.Std Result

/-- Logical tag read by MIR for Option::eq and Option<!> residuals.
    These declaration-order discriminants do not specify a storage layout. -/
scoped instance {T : Type} : Discriminant (Option T) Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize

/-- Model rust-src core/src/intrinsics/mod.rs:665 as checked. A false
    precondition signals undefined behavior. The sole caller is proved
    to succeed on every residual in RoceProof.residual_none. -/
def core.intrinsics.assume (b : Bool) : Result Unit :=
  if b then ok () else fail .undef

end RustRoce
