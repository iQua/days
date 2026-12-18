module
public import Proof.Nvlink.RawTypes
@[expose] public section

/-- As in the DCQCN proof, retain the single field of the wrapper at
    rust-src core/src/num/error.rs:9 when extracting TryFrom. -/
abbrev RustNvlink.core.num.error.TryFromIntError := RustNvlink.core.num.error.IntErrorKind

namespace RustNvlink
open Aeneas.Std

/-- Rust core::option::Option has implicit discriminants None=0, Some=1.
    This is the tag read by Charon's MIR, not the enum's storage layout. -/
scoped instance {T : Type} : Discriminant (Option T) Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize

end RustNvlink
