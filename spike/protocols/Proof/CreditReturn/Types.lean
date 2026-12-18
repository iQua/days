module
public import Proof.CreditReturn.RawTypes
@[expose] public section

namespace RustCreditReturn
open Aeneas.Std

/-- Logical discriminants in the generic Option equality body from
    core/src/option.rs:2441–2447. The actual selector always supplies a
    Some on the left, bypassing the discriminant read. -/
scoped instance {T : Type} : Discriminant (Option T) Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize

end RustCreditReturn
