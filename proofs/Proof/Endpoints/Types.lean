module
public import Proof.Endpoints.RawTypes
@[expose] public section

-- The SHA-256 before sharing types is in RawTypes. Keep this marker here
-- so compiler-mutation.sh selects joint extraction for Endpoints.
/-- As in Time, the pinned TryFromIntError wraps the IntErrorKind that
Aeneas returns directly for a failed integer conversion. -/
abbrev RustEndpoints.core.num.error.TryFromIntError := RustEndpoints.core.num.error.IntErrorKind

namespace RustEndpoints
open Aeneas.Std

/-- The extracted Option equality for Swift's optional PLB settings reads
the logical discriminant. Rust numbers None and Some in declaration order. -/
scoped instance optionDiscriminant {α : Type u} : Discriminant (Option α) Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize

end RustEndpoints
