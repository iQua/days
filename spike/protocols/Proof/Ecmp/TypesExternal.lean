module
public import Aeneas
@[expose] public section

namespace RustEcmp
open Aeneas.Std

/-- An owning array iterator, observed only via next, is its unconsumed
    suffix. Its original length remains a type index. -/
structure core.array.iter.IntoIter (T : Type u) (_n : Usize) where
  remaining : List T

abbrev core.num.niche_types.NonZeroU32Inner := { x : U32 // x.val ≠ 0 }
abbrev core.str.iter.Bytes := List U8

end RustEcmp
