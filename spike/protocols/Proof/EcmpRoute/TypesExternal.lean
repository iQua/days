module
public import Aeneas
@[expose] public section

namespace RustEcmpRoute
open Aeneas.Std

/-- The iterator borrows the remaining suffix and remembers the nonzero width. -/
structure core.slice.iter.Windows (T : Type u) where
  rest : Slice T
  width : Usize
  positive : width.val ≠ 0

abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)

end RustEcmpRoute
