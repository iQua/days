module
public import Aeneas
@[expose] public section

namespace RustQueueInit

/-- No allocation or map traversal occurs in the projected constructors.
    The record copies the clock and leaves the packet tag map unobserved. -/
abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)
abbrev num_bigint.biguint.BigUint := Nat

inductive num_bigint.ParseBigIntError where
  | empty
  | invalid

end RustQueueInit
