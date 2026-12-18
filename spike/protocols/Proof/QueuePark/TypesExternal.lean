module
public import Aeneas
@[expose] public section

/- A queue's container contents are represented in iteration order. Sets use
   sorted iteration order. Big integers, raw ratios and WFQ tags are
   carried unchanged. No allocator or data-structure internals are modeled. -/
namespace RustQueuePark

abbrev num_bigint.biguint.BigUint := Nat
abbrev num_rational.Ratio (T : Type) := T × T
abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)
abbrev alloc.collections.btree.set.BTreeSet (T _A : Type) := List T
abbrev alloc.collections.vec_deque.VecDeque (T _A : Type) := List T

end RustQueuePark
