module
public import Aeneas
@[expose] public section

namespace RustWakeup

/- Iteration order for sets and deques. Maps and exact rational fields
   are inert throughout the wakeup decision. -/
abbrev num_bigint.biguint.BigUint := Nat
abbrev num_rational.Ratio (T : Type) := T × T
abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)
abbrev alloc.collections.btree.set.BTreeSet (T _A : Type) := List T
abbrev alloc.collections.vec_deque.VecDeque (T _A : Type) := List T

end RustWakeup
