module
public import Aeneas
@[expose] public section

/- Containers, weights and tags in unrelated image fields are carried unchanged. -/
namespace RustQueueValidate

abbrev num_bigint.biguint.BigUint := Nat
abbrev num_rational.Ratio (T : Type) := T × T
abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)
abbrev alloc.collections.btree.set.BTreeSet (T _A : Type) := List T
abbrev alloc.collections.vec_deque.VecDeque (T _A : Type) := List T

end RustQueueValidate
