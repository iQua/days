module
public import Aeneas
@[expose] public section

namespace RustTcpTimer.alloc.collections.btree.map

/-- The ordered map and the still unconsumed part of its range iterator. -/
abbrev BTreeMap (K V _A : Type) := List (K × V)
abbrev Range (K V : Type) := List (K × V)

end RustTcpTimer.alloc.collections.btree.map

namespace RustTcpTimer

/-- Contents in nonincreasing priority order, with ties unspecified. -/
structure alloc.collections.binary_heap.BinaryHeap (T _A : Type) where
  entries : List T

/- Passive fields carried unchanged through TransitionState. No set,
   deque or rational operations are used. -/
abbrev alloc.collections.btree.set.BTreeSet (T _A : Type) := List T
abbrev alloc.collections.vec_deque.VecDeque (T _A : Type) := List T
abbrev num_bigint.biguint.BigUint := Nat
abbrev num_rational.Ratio (T : Type) := T × T

end RustTcpTimer
