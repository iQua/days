module
public import Aeneas
@[expose] public section

/-! # Lean models of the library types inside the Scalar state

Reviewed, not extracted: these definitions are part of the trusted base
(`proofs/THREAT_MODEL.md`). As ordinary definitions they add nothing to
Lean's axioms. Only library types belong here. A `days_executor` item must
be extracted, never modelled.

* A `VecDeque` is its contents in order. Where the ring wraps depends on
  its capacity and history, so `ring` stands for that hidden state and
  every operation changes it by an opaque function. A theorem therefore
  holds for every wrap point.
* A `BTreeMap` or `BTreeSet` is its entries in ascending key order.
* A `BigUint` is a natural number.

Allocation never fails in these models, as in the rest of the proofs. -/

namespace RustTime

open Aeneas Aeneas.Std

structure alloc.collections.vec_deque.VecDeque (T : Type) (A : Type) : Type where
  contents : List T
  ring : Nat

structure alloc.collections.btree.map.BTreeMap (K : Type) (V : Type) (A : Type) : Type where
  entries : List (K × V)

structure alloc.collections.btree.set.BTreeSet (T : Type) (A : Type) : Type where
  entries : List T

/-- The elements an iterator over a set has yet to return, in ascending order. -/
structure alloc.collections.btree.set.Iter (T : Type) : Type where
  rest : List T

abbrev num_bigint.biguint.BigUint : Type := Nat

inductive num_bigint.ParseBigIntError : Type where
  | Empty
  | InvalidDigit

end RustTime
