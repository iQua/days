module
public import Aeneas
-- Load Rail first so Lean assigns distinct names to the two extractions' Refusal discriminant instances.
public import Proof.Rail.Types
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

/-- The elements a range of a set has yet to return, in ascending order. -/
structure alloc.collections.btree.set.Range (T : Type) : Type where
  rest : List T

/-- The place of a missing key, between the smaller and the greater entries. -/
structure alloc.collections.btree.map.entry.VacantEntry (K : Type) (V : Type) (A : Type) : Type where
  before : List (K × V)
  key : K
  after : List (K × V)

/-- A stored entry, with the entries before and after it. -/
structure alloc.collections.btree.map.entry.OccupiedEntry (K : Type) (V : Type) (A : Type) : Type where
  before : List (K × V)
  key : K
  value : V
  after : List (K × V)

/-- The entries a range has yet to return, in ascending order. -/
structure alloc.collections.btree.map.Range (K : Type) (V : Type) : Type where
  rest : List (K × V)

/-- The entries of a map whose values are yet to return, in ascending order. -/
structure alloc.collections.btree.map.IntoValues (K : Type) (V : Type) (A : Type) : Type where
  rest : List (K × V)

/-- Uninitialized memory. No extracted function reads it. -/
structure core.mem.maybe_uninit.MaybeUninit (T : Type) : Type where
  value : Option T

abbrev num_bigint.biguint.BigUint : Type := Nat

inductive num_bigint.ParseBigIntError : Type where
  | Empty
  | InvalidDigit

end RustTime
