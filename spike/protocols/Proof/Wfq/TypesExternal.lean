module
public import Aeneas
@[expose] public section

namespace RustWfq

/-- Only Ratio<BigUint> occurs in this extraction. Represent the value
    exactly, independent of allocation and numerator storage. -/
abbrev num_bigint.biguint.BigUint := Nat
abbrev num_rational.Ratio (_T : Type) := Rat

/-- Parsing is absent from these helpers. -/
abbrev num_bigint.ParseBigIntError := Unit

/-- Map entries have distinct keys. Tree balancing is unobservable here. -/
abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)

end RustWfq
