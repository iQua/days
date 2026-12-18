module
public import Aeneas
@[expose] public section

namespace RustTcpLedger.alloc.collections.btree.map

/-- The observable BTreeMap contents, in increasing key order. All callers
    use the global allocator. Its allocation state is outside the model. -/
abbrev BTreeMap (K V _A : Type) := List (K × V)

/-- The entry's borrowed map and key are captured by the backward function.
    Only an occupied slot supplies an initial value to or_default. -/
abbrev entry.OccupiedEntry (_K V _A : Type) := V
abbrev entry.VacantEntry (_K _V _A : Type) := Unit

end RustTcpLedger.alloc.collections.btree.map
