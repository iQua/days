module
public import Aeneas
@[expose] public section

namespace RustPairing

abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)

end RustPairing
