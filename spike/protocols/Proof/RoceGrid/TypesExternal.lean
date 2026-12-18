module
public import Aeneas
@[expose] public section

namespace RustRoceGrid

/- The full SimulationImage carries these collections. None of the grid
   or packet bounds accesses them. Use the iteration-order views shared
   with the scheduler extraction. -/
abbrev alloc.collections.btree.map.BTreeMap (K V _A : Type) := List (K × V)
abbrev alloc.collections.btree.set.BTreeSet (T _A : Type) := List T
abbrev alloc.collections.vec_deque.VecDeque (T _A : Type) := List T

end RustRoceGrid
