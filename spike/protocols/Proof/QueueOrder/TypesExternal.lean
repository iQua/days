module
public import Aeneas
@[expose] public section

namespace RustQueueOrder

/-- Only the contents are visible to the scheduler. Allocator behavior is
    outside the model. A set is used solely for its emptiness predicate. -/
abbrev alloc.collections.btree.set.BTreeSet (T _A : Type) := List T

structure alloc.collections.vec_deque.VecDeque (T _A : Type) where
  items : List T

end RustQueueOrder
