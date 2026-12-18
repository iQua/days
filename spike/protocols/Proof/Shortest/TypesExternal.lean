module
public import Aeneas
@[expose] public section

namespace RustShortest

/-- Vector order matters when distances tie. -/
abbrev alloc.collections.binary_heap.BinaryHeap (T : Type) (_ : Type) := List T

end RustShortest
