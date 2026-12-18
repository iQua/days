module
public import Aeneas
@[expose] public section

/-- Model a BTreeSet by its keys in iteration order. The representation
    is used only for removal. -/
abbrev RustQueueLeave.alloc.collections.btree.set.BTreeSet (T _A : Type) := List T
