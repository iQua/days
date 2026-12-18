module
public import Aeneas
@[expose] public section

/-- A full-range drain consumed to completion is represented by the same
    remaining-element iterator as Aeneas's Vec::into_iter. The allocator
    and the drained vector have no observable state in this iterator. -/
abbrev RustTcpRx.alloc.vec.drain.Drain (T : Type) (_ : Type) :=
  Aeneas.Std.alloc.vec.into_iter.IntoIter T
