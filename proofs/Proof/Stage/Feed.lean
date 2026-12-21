import Proof.Stage.HostSpec
import Proof.Stage.Progress

/-! Read contract for a finite iterator. The state is private to the Rust
caller. In particular an absent predecessor is one item with no candidate,
distinct from the end of the iterator. -/

namespace StageProof

open Aeneas Aeneas.Std Result

abbrev Feed (S α : Type) := core.ops.function.FnMut S Unit (Option α)

def Reads {S α : Type} (read : Feed S α) : S → List α → Prop
  | s, [] => ∃ t, read.call_mut s () = ok (none, t)
  | s, x :: xs => ∃ t, read.call_mut s () = ok (some x, t) ∧ Reads read t xs

end StageProof
