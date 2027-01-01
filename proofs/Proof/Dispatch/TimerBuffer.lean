import Proof.Dispatch.Completion

/-! # The reusable timer buffer, before and after a call -/

namespace DispatchProof.Into

open Aeneas Aeneas.Std Result RustTime Completion

/-- The timer buffer of a state. -/
def held (x : Rust) : List scalar.SupersededTimer := x.superseded_timers.val

/-- The state with an empty timer buffer. -/
def emptied (x : Rust) : Rust := { x with superseded_timers := alloc.vec.Vec.new _ }

theorem vec_empty {α : Type} {v : alloc.vec.Vec α} (none' : v.val = []) : v = alloc.vec.Vec.new α := by
  rw [alloc.vec.Vec.eq_iff]
  simpa using none'

theorem idle {x : Rust} (none' : held x = []) : emptied x = x := by
  simp only [emptied, ← vec_empty none']

theorem cleared (y : Rust) : held (emptied y) = [] := rfl

end DispatchProof.Into
