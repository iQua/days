import LeanGuard.Shared.Check

namespace RoceProof

theorem require_iff {α : Type} (line : Nat) (b : Bool) (msg : String)
    (f : Unit → Except String α) (out : α) :
    (LeanGuard.Shared.require line b msg >>= f) = .ok out ↔ b = true ∧ f () = .ok out := by
  cases b <;> simp [LeanGuard.Shared.require, Bind.bind, Except.bind, throw, throwThe]
  rfl

theorem require_last_iff (line : Nat) (b : Bool) (msg : String) :
    LeanGuard.Shared.require line b msg = .ok () ↔ b = true := by
  cases b <;> constructor <;> intro <;> first | rfl | contradiction

end RoceProof
