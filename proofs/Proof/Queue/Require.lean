import LeanGuard.Shared.Check

namespace EcnProof

theorem require_last_iff (line : Nat) (b : Bool) (msg : String) :
    LeanGuard.Shared.require line b msg = .ok () ↔ b = true := by
  cases b <;> constructor <;> intro <;> first | rfl | contradiction

end EcnProof
