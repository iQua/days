import Proof.Seeded.Guard
import Proof.Seeded.Witness

/-!
# Kernel witness for the seeded matrix bridge

The checker's matrix of the CI collective in `Witness.lean`, and of both seeded all-to-alls in
`lean/fixtures/days/protocols/collective_operations_a2a_seeded_roce_executor_accept.csv`: a dispatch
and the combine that sends its transpose.
-/

namespace SeededGuardWitness

open SeededSpec SeededGuard

/-- The certificate's parameters `7;0;0;<transpose>;8;2;16;100;zipf1`. -/
def certificate (transpose : Bool) : LeanGuard.Days.Collective.SeededMatrix.Params :=
  ⟨7, 0, 0, transpose, 8, 2, 16, 100, .zipf1⟩

/-- The checker derives the matrix that the CI collective ships. -/
theorem captured_matrix :
    (LeanGuard.Days.Collective.SeededMatrix.bytes ⟨11, 3, 1, false, 8, 3, 2, 2, .zipf1⟩ 4).map
      Array.toList = some SeededWitness.captured.bytes :=
  (bytes_eq _ 4 (2 ^ 64 - 1) (by decide) (by decide) (by decide)).trans SeededWitness.spec_bytes

theorem dispatch_matrix :
    (LeanGuard.Days.Collective.SeededMatrix.bytes (certificate false) 4).map Array.toList =
      some [0, 800, 400, 1400, 500, 0, 300, 1500, 100, 900, 0, 1500, 400, 600, 400, 0] :=
  (bytes_eq _ 4 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)

theorem combine_matrix :
    (LeanGuard.Days.Collective.SeededMatrix.bytes (certificate true) 4).map Array.toList =
      some [0, 500, 100, 400, 800, 0, 900, 600, 400, 300, 0, 400, 1400, 1500, 1500, 0] :=
  (bytes_eq _ 4 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)

/-- Eight experts do not divide among three ranks. -/
theorem uneven_refused :
    (LeanGuard.Days.Collective.SeededMatrix.bytes (certificate false) 3).map Array.toList = none :=
  (bytes_eq _ 3 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)

end SeededGuardWitness
