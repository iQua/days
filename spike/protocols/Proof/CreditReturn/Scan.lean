import Proof.CreditReturn.Step

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar

abbrev Outcome := core.result.Result (Option CreditReturnPlan) ExecutionError

/-- List semantics of iter_mut, find, map, transpose and flatten at
    scalar.rs:7643–7677. Both closure calls are extracted. The traversal
    and movement of borrows across the callbacks are composed in Lean. -/
def scan (flow bytes node : U64) :
    Option U64 → List CreditIngressState → Result (Outcome × List CreditIngressState)
  | _, [] => ok (.Ok none, [])
  | incoming, s :: ss => do
    let (hit, incoming') ← testIngress incoming s
    if hit then
      let (r, t) ← release flow bytes node s
      ok (r, t :: ss)
    else
      let (r, ts) ← scan flow bytes node incoming' ss
      ok (r, s :: ts)

theorem scan_miss (flow bytes node : U64) (incoming : Option U64)
    (ss : List CreditIngressState)
    (miss : ∀ s ∈ ss, some s.controlled_link ≠ incoming) :
    scan flow bytes node incoming ss = ok (.Ok none, ss) := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    simp only [List.forall_mem_cons] at miss
    simp [scan, testIngress_exact, miss.1, ih miss.2]

/-- Works for both Ok and Err, fixing the first match even when more
    trackers later in the list share a controlled link. -/
theorem scan_first (flow bytes node : U64) (pre rest : List CreditIngressState)
    (s t : CreditIngressState) (out : Outcome)
    (first : ∀ a ∈ pre, a.controlled_link ≠ s.controlled_link)
    (run : release flow bytes node s = ok (out, t)) :
    scan flow bytes node (some s.controlled_link) (pre ++ s :: rest) =
      ok (out, pre ++ t :: rest) := by
  induction pre with
  | nil => simp [scan, testIngress_exact, run]
  | cons a pre ih =>
    simp only [List.forall_mem_cons] at first
    simp [scan, testIngress_exact, first.1, ih first.2]

theorem scan_first_fault (flow bytes node : U64) (pre rest : List CreditIngressState)
    (s : CreditIngressState) (first : ∀ a ∈ pre, a.controlled_link ≠ s.controlled_link)
    (bad : bytes.val ≠ 0 ∧ s.unit_bytes.val = 0) :
    scan flow bytes node (some s.controlled_link) (pre ++ s :: rest) =
      fail .divisionByZero := by
  have run := release_exact flow bytes node s
  dsimp only at run
  rw [ite_eq_left bad] at run
  induction pre with
  | nil => simp [scan, testIngress_exact, run]
  | cons a pre ih =>
    simp only [List.forall_mem_cons] at first
    simp [scan, testIngress_exact, first.1, ih first.2]

end CreditReturnProof
