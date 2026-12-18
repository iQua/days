import Proof.Tcp.Controller

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp
open LeanGuard.Days.TcpEventLog

def Direct (r : Row) : Prop :=
  r.algorithm = .reno → r.kind ≠ .newAck ∨ r.before.phase ≠ .congestionAvoidance

theorem direct_iff (r : Row) (h : Direct r) : transition r ↔ totalTransition r := by
  cases a : r.algorithm with
  | cubic => simp [transition, totalTransition, a]
  | reno => simp only [transition, totalTransition, a, original_eq _ (h a)]

theorem local_step (e : Input) (r : Row) (s : TcpCongestionControl)
    (valid : Valid s) (positive : e.positive) :
    ∃ x, e.run s = ok (e.flag s, x) ∧ Valid x ∧ mss x = mss s ∧ algorithm x = algorithm s ∧
      (totalTransition (e.row r s) ↔ r.after = view x) := by
  cases s with
  | Reno s =>
    obtain ⟨x, run, m, bound, step⟩ := reno_run e r s valid
    obtain ⟨_, after, alg, _⟩ := row_data e r (.Reno s)
    refine ⟨_, run, ⟨m.symm ▸ valid.1, bound⟩, congrArg UScalar.val m, rfl, ?_⟩
    simp only [totalTransition, alg, algorithm, step, after, view, Except.ok.injEq, eq_comm]
  | Cubic s =>
    obtain ⟨x, run, m, step⟩ := cubic_run e r s valid positive
    obtain ⟨y, both, _, accepted⟩ := cubic_run e {r with after := cubic x} s valid positive
    rw [run] at both
    have same := TcpCongestionControl.Cubic.inj (Prod.mk.inj (Result.ok_injective both)).2
    subst y
    obtain ⟨before, after, _, _⟩ := row_data e {r with after := cubic x} (.Cubic s)
    have h := check_preserves_profile _ (before.symm ▸ valid.2) (accepted.mpr rfl)
    rw [after] at h
    refine ⟨_, run, ⟨m.symm ▸ valid.1, h⟩, congrArg UScalar.val m, rfl, ?_⟩
    simp only [totalTransition, (row_data e r (.Cubic s)).2.2.1, algorithm, step, view]

/-- No shape hypothesis on the candidate after-state. The extracted result
    is accepted exactly when the independent row checks pass and all fields match. -/
theorem step_row_refines (e : Input) (r : Row) (s : TcpCongestionControl)
    (valid : Valid s) (positive : e.positive) (direct : Direct (e.row r s)) :
    ∃ x, e.run s = ok (e.flag s, x) ∧ Valid x ∧ mss x = mss s ∧ algorithm x = algorithm s ∧
      ∀ prior out : ReplayState,
        (stepRow prior (e.row r s) = .ok out ↔ ready prior (e.row r s) ∧
          r.after = view x ∧ advance prior (e.row r s) = out) := by
  obtain ⟨x, run, good, m, alg, matchRow⟩ := local_step e r s valid positive
  obtain ⟨before, after, a, width⟩ := row_data e r s
  refine ⟨x, run, good, m, alg, ?_⟩
  intro prior out
  rw [row_iff, direct_iff _ direct, matchRow, before, after, a, width]
  constructor
  · exact fun ⟨domain, _, _, eq, tail⟩ => ⟨domain, eq, tail⟩
  · rintro ⟨domain, eq, tail⟩
    refine ⟨domain, valid_shape s _ valid, ?_, eq, tail⟩
    rw [eq, ← alg, ← m]
    exact valid_shape x _ good

end TcpProof
