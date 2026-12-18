import Proof.Tcp.Canonical

namespace TcpProof

open LeanGuard.Shared LeanGuard.Days.TcpEventLog

private theorem invert (spec : TraceSpec) (s out : spec.State) (r : spec.Row) (rs : List spec.Row)
    (run : TraceSpec.Replay spec s (r :: rs) out) :
    ∃ mid, spec.step s r = .ok mid ∧ TraceSpec.Replay spec mid rs out := by
  cases run with
  | cons step tail => exact ⟨_, step, tail⟩

theorem replay_flow (id : Nat) (s out : ReplayState) (rs : List Row)
    (direct : ∀ r ∈ rs, r.flowId = id → Direct r)
    (run : TraceSpec.Replay traceSpec s rs out) :
    logged s.flows[id]? (flowRows id rs) := by
  induction rs generalizing s with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨mid, step, rest⟩ := invert _ _ _ _ _ run
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp direct
    change stepRow s r = .ok mid at step
    obtain ⟨readyStep, pre, post, event, eq⟩ := (row_iff s mid r).mp step
    have next := ih mid tail rest
    rw [← eq] at next
    by_cases same : r.flowId = id
    · subst id
      simp only [flowRows, List.filter_cons, beq_self_eq_true, ite_true, logged]
      exact ⟨⟨readyStep.2.2, readyStep.2.1, pre, post, (direct_iff r (head rfl)).mp event⟩,
        by simpa [advance, snapshotState, flowRows] using next⟩
    · simpa [flowRows, advance, Std.HashMap.getElem?_insert, same] using next

/-- Other flows may take the opaque credit branch of the shipped reference. -/
theorem checked_flow (id : Nat) (rs : List Row) (checked : checkRows rs = .ok ())
    (direct : ∀ r ∈ rs, r.flowId = id → Direct r) :
    fromStart (flowRows id rs) := by
  unfold checkRows at checked
  cases c : checkRowsWithCoverage rs with
  | error e => rw [c] at checked; contradiction
  | ok cov =>
    obtain ⟨xs, out, canon, run⟩ := checkRowsWithCoverage_sound c
    have same := canonical_iff _ _ canon
    subst xs
    apply (logged_fresh_iff _).mp
    simpa [traceSpec] using replay_flow id {} out rs direct run

theorem checked_cubic_flow (id : Nat) (rs : List Row) (checked : checkRows rs = .ok ())
    (cubic : ∀ r ∈ rs, r.flowId = id → r.algorithm = .cubic) :
    fromStart (flowRows id rs) := by
  apply checked_flow id rs checked
  intro r h eq
  simp [Direct, cubic r h eq]

theorem check_total_csv_iff (csv : String) (allowEmpty : Bool) :
    (parseCsv csv allowEmpty >>= Total.checkRows) = .ok () ↔
      ∃ rs, parseCsv csv allowEmpty = .ok rs ∧
      rs.IsChain (fun a b => eventKeyLt (key a) (key b) = true) ∧
      ∀ id, fromStart (flowRows id rs) := by
  cases parseCsv csv allowEmpty <;> simp [Bind.bind, Except.bind, check_total_rows_iff]

theorem check_csv_iff (csv : String) (allowEmpty : Bool)
    (direct : ∀ rs, parseCsv csv allowEmpty = .ok rs → ∀ r ∈ rs, Direct r) :
    (parseCsv csv allowEmpty >>= checkRows) = .ok () ↔
      ∃ rs, parseCsv csv allowEmpty = .ok rs ∧
      rs.IsChain (fun a b => eventKeyLt (key a) (key b) = true) ∧
      ∀ id, fromStart (flowRows id rs) := by
  rw [← check_total_csv_iff]
  cases h : parseCsv csv allowEmpty with
  | error e => rfl
  | ok rs =>
    change checkRows rs = .ok () ↔ Total.checkRows rs = .ok ()
    rw [original_check_eq rs (direct rs h)]

end TcpProof
