import Proof.Tcp.History

namespace TcpProof

open LeanGuard.Shared LeanGuard.Days.TcpEventLog

theorem keys_ok (rows : List Row) (last : Option CanonicalEventKey)
    (h : ordered last rows) : canonicalizeTcpRows.checkKeys rows = .ok () := by
  induction rows generalizing last with
  | nil => rfl
  | cons a rest ih =>
    rw [ordered] at h
    have ok := ih _ h.2
    cases rest with
    | nil => rfl
    | cons b rest =>
      have next := h.2
      rw [ordered] at next
      have lt := next.1 _ rfl
      have ne : key a ≠ key b := by
        intro eq
        rw [eq] at lt
        simp [eventKeyLt] at lt
      rw [canonicalizeTcpRows.checkKeys]
      simp only [ne, decide_false, Bool.false_eq_true, ite_false,
        RoceProof.require_iff, lt, ok, and_self]

theorem canonical_iff (rs : List Row) (out : List Row) :
    canonicalizeTcpRows rs = .ok out → rs = out := by
  rw [canonicalizeTcpRows]
  cases canonicalizeTcpRows.checkKeys rs <;> simp

theorem check_iff (rs : List Row) : Total.checkRows rs = .ok () ↔ passes {} rs := by
  have runs : passes {} rs ↔ ∃ s cov, Total.replayCanonicalRowsWithCoverage rs {} = .ok (s, cov) := by
    change (∃ x, TraceSpec.replayM Total.traceSpec Total.traceSpec.init rs = .ok x) ↔ _
    rw [← Total.replayCanonicalRowsWithCoverage_agrees rs {}]
    cases Total.replayCanonicalRowsWithCoverage rs {} <;> simp [Except.mapError, Except.map]
    rename_i pair
    exact ⟨pair.1, pair.2, rfl⟩
  unfold Total.checkRows Total.checkRowsWithCoverage
  cases c : canonicalizeTcpRows rs with
  | error msg =>
    have fail : ¬passes {} rs := by
      intro pass
      have keys := keys_ok rs _ ((by_flow _ _).mp pass).1
      rw [canonicalizeTcpRows, keys] at c
      contradiction
    simp [fail]
  | ok out =>
    have eq := canonical_iff _ _ c
    subst out
    rw [runs]
    simp only
    cases Total.replayCanonicalRowsWithCoverage rs {} <;> simp
    rename_i pair
    exact ⟨fun _ => ⟨pair.1, pair.2, rfl⟩, fun _ => rfl⟩

theorem ordered_iff (rs : List Row) :
    ordered none rs ↔ rs.IsChain (fun a b => eventKeyLt (key a) (key b) = true) := by
  induction rs with
  | nil => simp [ordered]
  | cons a rs ih =>
    cases rs with
    | nil => simp [ordered]
    | cons b rs =>
      rw [List.isChain_cons_cons, ← ih]
      simp [ordered]

/-- The separately totalized reference admits exactly the interleavings
    of extracted Reno and CUBIC executions in canonical EventKey order. -/
theorem check_total_rows_iff (rs : List Row) :
    Total.checkRows rs = .ok () ↔
      rs.IsChain (fun a b => eventKeyLt (key a) (key b) = true) ∧
      ∀ id, fromStart (flowRows id rs) := by
  rw [check_iff, passes_iff, ordered_iff]

theorem original_step_eq (s : ReplayState) (r : Row) (direct : Direct r) :
    stepRow s r = Total.stepRow s r := by
  cases h : r.algorithm with
  | cubic => simp only [stepRow, Total.stepRow, h]; rfl
  | reno => simp only [stepRow, Total.stepRow, h, original_eq r (direct h)]; rfl

theorem original_coverage_eq (s : ReplayState) (rows : List Row) (cov : CoverageState)
    (direct : ∀ r ∈ rows, Direct r) :
    TraceSpec.replayWithObserverM traceSpec observeCoverage s rows cov =
      TraceSpec.replayWithObserverM Total.traceSpec observeCoverage s rows cov := by
  induction rows generalizing s cov with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp direct
    simp only [TraceSpec.replayWithObserverM, traceSpec, Total.traceSpec, original_step_eq s r head]
    cases Total.stepRow s r with
    | error e => rfl
    | ok x => exact ih x _ tail

theorem original_check_eq (rs : List Row) (direct : ∀ r ∈ rs, Direct r) :
    checkRows rs = Total.checkRows rs := by
  unfold checkRows checkRowsWithCoverage Total.checkRows Total.checkRowsWithCoverage
  cases c : canonicalizeTcpRows rs with
  | error e => rfl
  | ok out =>
    have eq := canonical_iff _ _ c
    subst out
    have same : replayCanonicalRowsWithCoverage rs {} = Total.replayCanonicalRowsWithCoverage rs {} :=
      original_coverage_eq {} rs {} direct
    simp only [same]
    rfl

theorem check_rows_by_flow_iff (rs : List Row) (direct : ∀ r ∈ rs, Direct r) :
    checkRows rs = .ok () ↔
      rs.IsChain (fun a b => eventKeyLt (key a) (key b) = true) ∧
      ∀ id, fromStart (flowRows id rs) := by
  rw [original_check_eq _ direct, check_total_rows_iff]

theorem check_cubic_rows_iff (rs : List Row) (cubic : ∀ r ∈ rs, r.algorithm = .cubic) :
    checkRows rs = .ok () ↔
      rs.IsChain (fun a b => eventKeyLt (key a) (key b) = true) ∧
      ∀ id, fromStart (flowRows id rs) := by
  exact check_rows_by_flow_iff _ fun r h => by simp only [Direct, cubic r h, reduceCtorEq, false_implies]

end TcpProof
