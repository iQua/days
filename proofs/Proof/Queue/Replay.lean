import Proof.Queue.Chain
import Proof.Queue.Csv
import Proof.Queue.Link
import Proof.Queue.Sort

namespace EcnProof

open LeanGuard.Shared LeanGuard.Days.Semantics LeanGuard.Days.AqmEventLog

theorem canonical_perm (rs sorted : List Row) (h : canonicalize rs = .ok sorted) :
    sorted.Perm rs := by
  unfold canonicalize at h
  have step {m : Except String Unit} {xs : List Row} :
      (m >>= fun _ => pure xs) = .ok sorted → xs = sorted := by
    cases m <;> simp [Bind.bind, Except.bind, pure, Except.pure]
  have eq := step h
  rw [← eq]
  simpa using QueueSort.qsort_perm (fun a b => decide (key a < key b)) rs.toArray

theorem check_iff (rs : List Row) : checkRows rs = .ok () ↔
    ∃ sorted, canonicalize rs = .ok sorted ∧ consistent sorted ∧
      ∀ r ∈ rs, checkRow decision r = .ok () := by
  unfold checkRows
  cases h : canonicalize rs with
  | error e => simp
  | ok sorted =>
    have perm := canonical_perm _ _ h
    have run : passes {} sorted ↔ consistent sorted ∧ ∀ r ∈ rs, checkRow decision r = .ok () := by
      rw [passes_iff, fresh_iff]
      simp only [perm.mem_iff]
    simp only [Except.ok.injEq, exists_eq_left', ← run]
    change _ ↔ ∃ out, TraceSpec.replayM traceSpec traceSpec.init sorted = .ok out
    cases TraceSpec.replayM traceSpec traceSpec.init sorted <;> simp

/-- Exact representation conditions on typed rows. Same payload ID across
    queues links the packet checks. Each Scalar decision runs independently. -/
theorem check_rows_iff (rs : List Row) :
    (checkRows rs = .ok () ∧ ∀ r ∈ rs, r.capacityBytes ≤ Aqm.maxQueueBytes ∧ kindPresent r) ↔
      ∃ sorted, canonicalize rs = .ok sorted ∧ consistent sorted ∧ ∀ r ∈ rs, executes r := by
  rw [check_iff]
  constructor
  · rintro ⟨⟨sorted, canon, history, rows⟩, widths⟩
    exact ⟨sorted, canon, history, fun r h => (executes_iff r).mpr ⟨rows r h, widths r h⟩⟩
  · rintro ⟨sorted, canon, history, runs⟩
    have all := fun r h => (executes_iff r).mp (runs r h)
    exact ⟨⟨sorted, canon, history, fun r h => (all r h).1⟩, fun r h => (all r h).2⟩

/-- The parser supplies all kind witnesses. The only remaining width
    condition on checked rows is the representation of capacity. -/
theorem check_csv_iff (content : String) :
    (∃ rs, parseCsv content = .ok rs ∧ checkRows rs = .ok () ∧
        ∀ r ∈ rs, r.capacityBytes ≤ Aqm.maxQueueBytes) ↔
      ∃ rs sorted, parseCsv content = .ok rs ∧ canonicalize rs = .ok sorted ∧
        consistent sorted ∧ ∀ r ∈ rs, executes r := by
  constructor
  · rintro ⟨rs, parsed, checked, widths⟩
    obtain ⟨sorted, h⟩ := (check_rows_iff rs).mp
      ⟨checked, fun r mem => ⟨widths r mem, csv_kinds content rs parsed r mem⟩⟩
    exact ⟨rs, sorted, parsed, h⟩
  · rintro ⟨rs, sorted, parsed, h⟩
    obtain ⟨checked, widths⟩ := (check_rows_iff rs).mpr ⟨sorted, h⟩
    exact ⟨rs, parsed, checked, fun r mem => (widths r mem).1⟩

end EcnProof
