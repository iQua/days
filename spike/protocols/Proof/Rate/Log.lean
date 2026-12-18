import Proof.Rate.Row

namespace RateProof

open LeanGuard.Days.MechanismEventLog.RateLog

theorem check_rows_iff (rows : List Row) :
    let sorted := sortedRows rows
    checkRows rows = .ok () ∧ (∀ w ∈ sorted, fits w) ↔
      sorted.IsChain (fun a b => a.key < b.key) ∧
      (∀ id, (sorted.filter (belongs id)).IsChain linked) ∧
      ∀ w ∈ sorted, rowStep w := by
  simp only [check_iff, ← row_iff]
  constructor
  · rintro ⟨⟨order, links, checked⟩, domain⟩
    exact ⟨order, links, fun w h => ⟨checked w h, domain w h⟩⟩
  · rintro ⟨order, links, steps⟩
    exact ⟨⟨order, links, fun w h => (steps w h).1⟩, fun w h => (steps w h).2⟩

theorem original_rows_iff (rows : List Row) :
    checkRows rows = .ok () ∧ (∀ w ∈ rows, fits w) ↔
      (sortedRows rows).IsChain (fun a b => a.key < b.key) ∧
      (∀ id, ((sortedRows rows).filter (belongs id)).IsChain linked) ∧
      ∀ w ∈ rows, rowStep w := by
  simpa only [(sorted_perm rows).mem_iff] using check_rows_iff rows

theorem check_csv_iff (content : String) :
    (∃ rows, parseCsv content = .ok rows ∧ checkRows rows = .ok () ∧ ∀ w ∈ rows, fits w) ↔
      ∃ rows, parseCsv content = .ok rows ∧
        (sortedRows rows).IsChain (fun a b => a.key < b.key) ∧
        (∀ id, ((sortedRows rows).filter (belongs id)).IsChain linked) ∧
        ∀ w ∈ rows, rowStep w := by
  exact exists_congr fun rows => and_congr_right fun _ => original_rows_iff rows

end RateProof
