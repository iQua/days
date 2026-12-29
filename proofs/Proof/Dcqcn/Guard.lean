import Proof.Dcqcn.CoverageSpec

/-! Sufficient conditions for LeanGuard to accept one DCQCN controller row. -/

namespace DcqcnProof

open LeanGuard.Days.Dcqcn LeanGuard.Days LeanGuard.Shared

/-- Both phases after arrival include instants at the event time. A live
advance must apply at least one increase or decrease. -/
theorem checkRow_ok (row : DcqcnEventLog.Row) (hc : validConfig row.config = true)
    (hb : validState row.config row.before = true) (ha : validState row.config row.after = true)
    (hphase : row.key.phase ≤ 2)
    (hbound : row.boundNs = row.key.timeNs + min row.key.phase 1)
    (hkind : (row.kind = .feedback ∧ row.key.phase = 0 ∧ row.frozen = false) ∨
      (row.kind = .advance ∧
        (row.frozen = true ∨ 0 < row.counts.increaseFires + row.counts.decreaseCuts)))
    (he : DcqcnEventLog.expected row = (row.after, row.counts)) :
    DcqcnEventLog.checkRow row = .ok () := by
  unfold DcqcnEventLog.checkRow
  rcases hkind with ⟨hk, hp, hf⟩ | ⟨hk, hf | work⟩
  · simp [require, hc, hb, ha, hbound, hk, hp, hf, he] <;> rfl
  · simp [require, hc, hb, ha, hphase, hbound, hk, hf, he] <;> rfl
  · simp [require, hc, hb, ha, hphase, hbound, hk, work, he] <;> rfl

end DcqcnProof
