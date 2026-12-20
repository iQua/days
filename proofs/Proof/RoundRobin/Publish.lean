import Proof.RoundRobin.Service

/-! The egress writes its optional threshold row first. In Full mode
the caller extends the log by the optional scheduler row before making
further service observations. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime.scalar RustTime.mechanism_trace
open PfcControl Reception

/-- Extending by an option issues at most one ordinary push. -/
def appendRow {T : Type} (ops : pfc.reception.Sink T) (sink : T)
    (row : Option MechanismTransitionRecord) : Result T :=
  match row with
  | none => ok sink
  | some r => ops.push sink r

theorem ordered_records {T B : Type} {ops : pfc.reception.Sink T} {view : T → Projection B}
    (lib : SinkOps ops view) (sink : T) (pressure : Option PfcThresholdTransitionRecord)
    {row : Option MechanismTransitionRecord} {expected : Option RoundSpec.Row}
    (reports : Reports row expected)
    (space : (view sink).full →
      (view sink).log.length + pressure.toList.length + row.toList.length ≤ Usize.max) :
    ∃ first last, pfc.egress.record ops sink pressure = ok ((view sink).full, first) ∧
      (if (view sink).full then appendRow ops first row else ok first) = ok last ∧
      view last = (view sink).append
        (if (view sink).full then
          pressure.toList.map MechanismTransitionRecord.PfcThreshold ++ row.toList else []) ∧
      row.isSome = expected.isSome := by
  obtain ⟨first, write, prefixEq⟩ := Switch.record_refines lib sink pressure (by
    intro full present
    have room := space full
    cases pressure <;> simp_all
    omega)
  have same : row.isSome = expected.isSome := by cases reports <;> rfl
  cases full : (view sink).full with
  | false =>
    rw [full] at write prefixEq
    exact ⟨first, first, write, rfl, prefixEq, same⟩
  | true =>
    rw [full] at write prefixEq
    have fit := space full
    cases row with
    | none =>
      exact ⟨first, first, write, rfl, by simpa using prefixEq, same⟩
    | some entry =>
      have room : (view first).log.length < Usize.max := by
        rw [prefixEq]
        apply Nat.lt_of_succ_le
        simpa [Projection.append] using fit
      obtain ⟨last, push, saved⟩ := lib.push first entry room
      exact ⟨first, last, write, push, by simp [saved, prefixEq, Projection.append], same⟩

end RoundProof
