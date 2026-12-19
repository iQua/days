import Proof.Pfc.ReceptionEffects
import Proof.Pfc.SwitchPressure

/-! The switch appends the threshold row, if any, before handing the
sink back for scheduler and queue-policy observations. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace (PfcThresholdTransitionRecord MechanismTransitionRecord)
open SwitchRole Reception

variable {T B : Type} {ops : pfc.reception.Sink T} {view : T → Projection B}

/-- Exact log prefix. The result bit is the sink mode even when the
threshold update is silent. No other part of the projection changes. -/
theorem record_refines (lib : SinkOps ops view) (t : T)
    (row : Option PfcThresholdTransitionRecord)
    (space : (view t).full → row.isSome → (view t).log.length < Usize.max) :
    ∃ after, pfc.egress.record ops t row = ok ((view t).full, after) ∧
      view after = (view t).append
        (if (view t).full then row.toList.map MechanismTransitionRecord.PfcThreshold else []) := by
  simp only [pfc.egress.record, lib.mode, bind_ok]
  cases mode : (view t).full with
  | false => exact ⟨t, rfl, by simp [Projection.append]⟩
  | true =>
    cases row with
    | none => exact ⟨t, rfl, by simp [Projection.append]⟩
    | some row =>
      obtain ⟨after, add, saved⟩ := lib.push t (.PfcThreshold row) (space mode rfl)
      exact ⟨after, by simp [add], saved⟩

theorem Pressure.record {ms ms' : Meters} {link : Option LinkId} {p : Usize}
    {h : p.val < 8} {actual : Threshold.Signals} {u : Threshold.Update}
    (step : Pressure ms ms' link p h actual u) (lib : SinkOps ops view) (t : T)
    (space : (view t).full → actual.2.isSome → (view t).log.length < Usize.max) :
    ∃ after kept, pfc.egress.record ops t actual.2 = ok ((view t).full, after) ∧
      view after = (view t).append (kept.map MechanismTransitionRecord.PfcThreshold) ∧
      List.Forall₂ Threshold.RecordView kept (rows (view t).full u) := by
  obtain ⟨after, run, saved⟩ := record_refines lib t actual.2 space
  refine ⟨after, if (view t).full then actual.2.toList else [], run, ?_, ?_⟩
  · cases mode : (view t).full <;> simpa [mode] using saved
  · have rel := step.output.row
    cases mode : (view t).full
    · exact .nil
    · simp only [rows, ↓reduceIte]
      generalize actual.2 = row, u.record = recd at rel ⊢
      cases rel with
      | none => exact .nil
      | some x => exact .cons x .nil

end PfcControl.Switch
