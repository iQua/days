import Proof.Pfc.Host
import Proof.Pfc.Grid
import Proof.Dcqcn.Wrapper

/-! Agreement of the rate and sender transitions at a phase-zero release. -/
namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime RustTime.dcqcn RustTime.mechanism_trace
open LeanGuard.Days.Dcqcn DcqcnProof

abbrev Records := alloc.vec.Vec MechanismTransitionRecord
abbrev Timer := event.PayloadId × U64

/-- A fixed-rate controller never has a due instant. Only a due reaction
point needs the configuration and fixed-point bounds. -/
def WhenDue (c : DcqcnController) (now : Nat) : Prop :=
  due c < now → validConfig (cfg c.config) = true ∧ c.alpha_q63.val ≤ alphaOne

/-- A single controller row at the frame key if any rate timer fired.
Alpha ticks alone never produce a row. -/
def RateRows (parent : event.Event) (flow : event.FlowId) (c d : DcqcnController)
    (n : Counts) (rows : List MechanismTransitionRecord) : Prop :=
  if 0 < n.increaseFires + n.decreaseCuts then
    ∃ a, counts a = n ∧ rows =
      [.Dcqcn ⟨parent.key, parent.target, flow, .Advance, parent.key.time_ns, a, false, c, d⟩]
  else rows = []

theorem advance_refines (parent : event.Event) (flow : event.FlowId) (c : DcqcnController)
    (records : Records) (room : records.val.length < Usize.max)
    (valid : WhenDue c parent.key.time_ns.val) :
    let m := materialize (cfg c.config) (state c) parent.key.time_ns.val
    ∃ d out rows, scalar.pfc.resume.advance_before_resume parent flow false c records = ok (d, out) ∧
      d.config = c.config ∧ state d = m.1 ∧ out.val = records.val ++ rows ∧ rows.length ≤ 1 ∧
      RateRows parent flow c d m.2 rows := by
  dsimp only
  have h := materialize_host c false parent.key.time_ns (fun _ => valid)
  simp only [Bool.false_eq_true, false_or] at h
  split at h
  · rename_i skipped
    have spec : materialize (cfg c.config) (state c) parent.key.time_ns.val =
        (state c, {}) := by
      unfold due at skipped
      rw [materialize, dite_eq_left (Or.inl skipped)]
    rw [spec]
    exact ⟨c, records, [], by simp [scalar.pfc.resume.advance_before_resume, h],
      rfl, rfl, by simp, by decide, by simp [RateRows]⟩
  · obtain ⟨a, d, run, fixed, updates, change, _, _⟩ := h
    have applied := change
    rw [applied_rate_change_refines, ok.injEq, decide_eq_true_eq] at applied
    let record : MechanismTransitionRecord :=
      .Dcqcn ⟨parent.key, parent.target, flow, .Advance, parent.key.time_ns, a, false, c, d⟩
    obtain ⟨out, push, value⟩ := Protocols.success (alloc.vec.Vec.push_spec records record room)
    rw [← updates]
    refine ⟨d, out, [record], ?_, fixed, rfl, value, le_rfl, ?_⟩
    · unfold record at push
      simp [scalar.pfc.resume.advance_before_resume, run, change, scalar.dcqcn_record, push]
    · simp only [RateRows, applied, ↓reduceIte]
      exact ⟨a, rfl, rfl⟩

end PfcControl.Host
