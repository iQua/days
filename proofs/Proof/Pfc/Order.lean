import Proof.Pfc.Control
import DaysExecutor.Execution

namespace PfcControl

open DaysExecutor

theorem step_children (p : Port) (f : Frame) :
    (step p f).children = (wake p f).toList.map (child f p.cursor) ∧
      (step p f).port.cursor = p.cursor + (wake p f).toList.length := by
  simp [step]

/-- A control arrival issues one event at most, the ready event of the
wakeup. -/
theorem child_source (p : Port) (f : Frame) (e : Event) :
    e ∈ (step p f).children ↔ ∃ id, wake p f = some id ∧ e = child f p.cursor id := by
  simp [step, eq_comm]

/-- The cursor is exhausted exactly if a wakeup meets the last number. -/
theorem fits_iff (p : Port) (f : Frame) (bound : p.cursor ≤ maxWord) :
    (step p f).fits ↔ p.cursor < maxWord ∨ wake p f = none := by
  cases h : wake p f <;> simp [Step.fits, step, h] <;> omega

theorem step_origin (p : Port) (f : Frame) :
    ChildrenUseOriginSequence f.node p.cursor (step p f).children := by
  cases h : wake p f <;> simp [step, h, ChildrenUseOriginSequence, child]

end PfcControl
