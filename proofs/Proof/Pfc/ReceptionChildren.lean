import Proof.Pfc.ReceptionEffects

/-! The receipt and the written child of a proposed control step,
including an exhausted origin cursor. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open EventProof (Children wire)

structure Numbered (p : Port) (s : Step) (children out : Children) (last : U64) : Prop where
  cursor : last.val = (committed p s).cursor
  children : ∃ suffix, out.val = children.val ++ suffix ∧
    suffix.map (fun e => wire e false) = emitted s

def receipt (x : pfc.Step) : pfc.reception.Receipt := ⟨x.record, x.terminal, x.emission⟩

variable {p : Port} {f : Frame} {children out : Children}

theorem step_receipt {q : pfc.Waiting} {actual : pfc.Step}
    (h : Switch.Output p f q children actual out) :
    Prepared (receipt actual) (step p f) ∧ Numbered p (step p f) children out actual.cursor := by
  have run := h.emitted
  have count : (step p f).port.cursor = p.cursor + (step p f).children.length := rfl
  unfold Switch.Issued at run
  by_cases room : (step p f).fits
  · simp only [room, ↓reduceIte] at run
    obtain ⟨done, cursor, events⟩ := run
    exact ⟨⟨h.record, h.terminal, by simpa only [room, ↓reduceIte, Exit, receipt] using done⟩,
      by simp only [committed, emitted, room, ↓reduceIte]; exact cursor.trans count,
      by simpa only [emitted, room, ↓reduceIte] using events⟩
  · simp only [room, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨error, cursor, unchanged⟩ := run
    exact ⟨⟨h.record, h.terminal, by
        simp only [room, Bool.false_eq_true, ↓reduceIte, Exit, receipt]; exact error⟩,
      by simp [committed, emitted, room, cursor], [], by simp [unchanged], by simp [emitted, room]⟩

end PfcControl.Reception
