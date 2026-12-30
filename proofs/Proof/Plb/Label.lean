import Proof.Plb.Step
import Proof.Spray.Hash

/-!
# `label_of` and `feedback_key` are the hashes of the specification
-/

namespace PlbProof

open Aeneas Aeneas.Std Result Protocols RustTime

private theorem label_count_ok : plb.LABEL_COUNT = ok 1048576#u32 := by
  obtain ⟨r, hr, hv, _⟩ := success (U32.ShiftLeft_IScalar_spec 1#u32 20#i32 (by decide) (by decide))
  unfold plb.LABEL_COUNT
  rw [hr, (UScalar.eq_equiv r 1048576#u32).mpr (by rw [hv]; simp [U32.size, U32.numBits])]

theorem tag_label_val : plb.TAG_LABEL.val = PlbSpec.tagLabel := by simp [plb.TAG_LABEL, PlbSpec.tagLabel]

/-- **The label after `moves` moves.** -/
theorem label_of_refines (seed key moves : U64) :
    ∃ r, plb.label_of seed key moves = ok r ∧ r.val = PlbSpec.labelOf seed.val key.val moves.val := by
  obtain ⟨h, hh, vh⟩ := SprayProof.hash2_refines seed plb.TAG_LABEL key moves
  have hcount : (UScalar.cast .U64 1048576#u32).val = 1048576 := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  obtain ⟨r, hr, vr⟩ := success (U64.rem_spec h (y := UScalar.cast .U64 1048576#u32) (by rw [hcount]; decide))
  rw [hcount] at vr
  refine ⟨UScalar.cast .U32 r, by simp only [plb.label_of, hh, label_count_ok, lift, bind_ok, hr], ?_⟩
  have hlt : r.val < 1048576 := by rw [vr]; exact Nat.mod_lt _ (by decide)
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), vr, vh, tag_label_val]
  rfl

/-- **The key of feedback**: source and destination are exchanged. -/
theorem feedback_key_refines (p : PlbSpec.Pair) (seed semantic src dst : U64)
    (h1 : seed.val = p.seed) (h2 : semantic.val = p.semanticSeed) (h3 : src.val = p.srcHost) (h4 : dst.val = p.dstHost) :
    ∃ r, plb.feedback_key seed semantic src dst = ok r ∧ r.val = p.feedbackKey := by
  obtain ⟨r, hr, vr⟩ := SprayProof.flow_key_refines seed semantic plb.DIR_FEEDBACK dst src
  refine ⟨r, hr, ?_⟩
  rw [vr, h1, h2, h3, h4]
  simp [plb.DIR_FEEDBACK, PlbSpec.Pair.feedbackKey, PlbSpec.dirFeedback]

end PlbProof
