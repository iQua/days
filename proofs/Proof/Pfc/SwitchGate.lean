import Proof.Pfc.PortState

/-! Egress admission, round-robin filtering, the free-head test and
restoration of a paused FIFO all inspect the same controller sets. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.scalar
open LeanGuard.Days.Semantics Reception

variable {C : Type} {ctrl : pfc.reception.Controllers C} {sets : Sets C}
  {m : Pfc.PauseMask}

/-- Admission and the round-robin path inspect only the packet's class. -/
theorem open_refines (counts : Counts ctrl sets m) (p : Usize) (bound : p.val < 8) :
    pfc.order.open ctrl (some sets) p = ok (Pfc.eligible m p.val) := by
  obtain ⟨s, n, slot, run, len⟩ := counts _ bound
  simp only [pfc.order.open, Array.index_usize, Array.getElem?_Usize_eq, slot, run, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv, len, Pfc.eligible]

private theorem any_from (counts : Counts ctrl sets m) (p : Usize) :
    ∃ blocked, pfc.order.any_paused_loop ctrl sets p = ok blocked ∧
      (blocked = false ↔ ∀ i, p.val ≤ i → i < 8 → Pfc.eligible m i) := by
  rw [pfc.order.any_paused_loop.eq_def]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl]
  split
  case isFalse =>
    exact ⟨false, rfl, iff_of_true rfl (fun i hi small => by omega)⟩
  case isTrue =>
    rename_i hi
    obtain ⟨s, n, slot, run, len⟩ := counts _ hi
    have clear : n = 0#usize ↔ Pfc.eligible m p.val := by
      simp [UScalar.eq_equiv, len, Pfc.eligible]
    simp only [Array.index_usize, Array.getElem?_Usize_eq, slot, run, bind_ok,
      bne_iff_ne, ne_eq, clear]
    split
    case isTrue closed =>
      refine ⟨true, rfl, iff_of_false (by decide) ?_⟩
      exact fun all => closed (all p.val le_rfl hi)
    case isFalse free =>
      obtain ⟨next, add, step⟩ :=
        Protocols.success (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      change next.val = p.val + 1 at step
      obtain ⟨blocked, result, exactness⟩ := any_from counts next
      refine ⟨blocked, by simp [add, result], ?_⟩
      rw [exactness]
      constructor
      · intro rest i lo bound
        by_cases at_p : i = p.val
        · subst i
          exact Decidable.not_not.mp free
        · exact rest i (by omega) bound
      · exact fun all i lo => all i (by omega)
termination_by 8 - p.val
decreasing_by omega

/-- Absence of a pause permits an immediate head hit. A paused imported
FIFO needs its index before service. -/
theorem any_paused_refines (counts : Counts ctrl sets m) :
    ∃ blocked, pfc.order.any_paused ctrl sets = ok blocked ∧
      (blocked = false ↔ ∀ i, i < 8 → Pfc.eligible m i) := by
  obtain ⟨blocked, run, exactness⟩ := any_from counts 0#usize
  exact ⟨_, run, by simpa using exactness⟩

end PfcControl.Switch
