import Proof.Accept.AdaptiveChecks
import Proof.Adaptive.Search

/-! # Acceptance supplies each physical switch's initial row -/

namespace AdaptiveProof.Initial

open Aeneas Aeneas.Std Result RustTime
open StoreProof (returned)

private theorem checked_row (f : spray.SprayFabric) (states : Slice image.SwitchState)
    (memory : Slice adaptive.AdaptiveState) (length : memory.val.length = states.val.length)
    (s : U32) (ss : image.SwitchState) (at_s : states.val[s.val]? = some ss)
    (i : Usize) (le : i.val ≤ s.val)
    (run : validate.adaptive.switches_valid_loop f states memory i = ok true) :
    ss.physical_switch.val = s.val ∧ ∃ st, memory.val[s.val]? = some st ∧
      validate.adaptive.state_valid f s ss.arrived_packets st = ok true := by
  have inside := Nat.lt_of_le_of_lt le (List.getElem?_eq_some_iff.mp at_s).1
  have test : i < Slice.len states := inside
  have at_i := List.getElem?_eq_getElem inside
  have at_m := List.getElem?_eq_getElem (show i.val < memory.val.length by rwa [length])
  rw [validate.adaptive.switches_valid_loop.eq_def] at run
  simp only [test, ↓reduceIte, readSlice (v := states) (i := i) at_i, lift, bind_ok,
    readSlice (v := memory) (i := i) at_m, bne_iff_ne, ne_eq] at run
  split at run
  · simp at run
  rename_i eq
  obtain ⟨valid, checked, run⟩ := returned run
  cases valid
  case false => simp at run
  by_cases here : i.val = s.val
  · have switch : states.val[i.val] = ss := Option.some.inj
      (at_i.symm.trans (by rw [here, at_s]))
    have small : i.val < 2^32 := by rw [here]; scalar_tac
    have physical := not_not.mp eq
    erw [switch] at physical checked
    have cast : UScalar.cast .U32 i = s := UScalar.eq_of_val_eq (by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; exact here
      simpa using small)
    rw [cast] at checked
    refine ⟨?_, _, by rw [← here]; exact at_m, checked⟩
    rw [physical, UScalar.cast_val_mod_pow_of_inBounds_eq]
    · exact here
    · rw [UScalarTy.U64_numBits_eq]; omega
  · obtain ⟨j, added, vj⟩ := StoreProof.succ_usize i (Nat.le_trans inside states.property)
    simp only [↓reduceIte, added, bind_ok] at run
    exact checked_row f states memory length s ss at_s j (by omega) run
termination_by s.val - i.val

private theorem no_arrivals {f s st} (h : Consistent f 0
    (asSwitch s (fun _ => AdaptiveSpec.emptyPort) st)) :
    st.memory = none ∧ st.decisions.val = 0 ∧
    asSwitch s (fun _ => AdaptiveSpec.emptyPort) st = AdaptiveSpec.Switch.init s.val := by
  have zero : st.decisions.val = 0 := Nat.eq_zero_of_le_zero h.1
  have empty : st.memory = none := by
    have m := h.2
    cases hk : st.memory with
    | none => rfl
    | some p => simp [asSwitch, hk, zero] at m
  exact ⟨empty, zero, by simp [asSwitch, empty, zero, AdaptiveSpec.Switch.init]⟩

theorem initial_row : InitialClaim := by
  intro im plan s ss accepted row
  obtain ⟨_, length, scan⟩ := accepted.switches
  have checked := checked_row plan.fabric im.switch_states.deref plan.switches.deref
    (by simpa only [viewVec] using length) s ss (by simpa only [viewVec] using row)
    0#usize (Nat.zero_le _) scan
  rw [viewVec] at checked
  obtain ⟨number, st, stored, valid⟩ := checked
  have cut := accepted_cut plan.fabric s ss.arrived_packets st (fun _ => AdaptiveSpec.emptyPort)
    accepted.tree valid
  refine ⟨length, st, number, stored, cut.1, cut.2.1, ?_, ?_⟩
  · exact fun ports => (accepted_cut plan.fabric s ss.arrived_packets st ports accepted.tree valid).2.2
  · intro fresh
    exact no_arrivals (f := model plan.fabric) (fresh ▸ cut.2.2)

end AdaptiveProof.Initial
