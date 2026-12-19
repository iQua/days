import Proof.Endpoints.Funs
import Proof.Endpoints.Spec

namespace EndpointProof

open Aeneas Aeneas.Std Result RustEndpoints.topos.build EndpointSpec
open scoped Classical

/-- A grid fits precisely when there is also a port left for a switch link. -/
theorem uniform_host_count_refines (switches perSwitch : Usize) :
    ∃ result, uniform_host_count switches perSwitch = ok result ∧
      result.map (·.val) = if gridFits switches.val perSwitch.val then
        some (switches.val * perSwitch.val) else none := by
  have product := Usize.checked_mul_bv_spec switches perSwitch
  simp only [uniform_host_count, lift, bind_ok]
  cases h : Usize.checked_mul switches perSwitch with
  | none =>
    rw [h] at product
    have width : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    rw [ite_eq_right (by unfold gridFits; omega)]
    exact ⟨none, rfl, rfl⟩
  | some count =>
    rw [h] at product
    have limit : core.num.U32.MAX.val = 2 ^ 32 - 1 := by rfl
    simp only [UScalar.lt_equiv, U32.cast_Usize_val_eq, limit, product.2.1]
    split
    · rw [ite_eq_left (by unfold gridFits; omega)]
      exact ⟨some count, rfl, congrArg some product.2.1⟩
    · rw [ite_eq_right (by unfold gridFits; omega)]
      exact ⟨none, rfl, rfl⟩

end EndpointProof
