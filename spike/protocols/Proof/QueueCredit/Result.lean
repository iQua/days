import Proof.QueueCredit.Funs
import DaysExecutor.Image

namespace QueueCreditProof

open Aeneas Aeneas.Std Result RustQueueCredit.image

/-- No credit-transition checker exists. Compare the shared integer ceiling
    with DaysExecutor and characterize every sufficient grant in bytes. -/
def Refines (run : Result U64) (bytes unit : Nat) : Prop :=
  if bytes ≠ 0 ∧ unit = 0 then run = fail .divisionByZero
  else ∃ units, run = ok units ∧ units.val = DaysExecutor.ceilDiv bytes unit ∧
    (∀ grant, units.val ≤ grant ↔ bytes ≤ unit * grant)

private theorem ceil_eq (x unit : Nat) (positive : 0 < unit) :
    x ⌈/⌉ unit = DaysExecutor.ceilDiv x unit := by
  have lower : x / unit ≤ x ⌈/⌉ unit := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_le_div_right (by omega)
  have hm := Nat.mod_add_div x unit
  have hr := Nat.mod_lt x positive
  have upper : x ⌈/⌉ unit ≤ x / unit + 1 := by
    rw [ceilDiv_le_iff_le_mul positive, Nat.mul_succ]
    omega
  have test : x ⌈/⌉ unit ≤ x / unit ↔ x ≤ unit * (x / unit) :=
    ceilDiv_le_iff_le_mul positive
  unfold DaysExecutor.ceilDiv
  split <;> omega

private theorem checked_units (bytes unit : U64) :
    Refines (if bytes = 0#u64 then ok 0#u64 else core.num.U64.div_ceil bytes unit)
      bytes.val unit.val := by
  simp only [Refines, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  by_cases zero : bytes.val = 0
  · simp [zero, DaysExecutor.ceilDiv]
  rw [ite_eq_right zero]
  by_cases bad : unit.val = 0
  · rw [ite_eq_left ⟨zero, bad⟩]
    exact UScalar.div_ceil_zero bytes unit bad
  rw [ite_eq_right (by simp [bad])]
  have pos := Nat.pos_of_ne_zero bad
  simp only [core.num.U64.div_ceil, UScalar.div_ceil, bad, _root_.dite_false]
  exact ⟨_, rfl, (UScalar.ofNatCore_val_eq _).trans (ceil_eq _ _ pos),
    fun grant => by rw [UScalar.ofNatCore_val_eq, ceilDiv_le_iff_le_mul pos]⟩

theorem egress_packet_units_refines (s : CreditEgressState) (bytes : U64) :
    Refines (s.packet_units bytes) bytes.val s.unit_bytes.val := by
  exact checked_units bytes s.unit_bytes

theorem ingress_packet_units_refines (s : CreditIngressState) (bytes : U64) :
    Refines (s.packet_units bytes) bytes.val s.unit_bytes.val := by
  exact checked_units bytes s.unit_bytes

theorem packet_units_agree (egress : CreditEgressState) (ingress : CreditIngressState) (bytes : U64)
    (same : egress.unit_bytes = ingress.unit_bytes) :
    egress.packet_units bytes = ingress.packet_units bytes := by
  simp only [CreditEgressState.packet_units, CreditIngressState.packet_units, same]

end QueueCreditProof
