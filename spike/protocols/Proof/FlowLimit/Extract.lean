import Proof.FlowLimit.Formula
import Proof.FlowLimit.Trace
import Proof.Words

namespace FlowLimitProof
open Aeneas Aeneas.Std Result RustFlowLimit Protocols
open RustFlowLimit.num_bigint.biguint.BigUint.Insts
open LeanGuard.Days.Semantics.Rate

def state (g : validate.StagedGenerator) (r : image.RateGenerator) : State :=
  ⟨r.rate_numerator_bits_per_second.val, r.rate_denominator.val, r.pacing_interval_ns.val,
    r.packet_size_bytes.val, r.total_bytes.val, g.generator.bytes_emitted.val, r.credit_quanta.val⟩

def selected (g : validate.StagedGenerator) (r : image.RateGenerator) : Prop :=
  g.generator.kind = .Rate r ∨ ∃ d, g.generator.kind = .Dcqcn d ∧ d.rate = r

theorem selected_iff (g : validate.StagedGenerator) (r : image.RateGenerator) :
    selected g r ↔ validate.pacing_rate g = ok r := by
  simp only [selected, validate.pacing_rate,
    validate.StagedGenerator.Insts.CoreOpsDerefDerefFlowGeneratorState.deref, bind_ok]
  cases g.generator.kind <;> simp

def full (s : State) := (s.totalBytes - s.emittedBytes) / s.packetSizeBytes
def tail (s : State) := (s.totalBytes - s.emittedBytes) % s.packetSizeBytes

theorem decomposition (s : State) :
    s.totalBytes - s.emittedBytes = full s * s.packetSizeBytes + tail s := by
  rw [full, tail, Nat.mul_comm]
  exact (Nat.div_add_mod ..).symm

theorem extracted (g : validate.StagedGenerator) (r : image.RateGenerator)
    (mode : selected g r) (valid : g.generator.bytes_emitted.val ≤ r.total_bytes.val)
    (size : 0 < r.packet_size_bytes.val) :
    let s := state g r
    validate.remaining_rate_pacing_ticks g =
      formula (full s) (tail s) (price s) (packetCost s (tail s)) s.creditQuanta (tickCredit s) := by
  obtain ⟨v, sub, hv, _⟩ := success (U64.sub_spec (x := r.total_bytes)
    (y := g.generator.bytes_emitted) valid)
  have positive := Nat.ne_of_gt size
  rw [validate.remaining_rate_pacing_ticks, (selected_iff ..).mp mode]
  simp only [validate.StagedGenerator.Insts.CoreOpsDerefDerefFlowGeneratorState.deref, bind_ok,
    sub, CoreConvertFromU64.from,
    CoreConvertFromU128.from, CoreConvertFromU8.from, hv,
    show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl,
    show (8#u8).val = 8 from rfl, show (1000000000#u64).val = 1000000000 from rfl,
    Shared1BigUint.Insts.CoreOpsArithDivShared0BigUintBigUint.div,
    CoreOpsArithDivShared0BigUintBigUint.div,
    Shared1BigUint.Insts.CoreOpsArithRemShared0BigUintBigUint.rem,
    positive, ite_false, CoreOpsArithMulBigUintBigUint.mul,
    CoreOpsArithMulShared0BigUintBigUint.mul, Shared0BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul,
    Shared1BigUint.Insts.CoreOpsArithMulShared0BigUintBigUint.mul,
    CoreCloneClone.clone, Shared1BigUint.Insts.CoreOpsArithSubShared0BigUintBigUint.sub,
    CoreOpsArithAddAssignBigUint.add_assign, Nat.zero_add, nonzero, above, greater,
    formula, first, timeNeeded, full, tail, state, price, packetCost, tickCredit,
    decide_eq_true_eq, Nat.mul_assoc]
  rfl

theorem wrong_mode (g : validate.StagedGenerator) (bad : ∀ r, ¬selected g r) :
    validate.remaining_rate_pacing_ticks g = fail .panic := by
  have h : validate.pacing_rate g = fail .panic := by
    simp only [validate.pacing_rate, validate.StagedGenerator.Insts.CoreOpsDerefDerefFlowGeneratorState.deref,
      bind_ok]
    unfold selected at bad
    cases k : g.generator.kind <;> first | rfl | simp [k] at bad
  simp only [validate.remaining_rate_pacing_ticks, h, bind_fail]

theorem bad_counter (g : validate.StagedGenerator) (r : image.RateGenerator)
    (mode : selected g r) (past : r.total_bytes.val < g.generator.bytes_emitted.val) :
    validate.remaining_rate_pacing_ticks g = fail .integerOverflow := by
  have sub : r.total_bytes - g.generator.bytes_emitted = fail .integerOverflow := by
    change UScalar.sub _ _ = _
    simp only [UScalar.sub, past, ite_true]
  simp only [validate.remaining_rate_pacing_ticks, (selected_iff ..).mp mode,
    validate.StagedGenerator.Insts.CoreOpsDerefDerefFlowGeneratorState.deref,
    bind_ok, sub, bind_fail]

theorem zero_size (g : validate.StagedGenerator) (r : image.RateGenerator)
    (mode : selected g r) (valid : g.generator.bytes_emitted.val ≤ r.total_bytes.val)
    (size : r.packet_size_bytes.val = 0) :
    validate.remaining_rate_pacing_ticks g = fail .divisionByZero := by
  obtain ⟨v, sub, _⟩ := success (U64.sub_spec (x := r.total_bytes)
    (y := g.generator.bytes_emitted) valid)
  simp only [validate.remaining_rate_pacing_ticks, (selected_iff ..).mp mode,
    validate.StagedGenerator.Insts.CoreOpsDerefDerefFlowGeneratorState.deref,
    bind_ok, sub, CoreConvertFromU64.from, size,
    Shared1BigUint.Insts.CoreOpsArithDivShared0BigUintBigUint.div,
    CoreOpsArithDivShared0BigUintBigUint.div, ite_true, bind_fail]

end FlowLimitProof
