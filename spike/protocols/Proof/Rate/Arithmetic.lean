import Proof.Rate.Funs
import Proof.Words
import LeanGuard.Days.DcqcnWitness
import LeanGuard.Days.MechanismEventLog
import Batteries.Tactic.OpenPrivate

namespace RateProof

open Aeneas Aeneas.Std Result Protocols RustRate LeanGuard.Days Semantics
open private DcqcnWitness.prediction from LeanGuard.Days.DcqcnWitness

def state (r : image.RateGenerator) (sent : Nat) : Rate.State :=
  ⟨r.rate_numerator_bits_per_second.val, r.rate_denominator.val, r.pacing_interval_ns.val,
   r.packet_size_bytes.val, r.total_bytes.val, sent, r.credit_quanta.val⟩

def bounded (n : Nat) : Option Nat := if n ≤ U128.max then some n else none

private theorem checked {x y p : U128} (h : x * y = ok p) :
    U128.checked_mul x y = some p := by
  change Option.ofResult (x * y) = _
  rw [h]
  rfl

private theorem mul_constant (x : U64) (y : U128) (hy : y.val ≤ U64.max) :
    ∃ p, core.convert.num.FromU128U64.from x * y = ok p ∧ p.val = x.val * y.val := by
  have h : (core.convert.num.FromU128U64.from x).val * y.val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq]
    exact mul_fits (by rw [U64.max_eq]; exact U64.le_max x) hy
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec h)
  rw [core.convert.num.FromU128U64.from_val_eq] at pv
  exact ⟨p, hp, pv⟩

theorem scale_refines (d : U64) :
    ∃ z, scalar.pacing_credit_scale d = ok (some z) ∧ z.val = d.val * 1000000000 := by
  obtain ⟨z, hz, zv⟩ := mul_constant d 1000000000#u128 (by rw [U64.max_eq]; decide)
  refine ⟨z, ?_, zv⟩
  simp only [scalar.pacing_credit_scale, lift, bind_ok, checked hz]

theorem tick_refines (rate interval : U64) :
    ∃ z, scalar.pacing_tick_credit rate interval = ok (some z) ∧
      z.val = rate.val * interval.val := by
  obtain ⟨z, hz, zv⟩ := wide_product rate interval
  refine ⟨z, ?_, zv⟩
  simp only [scalar.pacing_tick_credit, lift, bind_ok, checked hz]

theorem cost_exact (n : U64) (scale : U128) :
    ∃ v, scalar.paced_packet_cost n scale = ok v ∧
      v.map UScalar.val = bounded (n.val * 8 * scale.val) := by
  obtain ⟨bits, hb, bv⟩ := mul_constant n 8#u128 (by rw [U64.max_eq]; decide)
  change bits.val = n.val * 8 at bv
  refine ⟨U128.checked_mul bits scale, ?_, ?_⟩
  · simp only [scalar.paced_packet_cost, lift, bind_ok, checked hb]
    rfl
  · have h := U128.checked_mul_bv_spec bits scale
    rw [← bv, bounded]
    split at h
    · rename_i z e
      rw [e, ite_eq_left h.1]
      exact congrArg some h.2.1
    · rename_i e
      rw [e, ite_eq_right (Nat.not_le_of_gt h)]
      rfl

theorem arithmetic_refines (r : image.RateGenerator) (sent : Nat) (n : U64) :
    ∃ tick scale cost,
      scalar.pacing_tick_credit r.rate_numerator_bits_per_second r.pacing_interval_ns =
        ok (some tick) ∧ tick.val = Rate.tickCredit (state r sent) ∧
      scalar.pacing_credit_scale r.rate_denominator = ok (some scale) ∧
      scalar.paced_packet_cost n scale = ok cost ∧
      cost.map UScalar.val = bounded (Rate.packetCost (state r sent) n.val) := by
  obtain ⟨tick, ht, tv⟩ := tick_refines r.rate_numerator_bits_per_second r.pacing_interval_ns
  obtain ⟨scale, hs, sv⟩ := scale_refines r.rate_denominator
  obtain ⟨cost, hc, cv⟩ := cost_exact n scale
  refine ⟨tick, scale, cost, ht, tv, hs, hc, ?_⟩
  rw [cv, sv, ← Nat.mul_assoc]
  rfl

def credit (r : image.RateGenerator) : Nat :=
  r.credit_quanta.val + r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val

private theorem cost_fits (n : U64) : n.val * 8 * 1000000000 ≤ U128.max := by
  rw [U128.max_eq]
  have h := U64.le_max n
  omega

theorem status_exact (r : image.RateGenerator) (n : U64) :
    scalar.dcqcn_tick_status r n =
      ok (if credit r ≤ U128.max ∧ n.val * 8 * 1000000000 ≤ credit r then
        image.GeneratorStatus.Scheduled else image.GeneratorStatus.Blocked) := by
  obtain ⟨tick, ht, tv⟩ := wide_product r.rate_numerator_bits_per_second r.pacing_interval_ns
  obtain ⟨bits, hb, bv⟩ := mul_constant n 8#u128 (by rw [U64.max_eq]; decide)
  change bits.val = n.val * 8 at bv
  have hf : bits.val * (1000000000#u128).val ≤ U128.max := by
    rw [bv]
    exact cost_fits n
  obtain ⟨cost, hc, cv⟩ := success (U128.mul_spec hf)
  rw [bv] at cv
  change cost.val = n.val * 8 * 1000000000 at cv
  simp only [scalar.dcqcn_tick_status, lift, bind_ok, ht, hb, hc]
  have h := U128.checked_add_bv_spec r.credit_quanta tick
  split at h
  · rename_i sum hs
    rw [tv] at h
    simp [hs, scalar.dcqcn_tick_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool,
      scalar.dcqcn_tick_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool.call_once,
      UScalar.le_equiv, cv, h.2.1, credit, h.1]
    split <;> rfl
  · rename_i hs
    rw [tv] at h
    simp [hs, credit, Nat.not_le_of_gt h]

/-- The two checked quantities determine exactly the emission branch
    of the reference tick. This statement includes an overflowing cost
    when the available credit itself fits. -/
theorem emission_refines (r : image.RateGenerator) (sent now stop : Nat) (n : U64)
    (fits : credit r ≤ U128.max) :
    ∃ tick scale cost,
      scalar.pacing_tick_credit r.rate_numerator_bits_per_second r.pacing_interval_ns =
        ok (some tick) ∧ scalar.pacing_credit_scale r.rate_denominator = ok (some scale) ∧
      scalar.paced_packet_cost n scale = ok cost ∧
      (Rate.tick (state r sent) n.val now stop).emittedBytes =
        (if cost.any (fun x => x.val ≤ r.credit_quanta.val + tick.val) then n.val else 0) := by
  obtain ⟨tick, scale, cost, ht, tv, hs, hc, cv⟩ := arithmetic_refines r sent n
  refine ⟨tick, scale, cost, ht, hs, hc, ?_⟩
  have amount (s : Rate.State) :
      (Rate.tick s n.val now stop).emittedBytes =
        if Rate.packetCost s n.val ≤ s.creditQuanta + Rate.tickCredit s then n.val else 0 := by
    dsimp only [Rate.tick]
    split_ifs <;> rfl
  rw [amount, tv]
  change (if Rate.packetCost (state r sent) n.val ≤ credit r then n.val else 0) =
    (if cost.any (fun x => x.val ≤ credit r) then n.val else 0)
  unfold bounded at cv
  cases cost with
  | none =>
    split at cv
    · cases cv
    · rename_i h
      simp [show ¬ Rate.packetCost (state r sent) n.val ≤ credit r from fun le => h (le.trans fits)]
  | some x =>
    split at cv
    · have eq : x.val = Rate.packetCost (state r sent) n.val := Option.some.inj cv
      simp [eq]
    · cases cv

def statusName : image.GeneratorStatus → String
  | .Scheduled => "scheduled"
  | .Blocked => "blocked"
  | .Finished => "finished"
  | .Stopped => "stopped"

/-- For the size and unit denominator at the two call sites, a fitting
    addition is both necessary and sufficient for the witness prediction. -/
theorem prediction_iff (r : image.RateGenerator) (sent : Nat) (n : U64)
    (den : r.rate_denominator.val = 1)
    (size : n.val = min r.packet_size_bytes.val (r.total_bytes.val - sent)) :
    (∃ s, scalar.dcqcn_tick_status r n = ok s ∧
      statusName s = DcqcnWitness.prediction (state r sent)) ↔ credit r ≤ U128.max := by
  rw [status_exact]
  have bound := cost_fits n
  simp only [DcqcnWitness.prediction, Rate.tickCredit, Rate.packetCost, state, den, Nat.mul_one,
    ← size, ge_iff_le, ← show credit r = r.credit_quanta.val +
      r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val from rfl]
  by_cases fits : credit r ≤ U128.max
  · by_cases pay : n.val * 8 * 1000000000 ≤ credit r <;> simp [fits, pay, statusName]
  · have pay := bound.trans (Nat.le_of_not_ge fits)
    simp [fits, pay, statusName]

def statusValue : image.GeneratorStatus → Rate.Status
  | .Scheduled => .scheduled
  | .Blocked => .blocked
  | .Finished => .finished
  | .Stopped => .stopped

/-- The label used by the sender witness and the rate log has the exact
    bytes of the corresponding Lean name and round-trips through the parser. -/
theorem status_label_refines (s : image.GeneratorStatus) :
    (∃ h, mechanism_trace.status s = ok (toStr (statusName s) h)) ∧
      MechanismEventLog.parseStatus (statusName s) = .ok (statusValue s) := by
  cases s <;> exact ⟨⟨by rw [U32.max_eq]; decide +kernel, rfl⟩, rfl⟩

private theorem status_bytes (s t : image.GeneratorStatus) :
    (∃ h, mechanism_trace.status s = ok (toStr (statusName t) h)) ↔
      statusName s = statusName t := by
  obtain ⟨h, encoded⟩ := (status_label_refines t).1
  rw [exists_prop_of_true h, ← encoded]
  cases s <;> cases t <;> simp only [mechanism_trace.status, ok.injEq] <;> decide +kernel

private theorem prediction_bytes (s : image.GeneratorStatus) (t : Rate.State) :
    (∃ h, mechanism_trace.status s = ok (toStr (DcqcnWitness.prediction t) h)) ↔
      statusName s = DcqcnWitness.prediction t := by
  unfold DcqcnWitness.prediction
  split
  · exact status_bytes s .Scheduled
  · exact status_bytes s .Blocked

/-- Composing both extracted functions compares the bytes that the writer
    would emit for this predicted status, including the overflowing case. -/
theorem prediction_label_iff (r : image.RateGenerator) (sent : Nat) (n : U64)
    (den : r.rate_denominator.val = 1)
    (size : n.val = min r.packet_size_bytes.val (r.total_bytes.val - sent)) :
    (∃ s, scalar.dcqcn_tick_status r n = ok s ∧
      ∃ h, mechanism_trace.status s = ok (toStr (DcqcnWitness.prediction (state r sent)) h)) ↔
        credit r ≤ U128.max := by
  simp only [prediction_bytes]
  exact prediction_iff r sent n den size

end RateProof
