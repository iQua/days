import Proof.Dcqcn.CoverageSpec
import Proof.Dcqcn.Np
import Proof.Dcqcn.Validity
import Proof.Source.Bucket

/-! The abstraction of an unreliable DCQCN sender's generator into `DcqcnHostSpec`, the steps'
premises, and the pending tick's prediction (`scalar::dcqcn_tick_status`). -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Dcqcn

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

/-- The fixed part of a DCQCN sender's pacer. -/
def pace (r : RateGenerator) : DcqcnHostSpec.Pacing :=
  ⟨r.first_pacing_time_ns.val, r.pacing_interval_ns.val, r.packet_size_bytes.val, r.total_bytes.val⟩

/-- What a generator holding an unreliable DCQCN sender represents. -/
def source (g : FlowGeneratorState) (d : dcqcn.DcqcnController) (r : RateGenerator) :
    DcqcnHostSpec.Source :=
  ⟨state d, SourceProof.sender g r, SourceProof.next g.next_emission, g.feedback.arrivals.val⟩

def kindOf : dcqcn.DcqcnTransitionKind → DcqcnHostSpec.Kind
  | .Feedback => .feedback
  | .Tick => .tick
  | .Advance => .tick

/-- What a controller record says. -/
def record (x : dcqcn.DcqcnTransitionRecord) : DcqcnHostSpec.Record :=
  ⟨kindOf x.kind, x.bound_ns.val, counts x.advance, x.frozen, state x.before, state x.after⟩

/-- The sender a generator represents depends only on its counters, credit and denominator.
Proved by rewriting, so that the kernel never compares two bucket quotients by unfolding. -/
theorem sender_eq {g g' : FlowGeneratorState} {r r' : RateGenerator}
    (h1 : g'.bytes_emitted = g.bytes_emitted) (h2 : g'.packets_emitted = g.packets_emitted)
    (h3 : r'.credit_quanta = r.credit_quanta) (h4 : r'.rate_denominator = r.rate_denominator) :
    SourceProof.sender g' r' = SourceProof.sender g r := by
  simp only [SourceProof.sender, SourceProof.quanta, h1, h2, h3, h4]

/-- The shipped prediction of a pending tick, in quanta. -/
theorem tick_status_eq (r : RateGenerator) (size : U64) :
    scalar.dcqcn_tick_status r size =
      ok (if r.credit_quanta.val + r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤
          U128.max ∧ size.val * 8 * 1000000000 ≤
            r.credit_quanta.val + r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val
        then .Scheduled else .Blocked) := by
  have hn := U64.le_max r.rate_numerator_bits_per_second
  have hi := U64.le_max r.pacing_interval_ns
  have hs := U64.le_max size
  have hni : r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤ U128.max := by
    have := Nat.mul_le_mul hn hi
    simp only [U64.max_eq, U128.max_eq] at this ⊢; omega
  obtain ⟨t, ht, htv⟩ := Protocols.success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from r.rate_numerator_bits_per_second)
    (y := core.convert.num.FromU128U64.from r.pacing_interval_ns)
    (by rw [SourceProof.wide, SourceProof.wide]; exact hni))
  rw [SourceProof.wide, SourceProof.wide] at htv
  obtain ⟨b8, hb8, hb8v⟩ := Protocols.success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from size) (y := 8#u128)
    (by rw [SourceProof.wide, show (8#u128).val = 8 from rfl]
        simp only [U64.max_eq, U128.max_eq] at hs ⊢; omega))
  rw [SourceProof.wide, show (8#u128).val = 8 from rfl] at hb8v
  obtain ⟨cost, hc, hcv⟩ := Protocols.success (U128.mul_spec (x := b8) (y := 1000000000#u128)
    (by rw [hb8v, show (1000000000#u128).val = 1000000000 from rfl]
        simp only [U64.max_eq, U128.max_eq] at hs ⊢; omega))
  rw [hb8v, show (1000000000#u128).val = 1000000000 from rfl] at hcv
  have h := U128.checked_add_bv_spec r.credit_quanta t
  simp only [scalar.dcqcn_tick_status, lift, bind_ok, ht, hb8, hc]
  cases e : U128.checked_add r.credit_quanta t <;> rw [e] at h
  · simp only at h
    have : ¬ (r.credit_quanta.val + r.rate_numerator_bits_per_second.val *
        r.pacing_interval_ns.val ≤ U128.max) := by rw [← htv]; omega
    simp [core.option.Option.is_some_and, this]
  · rename_i total
    obtain ⟨hle, hv, _⟩ := h
    rw [htv] at hle hv
    simp only [core.option.Option.is_some_and,
      scalar.dcqcn_tick_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool.call_once, bind_ok,
      ge_iff_le, UScalar.le_equiv, hv, hcv, hle, true_and]
    split <;> simp_all

/-- The specification's prediction at an integral rate, in quanta. -/
theorem predict_eq (r : RateGenerator) (den : r.rate_denominator.val = 1) (rate : ℕ)
    (g : FlowGeneratorState) :
    DcqcnHostSpec.predict (pace r) rate (SourceProof.sender g r) =
      if min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) * 8 * 1000000000 ≤
          r.credit_quanta.val + rate * r.pacing_interval_ns.val then .scheduled else .blocked := by
  have hq : SourceProof.quanta r = 1000000000 := by simp [SourceProof.quanta, den]
  simp only [DcqcnHostSpec.predict, DcqcnHostSpec.Pacing.at, SourceSpec.Rate.ready,
    SourceSpec.Rate.head, SourceSpec.Rate.gain, SourceProof.sender, pace, hq]
  generalize min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) = m
  generalize r.credit_quanta.val = c
  generalize r.pacing_interval_ns.val = i
  have key : (8 * (m : ℚ) ≤ (c : ℚ) / 1000000000 + (rate : ℚ) * (i : ℚ) / 1000000000) ↔
      m * 8 * 1000000000 ≤ c + rate * i := by
    rw [← add_div, le_div_iff₀ (by norm_num),
      show 8 * (m : ℚ) * 1000000000 = ((m * 8 * 1000000000 : ℕ) : ℚ) by push_cast; ring,
      show (c : ℚ) + rate * i = ((c + rate * i : ℕ) : ℚ) by push_cast; ring]
    exact Nat.cast_le
  by_cases h : m * 8 * 1000000000 ≤ c + rate * i
  · simp [h, key.mpr h]
  · have : ¬ (8 * (m : ℚ) ≤ (c : ℚ) / 1000000000 + (rate : ℚ) * (i : ℚ) / 1000000000) :=
      fun x => h (key.mp x)
    simp [h, this]

/-- What the steps of an unreliable DCQCN sender assume of its generator. Pending
deadlines beyond the stop are outside the prediction domain. Frozen senders
need no further deposits, even at the top of the credit word. -/
structure Admitted (g : FlowGeneratorState) (d : DcqcnGenerator) (stop : U64) : Prop where
  kind : g.kind = .Dcqcn d
  config : validConfig (cfg d.controller.config) = true
  valid : validState (cfg d.controller.config) (state d.controller) = true
  den : d.rate.rate_denominator.val = 1
  mirror : d.rate.rate_numerator_bits_per_second = d.controller.current_rate_bps
  bytes : g.bytes_emitted.val ≤ d.rate.total_bytes.val
  predicted : DcqcnHostSpec.pending (SourceProof.next g.next_emission) = true →
    SourceProof.status g.next_emission.status =
      DcqcnHostSpec.predict (pace d.rate) d.controller.current_rate_bps.val
        (SourceProof.sender g d.rate)
  interval : 0 < d.rate.pacing_interval_ns.val
  window : DcqcnHostSpec.InWindow (SourceProof.next g.next_emission) stop.val
  room : DcqcnHostSpec.Room (SourceProof.next g.next_emission) d.rate.pacing_interval_ns.val
    stop.val d.rate.credit_quanta.val d.controller.config.maximum_rate_bps.val

theorem pending_status (g : FlowGeneratorState) :
    DcqcnHostSpec.pending (SourceProof.next g.next_emission) = true ↔
      g.next_emission.status = .Scheduled ∨ g.next_emission.status = .Blocked := by
  cases hs : g.next_emission.status <;>
    simp [DcqcnHostSpec.pending, SourceProof.next, SourceProof.status, hs]

/-- A pending prediction uses one reserved deposit. The bound is never
needed for feedback on a finished or stopped flow. -/
theorem Admitted.deposit {g : FlowGeneratorState} {d : DcqcnGenerator} {stop : U64}
    (h : Admitted g d stop)
    (active : g.next_emission.status = .Scheduled ∨ g.next_emission.status = .Blocked) :
    d.rate.credit_quanta.val + d.controller.config.maximum_rate_bps.val *
      d.rate.pacing_interval_ns.val ≤ U128.max := by
  have hp := (pending_status g).mpr active
  have hr := h.room
  simp only [DcqcnHostSpec.Room, DcqcnHostSpec.future, hp, h.window hp, and_self,
    ↓reduceIte, Nat.succ_mul] at hr
  rw [U128.max_eq]
  omega

theorem valid_alpha {c : Config} {s : State} (h : validState c s = true) : s.alphaQ63 ≤ alphaOne := by
  simp only [validState, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.1.1.1

theorem valid_rate {c : Config} {s : State} (h : validState c s = true) :
    s.currentRateBps ≤ c.maximumRateBps := by
  simp only [validState, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.2

end DcqcnProof
