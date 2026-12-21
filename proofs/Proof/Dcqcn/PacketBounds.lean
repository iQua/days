import Proof.Dcqcn.RateBounds
import Proof.Roce.Ticks
import Proof.Dcqcn.Capacity

/-! Unbounded counts narrow to real words. A successful bookkeeping check
is the same extracted source::rate_remaining for both pacing modes. -/

namespace DcqcnProof.RateBounds

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open DcqcnProof.Bounds DcqcnHostSpec

variable {r : RateGenerator} {g : FlowGeneratorState} {left : U64}

private theorem fits {k : ℕ} (h : k ≤ U64.max) :
    ∃ u : U64, narrow k = some u ∧ u.val = k := by
  have fit : k < 2 ^ UScalarTy.U64.numBits := by rw [UScalarTy.U64_numBits_eq]; rw [U64.max_eq] at h; omega
  exact ⟨_, dite_eq_left fit, UScalar.ofNatCore_val_eq fit⟩

private theorem plus_one (x : U64) (h : x.val + 1 ≤ U64.max) :
    ∃ u, U64.checked_add x 1#u64 = some u ∧ u.val = x.val + 1 := by
  have inc := U64.checked_add_bv_spec x 1#u64
  rw [show (1#u64).val = 1 from rfl, U64.max_eq] at inc
  rw [U64.max_eq] at h
  cases e : U64.checked_add x 1#u64 <;> rw [e] at inc
  · simp only at inc
    omega
  · exact ⟨_, rfl, inc.2.1⟩

private theorem prefix_zero (p : Positive r) (g : FlowGeneratorState) :
    packets g r 0 = 0 := by
  have h := ((generator r g 0#u64 p.size p.den p.rate p.interval).2.1 0).1
  obtain ⟨n, -, eq⟩ := h
  rw [Nat.zero_min, SourceSpec.Rate.run] at eq
  exact (Nat.add_left_cancel (eq.symm.trans (Nat.add_zero _).symm))

private theorem packet_count (p : Positive r)
    (checked : source.rate_remaining g r = ok (.Ok left)) (k : ℕ) :
    ∃ n, pacing.rate_packets_within_ticks arithmetic g r false k = ok (.Ok (some n)) ∧
      n.val = packets g r k := by
  obtain ⟨-, bytes, rem⟩ := SourceProof.rate_remaining_ok g r left p.size checked
  simp only [pacing.rate_packets_within_ticks, checked, core.result.Result.Insts.CoreOpsTry.branch,
    Bool.false_eq_true, ↓reduceIte, bind_ok]
  by_cases hl : left = 0#u64
  · have none : r.total_bytes.val = g.bytes_emitted.val := by
      have h := rem.1
      simp [hl] at h
      omega
    exact ⟨0#u64, by simp [hl], by simp [packets, within, full, whole, tail, none]⟩
  by_cases zero : k = 0
  · subst k
    exact ⟨0#u64, by simp [hl, arithmetic], (prefix_zero p g).symm⟩
  obtain ⟨b, n, t, sub, div, mod, nv, tv⟩ := division p bytes
  let c := full (whole g r) (price r) r.credit_quanta.val (gain r) k
  have limit : min (min ((r.credit_quanta.val + k * gain r) / price r) k) (whole g r) = c := by
    unfold c full
    rw [min_comm _ (whole g r), min_comm _ k, min_assoc]
  have c_le : c ≤ U64.max := by
    have hn : c ≤ whole g r := le_trans (min_le_left ..) (min_le_left ..)
    rw [U64.max_eq]
    exact hn.trans (nv ▸ U64.le_max n)
  obtain ⟨u, hu, uv⟩ := fits c_le
  have total : packets g r k ≤ U64.max := ((generator r g 0#u64 p.size p.den p.rate p.interval).2.1 k).2
  have count : packets g r k = c + if tail g r ≠ 0 ∧ c = whole g r ∧ finish g r ≤ k then 1 else 0 := rfl
  rw [count] at total ⊢
  simp only [hl, ↓reduceIte, sub, div, mod, gain_eq, cost_eq, remaining_eq p bytes,
    show cost (scale r) r.packet_size_bytes.val = price r from rfl, bind_ok, bne_iff_ne]
  have eqt : t ≠ 0#u64 ↔ tail g r ≠ 0 := by rw [ne_eq, UScalar.eq_equiv, tv]; rfl
  simp only [arithmetic, bind_ok, show (0#u64).val = 0 from rfl, decide_eq_true_eq, zero, p.price_pos,
    eqt, nv, lift, ↓reduceIte, limit, hu]
  by_cases done : tail g r ≠ 0 ∧ c = whole g r ∧ finish g r ≤ k
  · rw [ite_eq_left done] at total ⊢
    obtain ⟨v, hv, vv⟩ := plus_one u (by rw [uv]; exact total)
    exact ⟨v, by simp [done.1, done.2.1, not_lt.mpr done.2.2, hv], by rw [vv, uv]⟩
  · rw [ite_eq_right done]
    refine ⟨u, ?_, by simp [uv]⟩
    split_ifs <;> first | rfl | omega

theorem within_ticks (p : Positive r) (checked : source.rate_remaining g r = ok (.Ok left))
    (k : ℕ) :
    ∃ n, pacing.rate_packets_within_ticks arithmetic g r false k = ok (.Ok (some n)) ∧
      Packets (SourceProof.rspec r) (SourceProof.sender g r) k n.val := by
  obtain ⟨n, run, v⟩ := packet_count p checked k
  exact ⟨n, run, v.symm ▸ ((generator r g 0#u64 p.size p.den p.rate p.interval).2.1 k).1⟩

def window (g : FlowGeneratorState) (r : RateGenerator) (stop : U64) :=
  future (SourceProof.next g.next_emission) r.pacing_interval_ns.val stop.val

/-- Apply the status, deadline and inclusive grid guards to the unbounded
finishing time. A pending timer after the stop has an empty budget here. -/
theorem executable (p : Positive r) (checked : source.rate_remaining g r = ok (.Ok left))
    (stop : U64) :
    pacing.executable_rate_pacing_ticks arithmetic g r stop false =
      ok (.Ok (min (finish g r) (window g r stop))) := by
  have bytes := (SourceProof.rate_remaining_ok g r left p.size checked).2.1
  obtain ⟨n, grid, hv⟩ := RoceProof.ticks_from_refines g.next_emission.departure_time_ns
    stop r.pacing_interval_ns
  by_cases late : stop.val < g.next_emission.departure_time_ns.val
  · have off : ¬ g.next_emission.departure_time_ns.val ≤ stop.val := not_le.mpr late
    cases hs : g.next_emission.status <;>
      simp [pacing.executable_rate_pacing_ticks, hs, window, future, SourceProof.next, off,
        arithmetic, gt_iff_lt, UScalar.lt_equiv, late]
  have le := le_of_not_gt late
  simp [RoceProof.tickCount, late, p.interval.ne'] at hv
  cases hs : g.next_emission.status <;>
    simp only [pacing.executable_rate_pacing_ticks, hs, bind_ok, Bool.false_eq_true, ↓reduceIte,
      gt_iff_lt, UScalar.lt_equiv, late, checked, core.result.Result.Insts.CoreOpsTry.branch,
      grid, remaining_eq p bytes, window, future, pending, SourceProof.next, SourceProof.status] <;>
    simp [arithmetic, hv, le]

theorem remaining_unique {a b : ℕ} {v : SourceSpec.Rate} {s : SourceSpec.Rate.Sender}
    (ha : v.RemainingTicks s a) (hb : v.RemainingTicks s b) : a = b := by
  exact le_antisymm (le_of_not_gt fun h => (not_lt.mpr hb.1) (ha.2 _ h))
    (le_of_not_gt fun h => (not_lt.mpr ha.1) (hb.2 _ h))

theorem generated_packets (p : Positive r) (checked : source.rate_remaining g r = ok (.Ok left))
    (stop : U64) :
    ∃ n, pacing.executable_rate_packets arithmetic g r stop false = ok (.Ok (some n)) ∧
      Packets (SourceProof.rspec r) (SourceProof.sender g r) (window g r stop) n.val := by
  obtain ⟨n, run, t, ht, count⟩ := within_ticks p checked (min (finish g r) (window g r stop))
  have hf : (SourceProof.rspec r).RemainingTicks (SourceProof.sender g r) (finish g r) :=
    (generator r g stop p.size p.den p.rate p.interval).1
  rw [remaining_unique ht hf, min_comm (finish g r) _, min_assoc, min_self] at count
  refine ⟨n, ?_, _, hf, count⟩
  simp only [pacing.executable_rate_packets, executable p checked,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, run]

/-- The descriptor for the first tick is already reserved. No successor
is issued for an emission on the last executable tick. -/
theorem allocations (p : Positive r) (checked : source.rate_remaining g r = ok (.Ok left))
    (stop : U64) :
    ∃ n, pacing.rate_payload_allocations arithmetic g r stop false = ok (.Ok (some n)) ∧
      Allocations (SourceProof.rspec r) (SourceProof.sender g r) (SourceProof.next g.next_emission)
        stop.val n.val := by
  let k := min (finish g r) (window g r stop)
  have spec : Allocations (SourceProof.rspec r) (SourceProof.sender g r)
      (SourceProof.next g.next_emission) stop.val (packets g r (k - 1)) :=
    (generator r g stop p.size p.den p.rate p.interval).2.2
  simp only [pacing.rate_payload_allocations, executable p checked,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  by_cases zero : k = 0
  · rw [zero, Nat.zero_sub, prefix_zero p] at spec
    exact ⟨0#u64, by simp [arithmetic, ← show k = min (finish g r) (window g r stop) from rfl, zero], spec⟩
  obtain ⟨n, run, nv⟩ := packet_count p checked (k - 1)
  have pos : 1 ≤ k := Nat.pos_of_ne_zero zero
  refine ⟨n, ?_, by rw [nv]; exact spec⟩
  simp only [arithmetic, bind_ok, show (0#u64).val = 0 from rfl, show (1#u64).val = 1 from rfl,
    decide_eq_true_eq, ← show k = min (finish g r) (window g r stop) from rfl, zero, pos, ↓reduceIte]
  exact run

def maximum (d : DcqcnGenerator) : RateGenerator :=
  {d.rate with rate_numerator_bits_per_second := d.controller.config.maximum_rate_bps}

/-- The extracted maximum-rate lookup bounds every prefix of the adaptive
pacer. Feedback can be interleaved anywhere in the prefix. -/
theorem forecast {d : DcqcnGenerator} {stop : U64} {k : ℕ} {s : SourceSpec.Rate.Sender}
    (admitted : Admitted g d stop) (shape : Positive (maximum d))
    (checked : source.rate_remaining g (maximum d) = ok (.Ok left))
    (moves : Paced (pace d.rate) d.controller.config.maximum_rate_bps.val
      (SourceProof.sender g d.rate) k s) (ticks : k ≤ window g (maximum d) stop) :
    pacing.fastest d = ok (maximum d) ∧
    ∃ n, pacing.executable_rate_packets arithmetic g (maximum d) stop false = ok (.Ok (some n)) ∧
      s.packets - g.packets_emitted.val ≤ n.val := by
  obtain ⟨n, run, slots⟩ := generated_packets shape checked stop
  have rate : SourceProof.rspec (maximum d) =
      (pace d.rate).at d.controller.config.maximum_rate_bps.val := by
    simp [SourceProof.rspec, maximum, pace, Pacing.at, admitted.den]
  rw [rate] at slots
  exact ⟨rfl, n, run, moves.generated admitted.bytes ticks slots⟩

end DcqcnProof.RateBounds
