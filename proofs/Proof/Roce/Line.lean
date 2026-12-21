import Proof.Roce.Setup
import Proof.Roce.Packets

namespace RoceProof.Setup

open Aeneas Aeneas.Std Result Protocols RustEndpoints RustEndpoints.scenario.compile
open LeanGuard.Days.Roce

/-- Packet-count branch used by every byte-terminated RoCE queue pair.
    No condition on total bytes, initial delay, or pacing interval is needed. -/
theorem packet_count_roce (t : TrafficKey) (id bytes : U64) (hk : t.kind = .Roce id)
    (ht : t.termination = .Bytes bytes) (hm : t.packet_size_bytes.val ≠ 0) :
    ∃ n, packet_count t = ok n ∧ n.val = bytes.val ⌈/⌉ t.packet_size_bytes.val := by
  simpa [packet_count, hk, ht] using success
    (core.num.U64.div_ceil.spec bytes t.packet_size_bytes hm)

theorem packet_count_roce_zero_size (t : TrafficKey) (id bytes : U64) (hk : t.kind = .Roce id)
    (ht : t.termination = .Bytes bytes) (hm : t.packet_size_bytes.val = 0) :
    packet_count t = fail .divisionByZero := by
  simp [packet_count, hk, ht]
  exact UScalar.div_ceil_zero _ _ hm

theorem packet_count_roce_duration (t : TrafficKey) (id ns : U64) (hk : t.kind = .Roce id)
    (ht : t.termination = .DurationNs ns) : packet_count t = fail .panic := by
  simp [packet_count, hk, ht]

theorem byte_cost (mtu : U64) :
    ∃ bits cost, core.convert.num.FromU128U64.from mtu * 8#u128 = ok bits ∧
      bits * 1000000000#u128 = ok cost ∧ cost.val = packetCost mtu.val := by
  obtain ⟨bits, hb, vb⟩ := success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from mtu) (y := 8#u128) (by
      rw [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
      change mtu.val * 8 ≤ _
      have := U64.le_max mtu
      omega))
  rw [core.convert.num.FromU128U64.from_val_eq] at vb
  change bits.val = mtu.val * 8 at vb
  obtain ⟨cost, hc, vc⟩ := success (U128.mul_spec (x := bits) (y := 1000000000#u128) (by
    rw [vb, U128.max_eq]
    change mtu.val * 8 * 1000000000 ≤ _
    have := U64.le_max mtu
    omega))
  refine ⟨bits, cost, hb, hc, ?_⟩
  rw [vc, vb, Nat.mul_assoc]
  rfl

theorem interval_refines (mtu rate : U64) (hr : rate.val ≠ 0) :
    ∃ bits cost q, core.convert.num.FromU128U64.from mtu * 8#u128 = ok bits ∧
      bits * 1000000000#u128 = ok cost ∧
      core.num.U128.div_ceil cost (core.convert.num.FromU128U64.from rate) = ok q ∧
      q.val = noccPacingIntervalNs mtu.val rate.val := by
  obtain ⟨bits, cost, hb, hc, vc⟩ := byte_cost mtu
  obtain ⟨q, hq, vq⟩ := success (core.num.U128.div_ceil.spec cost
    (core.convert.num.FromU128U64.from rate) (by
      rw [core.convert.num.FromU128U64.from_val_eq]
      exact hr))
  refine ⟨bits, cost, q, hb, hc, hq, ?_⟩
  rw [vq, Nat.ceilDiv_eq_add_pred_div, core.convert.num.FromU128U64.from_val_eq, vc]
  rfl

private theorem check_word (n : Nat) :
    if maxU64 < n then UScalar.tryMkOpt .U64 n = none
    else ∃ w, UScalar.tryMkOpt .U64 n = some w ∧ w.val = n := by
  have h := UScalar.tryMkOpt_eq .U64 n
  cases e : UScalar.tryMkOpt .U64 n with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U64_numBits_eq] at h
    rw [ite_eq_left (by unfold maxU64; omega)]
  | some w =>
    rw [e] at h
    have fit : n ≤ maxU64 := by rw [← h.1]; exact U64.le_max _
    rw [ite_eq_right (Nat.not_lt_of_le fit)]
    exact ⟨w, rfl, h.1⟩

def lineMatches (t : TrafficKey) (rate bytes : U64)
    (out : core.result.Result RocePacerKey PacerError) : Prop :=
  let interval := RoceSpec.lineInterval t.packet_size_bytes.val bytes.val
    t.initial_delay_ns.val rate.val
  match out with
  | .Err _ => interval = none
  | .Ok p =>
    interval = some p.interval_ns.val ∧ p.congestion_control = .None ∧
    cfg p.controller.config = RoceSpec.inert rate.val ∧
    state p.controller = LeanGuard.Days.Dcqcn.pristine (RoceSpec.inert rate.val)

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Both checked arithmetic operations on the nominal timeline are
necessary, even if the transfer will be cut short by the stop. -/
theorem line_rate_refines (r : RoceTrafficKey) (t : TrafficKey) (rate : U64)
    (priority : U8) (id bytes : U64) (line : r.control = .LineRate priority)
    (hk : t.kind = .Roce id) (ht : t.termination = .Bytes bytes)
    (hm : 0 < t.packet_size_bytes.val) :
    ∃ out, roce_pacer r t rate = ok out ∧ lineMatches t rate bytes out := by
  obtain ⟨c, hc, cc, pristine, valid⟩ := fixed_rate_refines rate
  have config : cfg c.config = RoceSpec.inert rate.val := by rw [cc]; rfl
  rw [config] at pristine
  simp only [roce_pacer, line, hc, bind_ok]
  by_cases enabled : 3 ≤ rate.val
  · obtain ⟨bits, cost, q, hb, hcost, hq, vq⟩ := interval_refines t.packet_size_bytes rate (by omega)
    obtain ⟨n, hn, vn⟩ := packet_count_roce t id bytes hk ht (Nat.ne_of_gt hm)
    change n.val = RoceSpec.packets bytes.val t.packet_size_bytes.val at vn
    simp only [valid.mpr enabled, bind_ok, lift, hb, hcost, hq, gt_iff_lt, UScalar.lt_equiv,
      core.convert.num.FromU128U64.from_val_eq, show core.num.U64.MAX.val = maxU64 by rfl]
    by_cases over : maxU64 < q.val
    · simp only [over, ite_true]
      refine ⟨_, rfl, ?_⟩
      simp [lineMatches, RoceSpec.lineInterval, ← vq, Nat.not_le.mpr over]
    let d := q.cast .U64
    have vd : d.val = q.val := by
      simp only [d, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
      exact Nat.mod_eq_of_lt (by unfold maxU64 at over; omega)
    have mul (x y : U64) : U64.checked_mul x y = UScalar.tryMkOpt .U64 (x.val * y.val) :=
      PfcControl.Grid.checked_word _
    have add (x y : U64) : U64.checked_add x y = UScalar.tryMkOpt .U64 (x.val + y.val) :=
      PfcControl.Grid.checked_word _
    have fit := Nat.le_of_not_lt over
    simp only [over, ite_false, hn, bind_ok, mul, RoceProof.saturating_sub, show (1#u64).val = 1 by rfl,
      show (UScalar.cast .U64 q).val = q.val from vd, Nat.mul_comm q.val (n.val - 1)]
    have product := check_word ((n.val - 1) * q.val)
    split at product
    · rename_i overflow
      simp only [product, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      have late := Nat.not_le.mpr (lt_of_lt_of_le overflow
        (Nat.le_add_left _ t.initial_delay_ns.val))
      simp [lineMatches, RoceSpec.lineInterval, ← vq, ← vn, late]
    · obtain ⟨span, he, ve⟩ := product
      simp only [he, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        add, ve]
      have finish := check_word (t.initial_delay_ns.val + (n.val - 1) * q.val)
      split at finish
      · rename_i overflow
        simp [finish, lineMatches, RoceSpec.lineInterval, ← vq, ← vn, Nat.not_le.mpr overflow]
      · rename_i room
        obtain ⟨last, hl, _⟩ := finish
        simp [hl, lineMatches, RoceSpec.lineInterval, ← vq, ← vn, enabled, fit,
          Nat.le_of_not_lt room, config, pristine, show (UScalar.cast .U64 q).val = q.val from vd]
  · have result := validate_refines c.config
    split at result
    · exact (enabled (valid.mp result)).elim
    · obtain ⟨e, he⟩ := result
      simp [he, lineMatches, RoceSpec.lineInterval, enabled]

end RoceProof.Setup
