import Proof.Hpcc.Arith
import Proof.Roce.Packets
import Proof.Roce.Setup
import Proof.Roce.Window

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

/-- The time of a full packet, if it is within the clock. -/
theorem interval_refines (mtu rate : U64) (some_ : 0 < mtu.val) (moves : 0 < rate.val) :
    ∃ o, days_executor.hpcc.pacing_interval_ns mtu rate = ok o ∧
      o.map (·.val) = if LeanGuard.Days.Turn.frameNs mtu.val rate.val ≤ maxU64 then
        some (LeanGuard.Days.Turn.frameNs mtu.val rate.val) else none := by
  obtain ⟨o, run, value⟩ := HpccProof.pacing_interval_ns_refines mtu rate
  refine ⟨o, (show days_executor.hpcc.pacing_interval_ns mtu rate = RustTime.hpcc.pacing_interval_ns mtu rate by
    with_unfolding_all rfl).trans run, ?_⟩
  rw [value, HpccSpec.pacingIntervalNs, ite_eq_right (by omega)]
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

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The part of `roce_pacer` that is the same for each controller: the interval of a full packet at the rate `top`, and the time of the
last packet. -/
private def paced (t : TrafficKey) (top : U64) (c : days_executor.dcqcn.DcqcnController)
    (kind : days_executor.image.RoceCongestionControl) : Result (core.result.Result RocePacerKey PacerError) := do
  let o ← days_executor.hpcc.pacing_interval_ns t.packet_size_bytes top
  let r ← core.option.Option.ok_or o PacerError.Interval
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue val =>
    let i ← packet_count t
    let i1 ← lift (core.num.U64.saturating_sub i 1#u64)
    let o1 ← lift (U64.checked_mul val i1)
    let r1 ← core.option.Option.ok_or o1 PacerError.Time
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | .Continue val1 =>
      let o2 ← lift (U64.checked_add t.initial_delay_ns val1)
      let r2 ← core.option.Option.ok_or o2 PacerError.Time
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | .Continue _ => ok (.Ok ⟨c, val, kind⟩)
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual RocePacerKey (core.convert.FromSame PacerError) residual
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual RocePacerKey (core.convert.FromSame PacerError) residual
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual RocePacerKey (core.convert.FromSame PacerError) residual

/-- What the compiler writes about the pace of a flow, or refuses. -/
def paces (t : TrafficKey) (top bytes : U64) (c : days_executor.dcqcn.DcqcnController)
    (kind : days_executor.image.RoceCongestionControl) (out : core.result.Result RocePacerKey PacerError) : Prop :=
  let interval := RoceSpec.interval t.packet_size_bytes.val bytes.val t.initial_delay_ns.val top.val
  match out with
  | .Err _ => interval = none
  | .Ok p => interval = some p.interval_ns.val ∧ p.controller = c ∧ p.congestion_control = kind

private theorem paced_refines (t : TrafficKey) (top id bytes : U64) (c : days_executor.dcqcn.DcqcnController)
    (kind : days_executor.image.RoceCongestionControl) (hk : t.kind = .Roce id) (ht : t.termination = .Bytes bytes)
    (hm : 0 < t.packet_size_bytes.val) (moves : 0 < top.val) :
    ∃ out, paced t top c kind = ok out ∧ paces t top bytes c kind out := by
  obtain ⟨o, run, value⟩ := interval_refines t.packet_size_bytes top hm moves
  unfold paced
  rw [run]
  cases o with
  | none =>
    refine ⟨.Err .Interval, by simp, ?_⟩
    split at value
    · cases value
    · rename_i over
      simp [paces, RoceSpec.interval, over]
  | some p =>
  split at value
  swap
  · cases value
  rename_i fits
  have value : p.val = LeanGuard.Days.Turn.frameNs t.packet_size_bytes.val top.val := Option.some.inj value
  obtain ⟨n, count, vn⟩ := packet_count_roce t id bytes hk ht (Nat.ne_of_gt hm)
  change n.val = RoceSpec.packets bytes.val t.packet_size_bytes.val at vn
  have mul (x y : U64) : U64.checked_mul x y = UScalar.tryMkOpt .U64 (x.val * y.val) := RoceProof.checked_word _
  have add (x y : U64) : U64.checked_add x y = UScalar.tryMkOpt .U64 (x.val + y.val) := RoceProof.checked_word _
  simp only [bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, count, lift, mul,
    RoceProof.saturating_sub, show (1#u64).val = 1 from rfl]
  have product := check_word (p.val * (n.val - 1))
  split at product
  · rename_i overflow
    refine ⟨.Err .Time, by simp [product], ?_⟩
    have late : ¬t.initial_delay_ns.val + (n.val - 1) * p.val ≤ maxU64 := by rw [Nat.mul_comm (n.val - 1)]; omega
    simp only [paces, RoceSpec.interval, ← value, ← vn, late, and_false, ite_false]
  obtain ⟨span, run₁, v₁⟩ := product
  simp only [run₁, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, add]
  have sum := check_word (t.initial_delay_ns.val + span.val)
  split at sum
  · rename_i overflow
    refine ⟨.Err .Time, by simp [sum], ?_⟩
    have late : ¬t.initial_delay_ns.val + (n.val - 1) * p.val ≤ maxU64 := by rw [Nat.mul_comm (n.val - 1), ← v₁]; omega
    simp only [paces, RoceSpec.interval, ← value, ← vn, late, and_false, ite_false]
  · rename_i room
    obtain ⟨last, run₂, _⟩ := sum
    refine ⟨.Ok ⟨c, p, kind⟩, by simp [run₂], ?_⟩
    have room : t.initial_delay_ns.val + (n.val - 1) * p.val ≤ maxU64 := by rw [Nat.mul_comm (n.val - 1), ← v₁]; omega
    rw [← value] at fits
    simp only [paces, RoceSpec.interval, ← value, ← vn, room, fits, and_self, ite_true]

/-- **A flow with DCQCN**: its interval is the time of a full packet at the largest rate of its controller, and the controller starts
as the reference does. -/
theorem dcqcn_pacer_refines (r : RoceTrafficKey) (t : TrafficKey) (rate : U64) (k : DcqcnTrafficKey) (id bytes : U64)
    (control : r.control = .Dcqcn k) (hk : t.kind = .Roce id) (ht : t.termination = .Bytes bytes)
    (hm : 0 < t.packet_size_bytes.val) (moves : 0 < k.maximum_rate_bps.val) :
    if LeanGuard.Days.Dcqcn.validConfig (cfg (keyConfig k)) then
      ∃ out c, roce_pacer r t rate = ok out ∧ c.config = keyConfig k ∧
        state c = LeanGuard.Days.Dcqcn.pristine (cfg (keyConfig k)) ∧ paces t k.maximum_rate_bps bytes c .Dcqcn out
    else roce_pacer r t rate = fail .panic := by
  have lowered := lowered_controller_refines k
  split
  · rename_i valid
    rw [ite_eq_left valid] at lowered
    obtain ⟨c, made, config, fresh⟩ := lowered
    obtain ⟨out, run, right⟩ := paced_refines t k.maximum_rate_bps id bytes c .Dcqcn hk ht hm moves
    refine ⟨out, c, ?_, config, fresh, right⟩
    rw [← run]
    simp only [roce_pacer, control, made, bind_ok, config]
    rfl
  · rename_i valid
    rw [ite_eq_right valid] at lowered
    simp [roce_pacer, control, lowered]

/-- **A flow without congestion control** has the rate of its link. -/
theorem line_rate_refines (r : RoceTrafficKey) (t : TrafficKey) (rate : U64) (priority : U8) (id bytes : U64)
    (line : r.control = .LineRate priority) (hk : t.kind = .Roce id) (ht : t.termination = .Bytes bytes)
    (hm : 0 < t.packet_size_bytes.val) :
    ∃ out, roce_pacer r t rate = ok out ∧
      match out with
      | .Err _ => RoceSpec.lineInterval t.packet_size_bytes.val bytes.val t.initial_delay_ns.val rate.val = none
      | .Ok p => RoceSpec.lineInterval t.packet_size_bytes.val bytes.val t.initial_delay_ns.val rate.val = some p.interval_ns.val ∧
          p.congestion_control = .None ∧ cfg p.controller.config = RoceSpec.inert rate.val ∧
          state p.controller = LeanGuard.Days.Dcqcn.pristine (RoceSpec.inert rate.val) := by
  obtain ⟨c, made, config, fresh, valid⟩ := fixed_rate_refines rate
  have inert : cfg c.config = RoceSpec.inert rate.val := by rw [config]; rfl
  rw [inert] at fresh
  by_cases enabled : 3 ≤ rate.val
  · obtain ⟨out, run, right⟩ := paced_refines t rate id bytes c .None hk ht hm (by omega)
    refine ⟨out, ?_, ?_⟩
    · rw [← run]
      simp only [roce_pacer, line, made, bind_ok, valid.mpr enabled, show c.config.maximum_rate_bps = rate by rw [config]; rfl]
      rfl
    · unfold paces at right
      cases out with
      | Err e => simp only [RoceSpec.lineInterval, enabled, ite_true]; exact right
      | Ok p =>
        obtain ⟨interval, rfl, kind⟩ := right
        simp only [RoceSpec.lineInterval, enabled, ite_true]
        exact ⟨interval, kind, inert, fresh⟩
  · have result := validate_refines c.config
    split at result
    · exact (enabled (valid.mp result)).elim
    · obtain ⟨e, he⟩ := result
      refine ⟨.Err .Rate, by simp only [roce_pacer, line, made, bind_ok, he], ?_⟩
      simp only [RoceSpec.lineInterval, enabled, ite_false]

end RoceProof.Setup
