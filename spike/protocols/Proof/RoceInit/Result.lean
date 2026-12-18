import Proof.RoceInit.Constant
import Proof.RoceInit.Controller
import Proof.RoceInit.Grid

namespace RoceInitProof

open Aeneas Aeneas.Std Result RustRoceInit RustRoceInit.scenario.compile
open LeanGuard.Days LeanGuard.Days.Roce

def gridConfig (r : RoceTrafficKey) (t : TrafficKey) (bytes : U64) (p : RocePacerKey) :
    SenderConfig where
  mtuBytes := t.packet_size_bytes.val
  totalBytes := bytes.val
  pacingIntervalNs := p.interval_ns.val
  rtoNs := r.retransmit_timeout_ns.val
  windowBytes := r.window_bytes.val
  variableWindow := r.variable_window
  maximumRateBps := p.controller.config.maximum_rate_bps.val
  initialRateBps := p.controller.config.initial_rate_bps.val
  congestionControl :=
    match p.congestion_control with | .Dcqcn => .dcqcn | .None => .none

/-- Only this diagnostic uses formatted output. Check the length, byte
    sequence and the position of the one u64 argument in the emitted code. -/
private theorem diagnostic (rate : U64) (e : days_executor.dcqcn.DcqcnArithmeticError) :
    roce_pacer.closure.Insts.CoreOpsFunctionFnOnceTupleDcqcnArithmeticErrorCompileError.call_once
      rate e = ok (.Invalid
        ("a queue pair without congestion control needs a host line rate of at least 3 bit/s, got " ++
        toString rate.val)) := by
  simp only [
    roce_pacer.closure.Insts.CoreOpsFunctionFnOnceTupleDcqcnArithmeticErrorCompileError.call_once,
    RustRoceInit.core.fmt.rt.Argument.new_display, RustRoceInit.core.fmt.Arguments.new,
    RustRoceInit.alloc.fmt.format, Array.make_val, bind_ok, RustRoceInit.core.hint.must_use]
  rw [ite_eq_left (by decide +kernel)]
  rw [show String.fromUTF8? _ =
    some "a queue pair without congestion control needs a host line rate of at least 3 bit/s, got "
    from by decide +kernel]
  simp only [bind_ok]

/-- Validation happens before either division, including on a zero rate. -/
theorem line_rate_invalid (r : RoceTrafficKey) (t : TrafficKey) (rate : U64) (priority : U8)
    (hc : r.control = .LineRate priority) (hr : rate.val < 3) :
    roce_pacer r t rate = ok (.Err (.Invalid
      ("a queue pair without congestion control needs a host line rate of at least 3 bit/s, got " ++
      toString rate.val))) := by
  obtain ⟨c, hfixed, hcfg, _, _⟩ := fixed_rate_refines rate
  have invalid : ∃ e, c.config.validate = ok (.Err e) := by
    rw [hcfg]
    simp [days_executor.dcqcn.DcqcnControllerConfig.validate, fixedConfig, UScalar.lt_equiv, hr,
      days_executor.dcqcn.DcqcnArithmeticError.InvalidConfiguration.constructor]
  obtain ⟨e, he⟩ := invalid
  simp [roce_pacer, hc, hfixed, he, core.result.Result.map_err, diagnostic,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Exact control and overflow order for any traffic descriptor. The
    packet-count computation is reached only if the interval fits u64. -/
theorem line_rate_all (r : RoceTrafficKey) (t : TrafficKey) (rate : U64) (priority : U8)
    (hc : r.control = .LineRate priority) (hr : 3 ≤ rate.val) :
    let interval := noccPacingIntervalNs t.packet_size_bytes.val rate.val
    if maxU64 < interval then
      roce_pacer r t rate = ok (.Err (.Invalid
        "the line-rate pacing interval of a queue pair exceeds u64"))
    else ∃ p : RocePacerKey,
      p.controller.config = fixedConfig rate ∧
      state p.controller = Dcqcn.pristine (cfg (fixedConfig rate)) ∧
      p.interval_ns.val = interval ∧ p.congestion_control = .None ∧
      roce_pacer r t rate = (do
        let n ← packet_count t
        if maxU64 < lastTick t interval n.val
        then ok (.Err (.Invalid "packet input time exceeds u64"))
        else ok (.Ok p)) := by
  obtain ⟨c, hfixed, hcfg, hs, hv⟩ := fixed_rate_refines rate
  obtain ⟨bits, cost, q, hb, hm, hd, vq⟩ := interval_refines t.packet_size_bytes rate (by omega)
  rw [hcfg] at hs
  have narrow := interval_narrow q
  simp only [roce_pacer, hc, hfixed, bind_ok, hv.mpr hr, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, lift, hb, hm, hd, ← vq]
  split at narrow
  · rename_i over
    simp [over, narrow,
      roce_pacer.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCompileError.call_once,
      to_owned_literal,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · rename_i fits
    rw [ite_eq_right fits]
    obtain ⟨interval, hinterval, vi⟩ := narrow
    refine ⟨⟨c, interval, .None⟩, hcfg, hs, vi, rfl, ?_⟩
    simp only [hinterval, bind_ok, ← vi]
    congr 1
    funext n
    have timeline := timeline_refines t interval n
    dsimp only at timeline
    split at timeline
    · rename_i over
      simp [timeline, over, core.option.Option.ok_or_else,
        roce_pacer.closure_3.Insts.CoreOpsFunctionFnOnceTupleCompileError.call_once,
        to_owned_literal,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rename_i good
      obtain ⟨last, he, _⟩ := timeline
      simp [he, good, core.option.Option.ok_or_else]

/-- For RoCE, the compiler constructs exactly LeanGuard's fixed-rate
    pacing interval and pristine controller or reports the first overflow. -/
theorem line_rate_refines (r : RoceTrafficKey) (t : TrafficKey) (rate : U64) (priority : U8)
    (hc : r.control = .LineRate priority) (hr : 3 ≤ rate.val)
    (id bytes : U64) (hk : t.kind = .Roce id) (ht : t.termination = .Bytes bytes)
    (hm : t.packet_size_bytes.val ≠ 0) :
    let interval := noccPacingIntervalNs t.packet_size_bytes.val rate.val
    let packets := bytes.val ⌈/⌉ t.packet_size_bytes.val
    if maxU64 < interval then
      roce_pacer r t rate = ok (.Err (.Invalid
        "the line-rate pacing interval of a queue pair exceeds u64"))
    else if maxU64 < lastTick t interval packets then
      roce_pacer r t rate = ok (.Err (.Invalid "packet input time exceeds u64"))
    else ∃ p, roce_pacer r t rate = ok (.Ok p) ∧
      p.controller.config = fixedConfig rate ∧
      state p.controller = Dcqcn.pristine (cfg (fixedConfig rate)) ∧
      p.interval_ns.val = interval ∧ p.congestion_control = .None ∧
      validNoccInterval (gridConfig r t bytes p) = true := by
  have h := line_rate_all r t rate priority hc hr
  dsimp only at h ⊢
  split at h
  · rename_i over
    rwa [ite_eq_left over]
  · rename_i fits
    rw [ite_eq_right fits]
    obtain ⟨p, hcfg, hs, vi, hp, run⟩ := h
    obtain ⟨n, hn, vn⟩ := packet_count_roce t id bytes hk ht hm
    simp only [hn, bind_ok, vn] at run
    split
    · rename_i over
      rwa [ite_eq_left over] at run
    · rename_i good
      rw [ite_eq_right good] at run
      refine ⟨p, run, hcfg, hs, vi, hp, ?_⟩
      simp [validNoccInterval, gridConfig, hp, hcfg, fixedConfig, vi, hr]

/-- Exact acceptance domain, without assuming a valid line rate, positive MTU,
    or representable intermediate timestamps. -/
theorem line_rate_accepts_iff (r : RoceTrafficKey) (t : TrafficKey) (rate : U64) (priority : U8)
    (hc : r.control = .LineRate priority) (id bytes : U64)
    (hk : t.kind = .Roce id) (ht : t.termination = .Bytes bytes) :
    let interval := noccPacingIntervalNs t.packet_size_bytes.val rate.val
    let packets := bytes.val ⌈/⌉ t.packet_size_bytes.val
    (∃ p, roce_pacer r t rate = ok (.Ok p)) ↔
      3 ≤ rate.val ∧ 0 < t.packet_size_bytes.val ∧ interval ≤ maxU64 ∧
      lastTick t interval packets ≤ maxU64 := by
  dsimp only
  by_cases hr : 3 ≤ rate.val
  · by_cases hm : t.packet_size_bytes.val = 0
    · have h := line_rate_all r t rate priority hc hr
      dsimp only at h
      split at h
      · simp [h, hm]
      · obtain ⟨_, _, _, _, _, run⟩ := h
        simp [run, packet_count_roce_zero_size t id bytes hk ht hm, hm]
    have h := line_rate_refines r t rate priority hc hr id bytes hk ht hm
    dsimp only at h
    split at h
    · rename_i over
      simp [h, Nat.not_le_of_lt over]
    · rename_i fits
      split at h
      · rename_i over
        simp [h, Nat.not_le_of_lt over]
      · rename_i good
        obtain ⟨p, run, _⟩ := h
        exact iff_of_true ⟨p, run⟩ ⟨hr, Nat.pos_of_ne_zero hm,
          Nat.le_of_not_lt fits, Nat.le_of_not_lt good⟩
  · simp [line_rate_invalid r t rate priority hc (Nat.lt_of_not_ge hr), hr]

/-- A successful pacer has the least interval that earns a full MTU per tick.
    The reference sender is ready immediately for any nonempty transfer.
    This is a consequence for initialSender, separate from the inline assembly
    of the Rust generator record. -/
theorem line_rate_ready (r : RoceTrafficKey) (t : TrafficKey) (rate : U64) (priority : U8)
    (hc : r.control = .LineRate priority) (id bytes : U64)
    (hk : t.kind = .Roce id) (ht : t.termination = .Bytes bytes)
    (p : RocePacerKey) (run : roce_pacer r t rate = ok (.Ok p)) :
    let c := gridConfig r t bytes p
    validNoccInterval c = true ∧
    (validSenderConfig c = true ↔
      t.packet_size_bytes.val < 2 ^ 32 ∧ bytes.val > 0 ∧ r.variable_window = false) ∧
    (∀ ns, p.interval_ns.val ≤ ns ↔ packetCost t.packet_size_bytes.val ≤ rate.val * ns) ∧
    (initialSender c t.initial_delay_ns.val rate.val).status =
      if bytes.val = 0 then .blocked else .scheduled := by
  obtain ⟨hr, hm, fit, good⟩ :=
    (line_rate_accepts_iff r t rate priority hc id bytes hk ht).mp ⟨p, run⟩
  have h := line_rate_refines r t rate priority hc hr id bytes hk ht (Nat.ne_of_gt hm)
  dsimp only at h ⊢
  rw [ite_eq_right (Nat.not_lt_of_le fit), ite_eq_right (Nat.not_lt_of_le good)] at h
  obtain ⟨q, hq, hcfg, _, vi, hp, valid⟩ := h
  have heq : p = q := by simpa [run] using hq
  subst q
  have enough (ns : Nat) : p.interval_ns.val ≤ ns ↔
      packetCost t.packet_size_bytes.val ≤ rate.val * ns := by
    rw [vi, ← ceilDiv_le_iff_le_mul (show 0 < rate.val by omega), Nat.ceilDiv_eq_add_pred_div]
    rfl
  have credit := (enough p.interval_ns.val).mp le_rfl
  have pos : 0 < p.interval_ns.val := by
    by_contra! hz
    have hzero := (enough 0).mp hz
    simp [packetCost, creditScale] at hzero
    omega
  have bound (x : U64) : x.val ≤ maxU64 := U64.le_max _
  refine ⟨valid, ?_, enough, ?_⟩
  · cases hw : r.variable_window <;>
      simp [validSenderConfig, gridConfig, hp, hcfg, fixedConfig, bound, pos, hm, hw]
  · have fits : rate.val * p.interval_ns.val ≤ maxU128 :=
      le_trans (Nat.mul_le_mul (U64.le_max rate) (U64.le_max p.interval_ns)) (by decide)
    have covers : packetCost (min t.packet_size_bytes.val bytes.val) ≤
        rate.val * p.interval_ns.val :=
      le_trans (Nat.mul_le_mul_right _ (min_le_left _ _)) credit
    simp [initialSender, armedStatus, windowBound, window, gridConfig, tickCredit,
      packetSize, fits, covers]
    by_cases hw : r.window_bytes.val = 0 <;> by_cases hv : r.variable_window = true <;> simp [hw, hv]

end RoceInitProof
