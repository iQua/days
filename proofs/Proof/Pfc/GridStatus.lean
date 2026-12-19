import Proof.Pfc.GridView

namespace PfcControl.Grid

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- Converting a failed unsigned operation to an option preserves the
distinction between exact success and overflow. -/
theorem checked_word {ty : UScalarTy} (n : Nat) :
    Option.ofResult (UScalar.tryMk ty n) = UScalar.tryMkOpt ty n := by
  unfold UScalar.tryMk
  cases UScalar.tryMkOpt ty n <;> rfl

/-- Any two word-sized natural numbers have a double-word product. -/
private theorem mul_fits {x y : Nat} (hx : x ≤ U64.max) (hy : y ≤ U64.max) :
    x * y ≤ U128.max :=
  (Nat.mul_le_mul hx hy).trans (by rw [U64.max_eq, U128.max_eq]; decide)

theorem packet_size_refines (r : RoceGenerator) (psn : U64)
    (h : psn.val ≤ r.pacer.total_bytes.val) :
    ∃ n, packet_size r psn = ok n ∧ n.val = packetSize (senderConfig r) psn.val := by
  obtain ⟨remain, he, hv, _⟩ := success (U64.sub_spec (x := r.pacer.total_bytes) (y := psn) h)
  simp only [packet_size, he, bind_ok, packetSize, senderConfig, UScalar.lt_equiv, hv]
  split
  · rename_i hlt
    exact ⟨_, rfl, (min_eq_left hlt.le).symm⟩
  · rename_i hge
    exact ⟨_, rfl, hv.trans (min_eq_right (Nat.le_of_not_gt hge)).symm⟩

private theorem packet_cost_refines (n : U64) :
    ∃ q, packet_cost n = ok q ∧ q.val = packetCost n.val := by
  have hn : (UScalar.cast .U128 n).val = n.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq]
    exact Nat.mod_eq_of_lt (by have := U64.le_max n; omega)
  obtain ⟨bits, hb, vb⟩ := success
    (U128.mul_spec (x := UScalar.cast .U128 n) (y := 8#u128) (by
      rw [hn, U128.max_eq]
      change n.val * 8 ≤ _
      have := U64.le_max n
      omega))
  rw [hn] at vb
  change bits.val = n.val * 8 at vb
  obtain ⟨q, hq, vq⟩ := success (U128.mul_spec (x := bits) (y := 1000000000#u128) (by
    rw [vb, U128.max_eq]
    change n.val * 8 * 1000000000 ≤ _
    have := U64.le_max n
    omega))
  refine ⟨q, ?_, ?_⟩
  · simp only [packet_cost, lift, bind_ok, hb, hq]
  · rw [vq, vb, Nat.mul_assoc]
    rfl

private theorem widen_product (x y : U64) :
    ∃ p, (core.convert.num.FromU128U64.from x * core.convert.num.FromU128U64.from y) = ok p ∧
      p.val = x.val * y.val := by
  obtain ⟨p, hp, vp⟩ := success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from x) (y := core.convert.num.FromU128U64.from y) (by
      simp only [core.convert.num.FromU128U64.from_val_eq]
      exact mul_fits (by rw [U64.max_eq]; exact U64.le_max x)
        (by rw [U64.max_eq]; exact U64.le_max y)))
  simp only [core.convert.num.FromU128U64.from_val_eq] at vp
  exact ⟨p, hp, vp⟩

/-- The extracted conversion and fallback saturate to the maximum word. -/
private theorem narrow (x : U128) :
    ∃ r, RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok r ∧
      (core.result.Result.unwrap_or r core.num.U64.MAX).val = min maxU64 x.val := by
  unfold RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  simp only [gt_iff_lt, UScalar.lt_equiv, lift, bind_ok]
  split
  · rename_i h
    change maxU64 < x.val at h
    refine ⟨_, rfl, ?_⟩
    rw [core.result.Result.unwrap_or_err, min_eq_left h.le]
    rfl
  · rename_i h
    change ¬ maxU64 < x.val at h
    refine ⟨_, rfl, ?_⟩
    rw [core.result.Result.unwrap_or_ok, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq,
      Nat.mod_eq_of_lt (by unfold maxU64 at h; omega), min_eq_right (Nat.le_of_not_gt h)]

/-- Behavior on the entire word domain, including a zero controller maximum
or a scaled window beyond the representable range. -/
private def machineWindow (c : SenderConfig) (rate : Nat) : Option Nat :=
  if c.windowBytes = 0 then none
  else if c.variableWindow then
    some (max 1 (min maxU64 (c.windowBytes * rate / max c.maximumRateBps 1)))
  else some c.windowBytes

private theorem window_all (r : RoceGenerator) (rate : U64) :
    ∃ w, window_bytes_at_rate r rate = ok w ∧
      w.map UScalar.val = machineWindow (senderConfig r) rate.val := by
  simp only [window_bytes_at_rate, machineWindow, senderConfig, UScalar.eq_equiv,
    show (0#u64).val = 0 by rfl, lift, bind_ok]
  by_cases disabled : r.window_bytes.val = 0
  · simp [disabled]
  by_cases variableWin : r.variable_window = true
  · obtain ⟨prod, hp, vp⟩ := widen_product r.window_bytes rate
    let divisor := core.convert.num.FromU128U64.from
      (core.cmp.impls.OrdU64.max r.controller.config.maximum_rate_bps 1#u64)
    have hd : divisor.val = max r.controller.config.maximum_rate_bps.val 1 := by
      unfold divisor
      rw [core.convert.num.FromU128U64.from_val_eq,
        core.cmp.impls.OrdU64.max_val]
      rfl
    obtain ⟨quot, hq, vq⟩ := success (U128.div_spec prod (y := divisor) (by rw [hd]; omega))
    obtain ⟨result, hr, vr⟩ := narrow quot
    dsimp only [divisor] at hq
    simp only [disabled, variableWin, ite_false, ite_true, hp, hq, hr, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map_some, core.cmp.impls.OrdU64.max_val, vr, vq, vp, hd, max_comm _ (1#u64).val]
    rfl
  · simp [disabled, variableWin]

private def machineBound (r : RoceGenerator) : Bool :=
  (machineWindow (senderConfig r) r.controller.current_rate_bps.val).any
    (fun w => r.next_psn.val - r.snd_una.val ≥ w)

private theorem window_bound_all (r : RoceGenerator) :
    window_bound r = ok (machineBound r) := by
  obtain ⟨w, hw, hw'⟩ := window_all r r.controller.current_rate_bps
  simp only [window_bound, window_bytes, machineBound, hw, bind_ok, ← hw']
  cases w with
  | none => rfl
  | some bytes =>
    have hs : (core.num.U64.saturating_sub r.next_psn r.snd_una).val =
        r.next_psn.val - r.snd_una.val := by
      have := U64.le_max r.next_psn
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
        BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
      exact Nat.mod_eq_of_lt (by omega)
    simp [core.option.Option.is_some_and,
      window_bound.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      lift, hs]

/-- A pending byte frontier is strictly below the largest word. Saturation
of the scaled window therefore preserves its binding decision, even when
the controller has advanced above its configured maximum. -/
private theorem window_bound_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (pending : r.next_psn.val < r.pacer.total_bytes.val)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) :
    window_bound r =
      ok (windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r)) := by
  rw [window_bound_all]
  congr 1
  simp only [machineBound, machineWindow, windowBound, window, senderConfig, senderState]
  by_cases disabled : r.window_bytes.val = 0
  · simp [disabled]
  by_cases variableWin : r.variable_window = true
  · have hd := max_eq_left
      (show 1 ≤ r.controller.config.maximum_rate_bps.val from maximum variableWin)
    have below : r.next_psn.val < maxU64 := pending.trans_le (U64.le_max _)
    simp [disabled, variableWin, hd, maxU64] at below ⊢
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · simp [disabled, variableWin]

private def covered (r : RoceGenerator) : Bool :=
  let credit := r.pacer.credit_quanta.val + tickCredit (senderConfig r) r.controller.current_rate_bps.val
  credit ≤ maxU128 && packetCost (packetSize (senderConfig r) r.next_psn.val) ≤ credit

private theorem checked_cover (r : RoceGenerator) (tick : U128)
    (ht : tick.val = tickCredit (senderConfig r) r.controller.current_rate_bps.val)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    core.option.Option.is_some_and armed_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool
      (U128.checked_add r.pacer.credit_quanta tick) r = ok (covered r) := by
  have h := UScalar.tryMkOpt_eq .U128 (r.pacer.credit_quanta.val + tick.val)
  have he : U128.checked_add r.pacer.credit_quanta tick =
      UScalar.tryMkOpt .U128 (r.pacer.credit_quanta.val + tick.val) := checked_word _
  simp only [covered, ← ht, he]
  cases e : UScalar.tryMkOpt .U128 (r.pacer.credit_quanta.val + tick.val) with
  | none =>
    rw [e] at h
    simp only [UScalar.inBounds, UScalarTy.U128_numBits_eq] at h
    have ho : ¬ r.pacer.credit_quanta.val + tick.val ≤ maxU128 := by unfold maxU128; omega
    simp [core.option.Option.is_some_and, ho]
  | some credit =>
    rw [e] at h
    have hf : r.pacer.credit_quanta.val + tick.val ≤ maxU128 := by
      rw [← h.1]
      exact U128.le_max _
    obtain ⟨n, hn, vn⟩ := packet_size_refines r r.next_psn hp.le
    obtain ⟨cost, hc, vc⟩ := packet_cost_refines n
    simp [core.option.Option.is_some_and,
      armed_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool.call_once,
      hn, hc, hf, vc, vn, h.1]

/-- The predicted status after arming the first tick, including window
binding, short final packets and credit addition overflow. -/
theorem armed_status_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (pending : r.next_psn.val < r.pacer.total_bytes.val)
    (maximum : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) :
    ∃ k, armed_status r = ok k ∧
      status k = armedStatus (senderConfig r) r.controller.current_rate_bps.val (senderState g r) := by
  obtain ⟨tick, he, hv⟩ := widen_product r.controller.current_rate_bps r.pacer.pacing_interval_ns
  change ∃ k, armed_status r = ok k ∧ status k =
    (if r.next_psn.val ≥ r.pacer.total_bytes.val ||
        windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) then
      Status.blocked else if covered r then Status.scheduled else Status.blocked)
  simp only [armed_status, ge_iff_le, UScalar.le_equiv, Nat.not_le_of_lt pending, ite_false,
    decide_false, Bool.false_or, window_bound_refines g r pending maximum, lift, bind_ok,
    he, checked_cover r tick hv pending]
  cases windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r) <;>
    cases covered r <;> exact ⟨_, rfl, rfl⟩

end PfcControl.Grid
