import Proof.Hpcc.Control

/-!
# HPCC scalar host and switch runtime refinement

Refines all runtime step functions in `days_executor::scalar::hpcc`:
- Pacing / status / settling: `packet_wire_bytes`, `armed_status`, `settled_status`,
  `settle_sender`, `restart_time_ns`, `restart_pacer`, `pace`
- Packet build and Go-Back-N receive: `data_packet`, `receive_data`
- Feedback (ACK/NACK) and timeout: `feedback`, `live_timeout`, `timeout`
- Switch INT lifecycle: `switch_int_drop`, `switch_int_dequeue`
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime

attribute [local simp]
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame
  core.result.Result.Insts.CoreOpsTry.branch
  core.option.Option.ok_or
  lift

/-! ### `packet_wire_bytes`, `packet_cost`, `armed_status`, `settled_status`, `settle_sender` -/

theorem packet_wire_bytes_refines (sender : hpcc.HpccGenerator) (psn : U64) :
    ∃ o, scalar.hpcc.packet_wire_bytes sender psn = ok o ∧
      o.map (·.val) =
        let p := HpccSpec.packetPayloadBytes sender.pacer.mtu_bytes.val sender.pacer.total_bytes.val psn.val
        if p + sender.int_wire_bytes.val ≤ HpccSpec.maxU64 then
          some (p + sender.int_wire_bytes.val)
        else none := by
  obtain ⟨p, hp, hpv⟩ := packet_payload_bytes_refines sender.pacer.mtu_bytes sender.pacer.total_bytes psn
  have hadd := U64.checked_add_bv_spec p sender.int_wire_bytes
  refine ⟨U64.checked_add p sender.int_wire_bytes, ?_, ?_⟩
  · simp only [scalar.hpcc.packet_wire_bytes, hp, bind_ok]
  · cases e : U64.checked_add p sender.int_wire_bytes <;> rw [e] at hadd
    · simp only at hadd
      have hgt : p.val + sender.int_wire_bytes.val > HpccSpec.maxU64 := by
        rw [U64.max_eq] at hadd; simp only [HpccSpec.maxU64]; omega
      rw [← hpv]
      simp [show ¬(p.val + sender.int_wire_bytes.val ≤ HpccSpec.maxU64) by omega]
    · rename_i w
      obtain ⟨hle, hwv, _⟩ := hadd
      have hle' : p.val + sender.int_wire_bytes.val ≤ HpccSpec.maxU64 := by
        rw [U64.max_eq] at hle; simp only [HpccSpec.maxU64]; omega
      rw [← hpv]
      simp [hle', hwv]

theorem packet_cost_refines (wire_bytes : U64) :
    ∃ c, scalar.hpcc.packet_cost wire_bytes = ok c ∧
      c.val = HpccSpec.packetCreditCost wire_bytes.val := by
  obtain ⟨c, hc, hcv⟩ := u128_mul (UScalar.cast .U128 wire_bytes) (UScalar.cast .U128 hpcc.BITS_PER_BYTE_NS)
    (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
  rw [cast_u128_u64, cast_u128_u64, bits_per_byte_ns_val] at hcv
  exact ⟨c, by simp only [scalar.hpcc.packet_cost, lift, bind_ok, hc], hcv⟩

def armedReadySpec (sender : hpcc.HpccGenerator) : Prop :=
  sender.next_psn.val < sender.pacer.total_bytes.val ∧
  HpccSpec.windowBound sender.next_psn.val sender.snd_una.val sender.window_bytes.val = false ∧
  let p := HpccSpec.packetPayloadBytes sender.pacer.mtu_bytes.val sender.pacer.total_bytes.val sender.next_psn.val
  p + sender.int_wire_bytes.val ≤ HpccSpec.maxU64 ∧
  sender.pacer.credit_quanta.val + sender.current_rate_bps.val * sender.pacer.pacing_interval_ns.val ≤ U128.max ∧
  HpccSpec.packetCreditCost (p + sender.int_wire_bytes.val) ≤
    sender.pacer.credit_quanta.val + sender.current_rate_bps.val * sender.pacer.pacing_interval_ns.val

theorem armed_status_refines (sender : hpcc.HpccGenerator) :
    ∃ st, scalar.hpcc.armed_status sender = ok st ∧
      (st = .Scheduled ↔ armedReadySpec sender) ∧
      (st = .Scheduled ∨ st = .Blocked) := by
  by_cases hdone : sender.next_psn ≥ sender.pacer.total_bytes
  · have hdv : sender.pacer.total_bytes.val ≤ sender.next_psn.val := (UScalar.le_equiv _ _).mp hdone
    refine ⟨.Blocked, by simp [scalar.hpcc.armed_status, hdone], ?_, Or.inr rfl⟩
    simp only [armedReadySpec]; constructor <;> intro h <;> [cases h; omega]
  · have hlt : sender.next_psn.val < sender.pacer.total_bytes.val := by
      have := (UScalar.le_equiv sender.pacer.total_bytes sender.next_psn).not.mp hdone; omega
    have hwb := window_bound_refines sender.next_psn sender.snd_una sender.window_bytes
    cases hwbv : HpccSpec.windowBound sender.next_psn.val sender.snd_una.val sender.window_bytes.val with
    | true =>
      rw [hwbv] at hwb
      refine ⟨.Blocked, ?_, ?_, Or.inr rfl⟩
      · simp only [scalar.hpcc.armed_status, hdone, ↓reduceIte, hwb, bind_ok]
      · simp only [armedReadySpec, hwbv]; constructor <;> intro h <;> [cases h; simp at h]
    | false =>
      rw [hwbv] at hwb
      obtain ⟨ow, how, howv⟩ := packet_wire_bytes_refines sender sender.next_psn
      cases ow with
      | none =>
        simp only [Option.map_none] at howv
        have hgt : ¬(HpccSpec.packetPayloadBytes sender.pacer.mtu_bytes.val sender.pacer.total_bytes.val sender.next_psn.val +
            sender.int_wire_bytes.val ≤ HpccSpec.maxU64) := by
          intro hle; simp [hle] at howv
        refine ⟨.Blocked, ?_, ?_, Or.inr rfl⟩
        · simp only [scalar.hpcc.armed_status, hdone, Bool.false_eq_true, ↓reduceIte, hwb, how, bind_ok]
        · simp only [armedReadySpec]; constructor <;> intro h <;> [cases h; exact False.elim (hgt h.2.2.1)]
      | some w =>
        simp only [Option.map_some] at howv
        have hw_cond : HpccSpec.packetPayloadBytes sender.pacer.mtu_bytes.val sender.pacer.total_bytes.val sender.next_psn.val +
            sender.int_wire_bytes.val ≤ HpccSpec.maxU64 := by
          by_contra hc; simp [hc] at howv
        have hwv : w.val = HpccSpec.packetPayloadBytes sender.pacer.mtu_bytes.val sender.pacer.total_bytes.val sender.next_psn.val +
            sender.int_wire_bytes.val := by
          simp [hw_cond] at howv; exact howv
        have hf1 : (core.convert.num.FromU128U64.from sender.current_rate_bps).val = sender.current_rate_bps.val :=
          core.convert.num.FromU128U64.from_val_eq _
        have hf2 : (core.convert.num.FromU128U64.from sender.pacer.pacing_interval_ns).val =
            sender.pacer.pacing_interval_ns.val :=
          core.convert.num.FromU128U64.from_val_eq _
        obtain ⟨tick, htick, htickv⟩ := u128_mul
          (core.convert.num.FromU128U64.from sender.current_rate_bps)
          (core.convert.num.FromU128U64.from sender.pacer.pacing_interval_ns)
          (by rw [hf1, hf2]; exact u64_mul_fits_u128 _ _)
        rw [hf1, hf2] at htickv
        have hadd := U128.checked_add_bv_spec sender.pacer.credit_quanta tick
        cases e : U128.checked_add sender.pacer.credit_quanta tick <;> rw [e] at hadd
        · simp only at hadd
          have hno : ¬(sender.pacer.credit_quanta.val + sender.current_rate_bps.val * sender.pacer.pacing_interval_ns.val ≤ U128.max) := by
            rw [← htickv]; omega
          refine ⟨.Blocked, ?_, ?_, Or.inr rfl⟩
          · simp only [scalar.hpcc.armed_status, hdone, Bool.false_eq_true, ↓reduceIte, hwb, how, lift, bind_ok,
              htick, e, core.option.Option.is_some_and]
          · simp only [armedReadySpec]; constructor <;> intro h <;> [cases h; exact False.elim (hno h.2.2.2.1)]
        · rename_i total_c
          obtain ⟨hle_c, htv, _⟩ := hadd
          rw [htickv] at hle_c htv
          obtain ⟨cost, hcost, hcostv⟩ := packet_cost_refines w
          have his : core.option.Option.is_some_and
              scalar.hpcc.armed_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool (some total_c) w =
              ok (decide (total_c ≥ cost)) := by
            simp only [core.option.Option.is_some_and,
              scalar.hpcc.armed_status.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool.call_once,
              hcost, bind_ok]
          by_cases hcov : total_c ≥ cost
          · have hcovv : HpccSpec.packetCreditCost w.val ≤ total_c.val := by
              rw [← hcostv]; exact (UScalar.le_equiv _ _).mp hcov
            have hdec : decide (total_c ≥ cost) = true := decide_eq_true hcov
            refine ⟨.Scheduled, ?_, ?_, Or.inl rfl⟩
            · simp only [scalar.hpcc.armed_status, hdone, Bool.false_eq_true, ↓reduceIte, hwb, how, lift, bind_ok,
                htick, e, his, hdec]
            · exact ⟨fun _ => ⟨hlt, hwbv, hw_cond, hle_c, by rw [← hwv, ← htv]; exact hcovv⟩,
                fun _ => rfl⟩
          · have hncovv : ¬(HpccSpec.packetCreditCost w.val ≤ total_c.val) := by
              rw [← hcostv]; exact (UScalar.le_equiv _ _).not.mp hcov
            have hdec : decide (total_c ≥ cost) = false := decide_eq_false hcov
            refine ⟨.Blocked, ?_, ?_, Or.inr rfl⟩
            · simp only [scalar.hpcc.armed_status, hdone, Bool.false_eq_true, ↓reduceIte, hwb, how, lift, bind_ok,
                htick, e, his, hdec]
            · simp only [armedReadySpec, ← hwv, ← htv]
              constructor <;> intro h <;> [cases h; exact False.elim (hncovv h.2.2.2.2)]

theorem settled_status_refines (sender : hpcc.HpccGenerator) (parked : image.GeneratorStatus) :
    ∃ st, scalar.hpcc.settled_status sender parked = ok st ∧
      (if sender.snd_una.val ≥ sender.pacer.total_bytes.val then st = .Finished
       else if sender.pacer_armed then (st = .Scheduled ↔ armedReadySpec sender) ∧ (st = .Scheduled ∨ st = .Blocked)
       else st = parked) := by
  unfold scalar.hpcc.settled_status
  by_cases hfin : sender.snd_una ≥ sender.pacer.total_bytes
  · have hfinv : sender.snd_una.val ≥ sender.pacer.total_bytes.val := (UScalar.le_equiv _ _).mp hfin
    exact ⟨.Finished, by simp [hfin], by simp [hfinv]⟩
  · have hfinv : ¬(sender.snd_una.val ≥ sender.pacer.total_bytes.val) := (UScalar.le_equiv _ _).not.mp hfin
    cases ha : sender.pacer_armed with
    | true =>
      obtain ⟨st, hst, hiff, hdisj⟩ := armed_status_refines sender
      exact ⟨st, by simp [hfin, hst], by simp only [hfinv, ↓reduceIte]; exact ⟨hiff, hdisj⟩⟩
    | false =>
      exact ⟨parked, by simp [hfin], by simp [hfinv]⟩

theorem settle_sender_refines (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (parked : image.GeneratorStatus) (hle : sender.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ g' st, scalar.hpcc.settle_sender g sender parked = ok g' ∧
      scalar.hpcc.settled_status sender parked = ok st ∧
      g'.next_emission.status = st ∧
      g'.feedback.outstanding_bytes.val = g.bytes_emitted.val - sender.snd_una.val ∧
      g'.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - sender.snd_una.val ∧
      g'.bytes_emitted = g.bytes_emitted ∧
      g'.packets_emitted = g.packets_emitted ∧
      g'.next_emission.departure_time_ns = g.next_emission.departure_time_ns ∧
      g'.next_emission.payload = g.next_emission.payload := by
  obtain ⟨st, hst, _⟩ := settled_status_refines sender parked
  obtain ⟨out, hout, houtv⟩ := u64_sub g.bytes_emitted sender.snd_una hle
  let g' : image.FlowGeneratorState := {
    g with
    next_emission := { g.next_emission with status := st },
    feedback := { g.feedback with outstanding_bytes := out, unacknowledged_bytes := out }
  }
  refine ⟨g', st, ?_, hst, rfl, houtv, houtv, rfl, rfl, rfl, rfl⟩
  simp only [scalar.hpcc.settle_sender, hst, hout, bind_ok, g']

/-! ### `restart_time_ns` and `restart_pacer` -/

theorem restart_time_ns_refines (sender : hpcc.HpccGenerator) (now_ns : U64)
    (hpos : 0 < sender.pacer.pacing_interval_ns.val) :
    ∃ o, scalar.hpcc.restart_time_ns sender now_ns = ok o ∧
      o.map (·.val) =
        if now_ns.val < sender.pacer.first_pacing_time_ns.val then
          some sender.pacer.first_pacing_time_ns.val
        else
          let ticks := (now_ns.val - sender.pacer.first_pacing_time_ns.val) /
            sender.pacer.pacing_interval_ns.val
          let t := sender.pacer.first_pacing_time_ns.val + (ticks + 1) * sender.pacer.pacing_interval_ns.val
          if ticks + 1 ≤ HpccSpec.maxU64 ∧
             (ticks + 1) * sender.pacer.pacing_interval_ns.val ≤ HpccSpec.maxU64 ∧
             t ≤ HpccSpec.maxU64 then some t else none := by
  unfold scalar.hpcc.restart_time_ns
  by_cases hlt : now_ns < sender.pacer.first_pacing_time_ns
  · have hltv : now_ns.val < sender.pacer.first_pacing_time_ns.val := (UScalar.lt_equiv _ _).mp hlt
    exact ⟨some sender.pacer.first_pacing_time_ns, by simp [hlt], by simp [hltv]⟩
  · have hge : sender.pacer.first_pacing_time_ns.val ≤ now_ns.val := by
      have := (UScalar.lt_equiv now_ns sender.pacer.first_pacing_time_ns).not.mp hlt; omega
    obtain ⟨diff, hdiff, hdiffv⟩ := u64_sub now_ns sender.pacer.first_pacing_time_ns hge
    obtain ⟨et, het, hetv⟩ := u64_div diff sender.pacer.pacing_interval_ns (by omega)
    rw [hdiffv] at hetv
    have hadd1 := U64.checked_add_bv_spec et 1#u64
    rw [show (1#u64).val = 1 from rfl] at hadd1
    cases e1 : U64.checked_add et 1#u64 <;> rw [e1] at hadd1
    · simp only at hadd1
      have hgt1 : ¬(et.val + 1 ≤ HpccSpec.maxU64) := by
        rw [U64.max_eq] at hadd1; simp only [HpccSpec.maxU64]; omega
      refine ⟨none, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, hdiff, het, lift, bind_ok, e1, core.option.Option.and_then]
      · simp only [Option.map_none, show ¬(now_ns.val < sender.pacer.first_pacing_time_ns.val) by omega,
          ↓reduceIte, ← hetv, hgt1, false_and]
    · rename_i ticks1
      obtain ⟨hle1, ht1v, _⟩ := hadd1
      have hle1' : et.val + 1 ≤ HpccSpec.maxU64 := by
        rw [U64.max_eq] at hle1; simp only [HpccSpec.maxU64]; omega
      have hmul := U64.checked_mul_bv_spec ticks1 sender.pacer.pacing_interval_ns
      cases e2 : U64.checked_mul ticks1 sender.pacer.pacing_interval_ns <;> rw [e2] at hmul
      · simp only at hmul
        have hgt2 : ¬((et.val + 1) * sender.pacer.pacing_interval_ns.val ≤ HpccSpec.maxU64) := by
          rw [U64.max_eq] at hmul; rw [← ht1v]; simp only [HpccSpec.maxU64]; omega
        refine ⟨none, ?_, ?_⟩
        · simp only [hlt, ↓reduceIte, hdiff, het, lift, bind_ok, e1, core.option.Option.and_then,
            scalar.hpcc.restart_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once, e2]
        · simp only [Option.map_none, show ¬(now_ns.val < sender.pacer.first_pacing_time_ns.val) by omega,
            ↓reduceIte, ← hetv, hle1', hgt2, false_and, and_false]
      · rename_i off
        obtain ⟨hle2, hoffv, _⟩ := hmul
        rw [ht1v] at hle2 hoffv
        have hle2' : (et.val + 1) * sender.pacer.pacing_interval_ns.val ≤ HpccSpec.maxU64 := by
          rw [U64.max_eq] at hle2; simp only [HpccSpec.maxU64]; omega
        have hadd2 := U64.checked_add_bv_spec sender.pacer.first_pacing_time_ns off
        cases e3 : U64.checked_add sender.pacer.first_pacing_time_ns off <;> rw [e3] at hadd2
        · simp only at hadd2
          have hgt3 : ¬(sender.pacer.first_pacing_time_ns.val + (et.val + 1) * sender.pacer.pacing_interval_ns.val ≤ HpccSpec.maxU64) := by
            rw [U64.max_eq] at hadd2; rw [← hoffv]; simp only [HpccSpec.maxU64]; omega
          refine ⟨none, ?_, ?_⟩
          · simp only [hlt, ↓reduceIte, hdiff, het, lift, bind_ok, e1, core.option.Option.and_then,
              scalar.hpcc.restart_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once, e2,
              scalar.hpcc.restart_time_ns.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once, e3]
          · simp only [Option.map_none, show ¬(now_ns.val < sender.pacer.first_pacing_time_ns.val) by omega,
              ↓reduceIte, ← hetv, hle1', hle2', hgt3, and_false]
        · rename_i t
          obtain ⟨hle3, htv, _⟩ := hadd2
          rw [hoffv] at hle3 htv
          have hle3' : sender.pacer.first_pacing_time_ns.val + (et.val + 1) * sender.pacer.pacing_interval_ns.val ≤ HpccSpec.maxU64 := by
            rw [U64.max_eq] at hle3; simp only [HpccSpec.maxU64]; omega
          refine ⟨some t, ?_, ?_⟩
          · simp only [hlt, ↓reduceIte, hdiff, het, lift, bind_ok, e1, core.option.Option.and_then,
              scalar.hpcc.restart_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once, e2,
              scalar.hpcc.restart_time_ns.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once, e3]
          · simp only [Option.map_some, show ¬(now_ns.val < sender.pacer.first_pacing_time_ns.val) by omega,
              ↓reduceIte, ← hetv, hle1', hle2', hle3', and_self, htv]

theorem u128_saturating_sub (x y : U128) : (core.num.U128.saturating_sub x y).val = x.val - y.val := by
  have := U128.le_max x
  simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat,
    Nat.zero_max]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U128_numBits_eq, UScalar.val] at *; omega)

/-- The credit of the wait for the window never overflows: it stays below the cost of a packet or
below the credit that the sender had. -/
theorem released_credit_refines (sender : hpcc.HpccGenerator) (waited_ns : U64) :
    ∃ c, scalar.hpcc.released_credit sender waited_ns = ok c ∧
      c.val =
        let wire := HpccSpec.packetPayloadBytes sender.pacer.mtu_bytes.val sender.pacer.total_bytes.val
          sender.next_psn.val + sender.int_wire_bytes.val
        if wire ≤ HpccSpec.maxU64 then
          sender.pacer.credit_quanta.val + min (sender.current_rate_bps.val * waited_ns.val)
            (HpccSpec.packetCreditCost wire - sender.current_rate_bps.val * sender.pacer.pacing_interval_ns.val -
              sender.pacer.credit_quanta.val)
        else sender.pacer.credit_quanta.val := by
  obtain ⟨o, wire, value⟩ := packet_wire_bytes_refines sender sender.next_psn
  unfold scalar.hpcc.released_credit
  simp only [wire, bind_ok]
  cases o with
  | none =>
    refine ⟨_, rfl, ?_⟩
    simp only [Option.map_none] at value ⊢
    split at value
    · cases value
    · rename_i large; exact (ite_eq_right large).symm
  | some w =>
    simp only [Option.map_some] at value ⊢
    split at value
    case isFalse => cases value
    rename_i small
    rw [ite_eq_left small, ← Option.some.inj value]
    have rate := core.convert.num.FromU128U64.from_val_eq sender.current_rate_bps
    have interval := core.convert.num.FromU128U64.from_val_eq sender.pacer.pacing_interval_ns
    have time := core.convert.num.FromU128U64.from_val_eq waited_ns
    obtain ⟨tick, ticks, tickv⟩ := u128_mul (core.convert.num.FromU128U64.from sender.current_rate_bps)
      (core.convert.num.FromU128U64.from sender.pacer.pacing_interval_ns)
      (by rw [rate, interval]; exact u64_mul_fits_u128 _ _)
    obtain ⟨wait, waits, waitv⟩ := u128_mul (core.convert.num.FromU128U64.from sender.current_rate_bps)
      (core.convert.num.FromU128U64.from waited_ns) (by rw [rate, time]; exact u64_mul_fits_u128 _ _)
    obtain ⟨cost, costs, costv⟩ := packet_cost_refines w
    rw [rate, interval] at tickv
    rw [rate, time] at waitv
    have top := U128.le_max cost
    have had := U128.le_max sender.pacer.credit_quanta
    obtain ⟨sum, sums, sumv⟩ := u128_add sender.pacer.credit_quanta
      (core.cmp.impls.OrdU128.min wait
        (core.num.U128.saturating_sub (core.num.U128.saturating_sub cost tick) sender.pacer.credit_quanta))
      (by rw [core.cmp.impls.OrdU128.min_val, u128_saturating_sub, u128_saturating_sub]
          exact (Nat.add_le_add_left (min_le_right _ _) _).trans (by rw [U128.max_eq]; omega))
    refine ⟨sum, ?_, ?_⟩
    · simp only [lift, bind_ok, ticks, costs, waits, sums]
    · rw [sumv, core.cmp.impls.OrdU128.min_val, u128_saturating_sub, u128_saturating_sub, costv, tickv, waitv]

theorem restart_pacer_refines (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (now_ns stop_time_ns : U64) (feedback : Bool)
    (hpos : 0 < sender.pacer.pacing_interval_ns.val) :
    ∃ res g' s', scalar.hpcc.restart_pacer g sender now_ns stop_time_ns feedback = ok (res, g', s') ∧
      -- Control state (window, rate, EWMA, stage, last_update_seq) is never altered by pacer restart:
      s'.window_bytes = sender.window_bytes ∧
      s'.reference_window_bytes = sender.reference_window_bytes ∧
      s'.current_rate_bps = sender.current_rate_bps ∧
      s'.last_update_seq = sender.last_update_seq ∧
      s'.smoothed_u_q32 = sender.smoothed_u_q32 ∧
      s'.inc_stage = sender.inc_stage ∧
      s'.next_psn = sender.next_psn ∧
      s'.snd_una = sender.snd_una ∧
      s'.rto_deadline_ns = sender.rto_deadline_ns ∧
      g'.bytes_emitted = g.bytes_emitted ∧
      (match res with
       | .Err e => e = .GeneratorTimeOverflow g.flow
       | .Ok (some t) => t.val ≤ stop_time_ns.val ∧ s'.pacer_armed = true ∧ s'.window_parked = false ∧
           g'.next_emission.departure_time_ns = t
       | .Ok none => True) := by
  unfold scalar.hpcc.restart_pacer
  by_cases ha : sender.pacer_armed
  · exact ⟨.Ok none, g, { sender with window_parked := false }, by simp [ha],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · by_cases hnp : sender.next_psn ≥ sender.pacer.total_bytes
    · exact ⟨.Ok none, g, { sender with window_parked := false }, by simp [ha, hnp],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    · by_cases hsu : sender.snd_una ≥ sender.pacer.total_bytes
      · exact ⟨.Ok none, g, { sender with window_parked := false }, by simp [ha, hnp, hsu],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      · cases feedback with
        | true =>
          by_cases hwp : sender.window_parked
          · have hwb := window_bound_refines sender.next_psn sender.snd_una sender.window_bytes
            cases hwbv : HpccSpec.windowBound sender.next_psn.val sender.snd_una.val sender.window_bytes.val with
            | true =>
              rw [hwbv] at hwb
              exact ⟨.Ok none, g, sender, by simp [ha, hnp, hsu, hwp, hwb],
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
            | false =>
              rw [hwbv] at hwb
              by_cases hnow : now_ns ≤ g.next_emission.departure_time_ns
              · by_cases hst : g.next_emission.departure_time_ns ≤ stop_time_ns
                · exact ⟨.Ok (some g.next_emission.departure_time_ns), g,
                    { sender with pacer_armed := true, window_parked := false },
                    by simp [ha, hnp, hsu, hwp, hwb, hnow, hst],
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (UScalar.le_equiv _ _).mp hst, rfl, rfl, rfl⟩
                · exact ⟨.Ok none,
                    { g with next_emission := { g.next_emission with status := .Stopped } },
                    { sender with window_parked := false },
                    by simp [ha, hnp, hsu, hwp, hwb, hnow, hst],
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
              · obtain ⟨wait, hwait, _⟩ := u64_sub now_ns g.next_emission.departure_time_ns (by
                  have := (UScalar.le_equiv now_ns g.next_emission.departure_time_ns).not.mp hnow; omega)
                obtain ⟨credit, hcredit, _⟩ := released_credit_refines { sender with window_parked := false } wait
                simp only [Bool.eq_false_iff.mpr ha] at hcredit
                by_cases hst : now_ns ≤ stop_time_ns
                · let s' : hpcc.HpccGenerator := {
                    sender with
                    pacer := { sender.pacer with first_pacing_time_ns := now_ns, credit_quanta := credit },
                    pacer_armed := true,
                    window_parked := false
                  }
                  exact ⟨.Ok (some now_ns),
                    { g with next_emission := { g.next_emission with departure_time_ns := now_ns } },
                    s', by simp [ha, hnp, hsu, hwp, hwb, hnow, hwait, hcredit, hst, s'],
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (UScalar.le_equiv _ _).mp hst, rfl, rfl, rfl⟩
                · let s' : hpcc.HpccGenerator := {
                    sender with
                    pacer := { sender.pacer with first_pacing_time_ns := now_ns, credit_quanta := credit },
                    window_parked := false
                  }
                  exact ⟨.Ok none,
                    { g with next_emission := { g.next_emission with status := .Stopped, departure_time_ns := now_ns } },
                    s', by simp [ha, hnp, hsu, hwp, hwb, hnow, hwait, hcredit, hst, s'],
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
          · obtain ⟨o, ho, _⟩ := restart_time_ns_refines sender now_ns hpos
            cases o with
            | none =>
              exact ⟨.Err (.GeneratorTimeOverflow g.flow), g, sender,
                by simp [ha, hnp, hsu, hwp, ho], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | some val =>
              by_cases hst : val ≤ stop_time_ns
              · have hstv : val.val ≤ stop_time_ns.val := (UScalar.le_equiv _ _).mp hst
                exact ⟨.Ok (some val),
                  { g with next_emission := { g.next_emission with departure_time_ns := val } },
                  { sender with pacer_armed := true },
                  by simp [ha, hnp, hsu, hwp, ho, hstv],
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hstv, rfl,
                  by simpa using hwp, rfl⟩
              · have hstv : stop_time_ns.val < val.val := by
                  have := (UScalar.le_equiv val stop_time_ns).not.mp hst; omega
                exact ⟨.Ok none,
                  { g with next_emission := { g.next_emission with status := .Stopped, departure_time_ns := val } },
                  sender, by simp [ha, hnp, hsu, hwp, ho, hstv],
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
        | false =>
          let s_cleared : hpcc.HpccGenerator := { sender with pacer_armed := false, window_parked := false }
          obtain ⟨o, ho, _⟩ := restart_time_ns_refines s_cleared now_ns hpos
          cases o with
          | none =>
            exact ⟨.Err (.GeneratorTimeOverflow g.flow), g, { sender with window_parked := false },
              by simp [ha, hnp, hsu, ho, s_cleared], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some val =>
            by_cases hst : val ≤ stop_time_ns
            · have hstv : val.val ≤ stop_time_ns.val := (UScalar.le_equiv _ _).mp hst
              exact ⟨.Ok (some val),
                { g with next_emission := { g.next_emission with departure_time_ns := val } },
                { sender with pacer_armed := true, window_parked := false },
                by simp [ha, hnp, hsu, ho, hstv, s_cleared],
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hstv, rfl, rfl, rfl⟩
            · have hstv : stop_time_ns.val < val.val := by
                have := (UScalar.le_equiv val stop_time_ns).not.mp hst; omega
              exact ⟨.Ok none,
                { g with next_emission := { g.next_emission with status := .Stopped, departure_time_ns := val } },
                { sender with window_parked := false },
                by simp [ha, hnp, hsu, ho, hstv, s_cleared],
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

/-! ### `data_packet` and `receive_data` -/

theorem data_packet_refines (flow : event.FlowId) (now : U64) (emission : roce.RoceEmission)
    (wire_bytes : U64) :
    ∃ r, scalar.hpcc.data_packet flow now emission wire_bytes = ok r ∧
      if _h : emission.bytes.val ≤ HpccSpec.maxU32 then
        ∃ pkt, r = .Ok pkt ∧
          pkt.id = emission.payload ∧ pkt.flow = flow ∧
          pkt.size_bytes = wire_bytes ∧ pkt.ecn_marked = false ∧
          ∃ hdr, pkt.kind = .HpccData hdr ∧
            hdr.psn = emission.psn ∧ hdr.sent_time_ns = now ∧
            hdr.payload_bytes.val = emission.bytes.val ∧
            hdr.retransmission = emission.retransmission
      else
        r = .Err (.InconsistentRocePacket flow emission.payload) := by
  have hmax32 : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = HpccSpec.maxU32 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; decide
  unfold scalar.hpcc.data_packet
  by_cases hbig : emission.bytes > core.convert.num.FromU64U32.from core.num.U32.MAX
  · have hgt : ¬(emission.bytes.val ≤ HpccSpec.maxU32) := by
      have := (UScalar.lt_equiv _ _).mp hbig; rw [hmax32] at this; omega
    exact ⟨.Err (.InconsistentRocePacket flow emission.payload),
      by simp only [lift, bind_ok, hbig, ↓reduceIte], by simp only [hgt, ↓reduceDIte]⟩
  · have hle : emission.bytes.val ≤ HpccSpec.maxU32 := by
      have := (UScalar.lt_equiv _ _).not.mp hbig; rw [hmax32] at this; omega
    have hcast : (UScalar.cast .U32 emission.bytes).val = emission.bytes.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt]
      simp only [HpccSpec.maxU32] at hle; omega
    let pkt : image.PacketDescriptor := {
      id := emission.payload,
      flow,
      size_bytes := wire_bytes,
      ecn_marked := false,
      kind := .HpccData {
        psn := emission.psn,
        sent_time_ns := now,
        payload_bytes := UScalar.cast .U32 emission.bytes,
        retransmission := emission.retransmission
      }
    }
    refine ⟨.Ok pkt, by simp only [lift, bind_ok, hbig, ↓reduceIte, pkt], ?_⟩
    simp only [hle, ↓reduceDIte]
    exact ⟨pkt, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, hcast, rfl⟩

/-- `receive_data` validates payload bounds against `header.payload_bytes` (not wire size),
advances `expected_psn` by `header.payload_bytes`, and echoes `sent_time_ns`, `payload_bytes`,
and `ce_echo` into `HpccAck` / `HpccNack` with `size_bytes = receiver.ack_size_bytes`. -/
theorem receive_data_in_order_refines
    (node count : U64) (receiver : image.RoceReceiverState)
    (packet : image.PacketDescriptor) (header : hpcc.HpccDataHeader)
    (now received next sourced : U64) (idle pending : Bool)
    (hpos : 0 < header.payload_bytes.val)
    (hwire : header.payload_bytes.val ≤ packet.size_bytes.val)
    (hin : header.psn = receiver.expected_psn)
    (hbound : header.psn.val + header.payload_bytes.val ≤ receiver.total_bytes.val)
    (hkind : packet.kind = .HpccData header)
    (hpkt_room : receiver.packets_since_ack.val < U64.max)
    (hrec_room : received.val < U64.max)
    (halloc_ok : ∃ pid n1 s1, scalar.hpcc.allocate node count next sourced = ok (.Ok pid, n1, s1)) :
    ∃ step rec' r1 n1 s1 p1,
      scalar.hpcc.receive_data node count receiver packet header now received next sourced idle pending =
        ok (.Ok step, rec', r1, n1, s1, p1) ∧
      rec'.expected_psn.val = receiver.expected_psn.val + header.payload_bytes.val ∧
      step.advance.val = header.payload_bytes.val ∧
      r1.val = received.val + 1 ∧
      (∀ fb, step.feedback = some fb →
        fb.size_bytes = receiver.ack_size_bytes ∧
        fb.ecn_marked = false ∧
        fb.kind = .HpccAck {
          acknowledgment := rec'.expected_psn,
          echoed_sent_time_ns := header.sent_time_ns,
          acknowledged_bytes := header.payload_bytes,
          ce_echo := packet.ecn_marked
        }) := by
  let pb : U64 := core.convert.num.FromU64U32.from header.payload_bytes
  have hpbv : pb.val = header.payload_bytes.val := core.convert.num.FromU64U32.from_val_eq _
  have hpb0 : pb ≠ 0#u64 := fun h => by
    have : pb.val = 0 := by rw [h]; rfl
    omega
  have hlt_w : ¬(packet.size_bytes < pb) := fun h => by
    have := (UScalar.lt_equiv _ _).mp h; omega
  have htot_max : receiver.total_bytes.val ≤ U64.max := by
    rw [U64.max_eq]; exact U64.le_max _
  have hadd_p := U64.checked_add_bv_spec header.psn pb
  cases eadd : U64.checked_add header.psn pb with
  | none =>
    rw [eadd] at hadd_p; simp only at hadd_p; omega
  | some psn_end =>
    rw [eadd] at hadd_p
    obtain ⟨_, hpsn_endv, _⟩ := hadd_p
    have hnot_gt : ¬(psn_end > receiver.total_bytes) := fun h => by
      have := (UScalar.lt_equiv _ _).mp h; omega
    obtain ⟨exp1, hexp1, hexp1v⟩ := u64_add receiver.expected_psn pb (by
      rw [← hin]; omega)
    obtain ⟨psa1, hpsa1, hpsa1v⟩ := u64_add receiver.packets_since_ack 1#u64 (by
      rw [show (1#u64).val = 1 from rfl]; omega)
    obtain ⟨adv, hadv, hadvv⟩ := u64_sub exp1 receiver.expected_psn (by omega)
    have hrec_add := U64.checked_add_bv_spec received 1#u64
    cases erec : U64.checked_add received 1#u64 with
    | none =>
      rw [erec] at hrec_add; simp only [show (1#u64).val = 1 from rfl] at hrec_add; omega
    | some rec1 =>
      rw [erec] at hrec_add
      obtain ⟨_, hrec1v, _⟩ := hrec_add
      rw [show (1#u64).val = 1 from rfl] at hrec1v
      have hroce : ∃ act rec',
          roce.receive receiver header.psn pb now = ok (act, rec') ∧
          rec'.expected_psn = exp1 ∧ rec'.ack_size_bytes = receiver.ack_size_bytes ∧
          (act = .Ack ∨ act = .None) := by
        unfold roce.receive
        simp only [hin, ↓reduceIte, hexp1, hpsa1, bind_ok]
        by_cases h1 : psa1 ≥ receiver.ack_every_packets
        · exact ⟨.Ack, { receiver with expected_psn := exp1, packets_since_ack := 0#u64 },
            by simp [h1, roce.RoceReceiverAction.sends_feedback], rfl, rfl, Or.inl rfl⟩
        · by_cases h2 : exp1 = receiver.total_bytes
          · exact ⟨.Ack, { receiver with expected_psn := exp1, packets_since_ack := 0#u64 },
              by simp [h1, h2, roce.RoceReceiverAction.sends_feedback], rfl, rfl, Or.inl rfl⟩
          · exact ⟨.None, { receiver with expected_psn := exp1, packets_since_ack := psa1 },
              by simp [h1, h2, roce.RoceReceiverAction.sends_feedback], rfl, rfl, Or.inr rfl⟩
      obtain ⟨act, rec', hroce_eq, hexp_eq, hack_sz, hact_cases⟩ := hroce
      have hec : image.PacketDescriptor.ecn_codepoint packet =
          ok (if packet.ecn_marked then image.EcnCodepoint.Ce else image.EcnCodepoint.Ect0) := by
        cases hmk : packet.ecn_marked <;>
          simp [image.PacketDescriptor.ecn_codepoint, hkind, image.PacketKind.is_data, hmk]
      have hce_eq : image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq
          (if packet.ecn_marked then image.EcnCodepoint.Ce else image.EcnCodepoint.Ect0)
          image.EcnCodepoint.Ce = ok packet.ecn_marked := by
        cases hmk : packet.ecn_marked
        · simp [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq]; decide
        · simp [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq]
      rcases hact_cases with rfl | rfl
      · obtain ⟨pid, n1, s1, halloc⟩ := halloc_ok
        let ready := if idle then !pending else false
        let p1 := if ready then true else pending
        have hnot_nack : roce.RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq .Ack .Nack = ok false := by
          simp [roce.RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq]; decide
        let fb : image.PacketDescriptor := {
          packet with
          id := pid,
          size_bytes := rec'.ack_size_bytes,
          ecn_marked := false,
          kind := .HpccAck {
            acknowledgment := rec'.expected_psn,
            echoed_sent_time_ns := header.sent_time_ns,
            acknowledged_bytes := header.payload_bytes,
            ce_echo := packet.ecn_marked
          }
        }
        refine ⟨{ advance := adv, feedback := some fb, ready }, rec', rec1, n1, s1, p1, ?_, ?_, ?_, hrec1v, ?_⟩
        · unfold scalar.hpcc.receive_data
          have hpb_eq : core.convert.num.FromU64U32.from header.payload_bytes = pb := rfl
          rw [hpb_eq]
          simp only [lift, bind_ok, hpb0, hlt_w, eadd, core.option.Option.is_none_or,
            scalar.hpcc.receive_data.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
            hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte, hroce_eq, erec,
            core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
          cases idle <;> cases pending <;>
            simp [hexp_eq, hadv, roce.RoceReceiverAction.sends_feedback, halloc, hec, hce_eq,
              hnot_nack, fb, ready, p1]
        · rw [hexp_eq, hexp1v, hpbv]
        · dsimp only; omega
        · intro fb' hfb; cases hfb; exact ⟨hack_sz, rfl, rfl⟩
      · refine ⟨{ advance := adv, feedback := none, ready := false }, rec', rec1, next, sourced, pending,
          ?_, ?_, ?_, hrec1v, fun _ h => by cases h⟩
        · unfold scalar.hpcc.receive_data
          have hpb_eq : core.convert.num.FromU64U32.from header.payload_bytes = pb := rfl
          rw [hpb_eq]
          simp only [lift, bind_ok, hpb0, hlt_w, eadd, core.option.Option.is_none_or,
            scalar.hpcc.receive_data.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
            hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte, hroce_eq, erec,
            core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
          simp [hexp_eq, hadv, roce.RoceReceiverAction.sends_feedback]
        · rw [hexp_eq, hexp1v, hpbv]
        · dsimp only; omega

/-! ### `feedback_control`, `feedback`, `live_timeout`, and `timeout` -/

/-- Completed pairs (`snd_una_before ≥ total` or `snd_una ≥ total`) ignore feedback completely.
Live pairs reconstruct per-hop samples and apply `HpccSpec.onAck` via `on_ack_refines`. -/
theorem feedback_control_refines
    (hpcc_gen : hpcc.HpccGenerator) (history : alloc.vec.Vec hpcc.HpccHistoryEntry)
    (switch_links : Slice (event.LinkId × U64)) (hops : Slice hpcc.HpccIntHop)
    (packet : image.PacketDescriptor) (acknowledgment snd_una_before : U64)
    (hvalid : HpccSpec.validConfig (cfgOf hpcc_gen.config) = true) :
    ∃ r gen' hist',
      scalar.hpcc.feedback_control hpcc_gen history switch_links hops packet acknowledgment snd_una_before =
        ok (r, gen', hist') ∧
      if snd_una_before.val ≥ hpcc_gen.pacer.total_bytes.val ∨
         hpcc_gen.snd_una.val ≥ hpcc_gen.pacer.total_bytes.val then
        r = .Ok () ∧ gen' = hpcc_gen ∧ hist' = history
      else
        match HpccSpec.reconstructSamples
            (switch_links.val.map fun p => (p.1.val, p.2.val))
            (hops.val.map hopOf) with
        | none => r = .Err (.InconsistentRocePacket packet.flow packet.id)
        | some samples =>
          match HpccSpec.onAck (cfgOf hpcc_gen.config)
              (stateOf { window_bytes := hpcc_gen.window_bytes,
                         reference_window_bytes := hpcc_gen.reference_window_bytes,
                         current_rate_bps := hpcc_gen.current_rate_bps,
                         last_update_seq := hpcc_gen.last_update_seq,
                         smoothed_u_q32 := hpcc_gen.smoothed_u_q32,
                         inc_stage := hpcc_gen.inc_stage } history.val)
              acknowledgment.val hpcc_gen.next_psn.val samples with
          | none => r = .Err (.InconsistentRocePacket packet.flow packet.id)
          | some s' =>
            r = .Ok () ∧
            stateOf { window_bytes := gen'.window_bytes,
                      reference_window_bytes := gen'.reference_window_bytes,
                      current_rate_bps := gen'.current_rate_bps,
                      last_update_seq := gen'.last_update_seq,
                      smoothed_u_q32 := gen'.smoothed_u_q32,
                      inc_stage := gen'.inc_stage } hist'.val = s' ∧
            gen'.pacer = hpcc_gen.pacer ∧ gen'.config = hpcc_gen.config ∧
            gen'.next_psn = hpcc_gen.next_psn ∧ gen'.snd_una = hpcc_gen.snd_una := by
  unfold scalar.hpcc.feedback_control
  by_cases h1 : snd_una_before ≥ hpcc_gen.pacer.total_bytes
  · have h1v : snd_una_before.val ≥ hpcc_gen.pacer.total_bytes.val := (UScalar.le_equiv _ _).mp h1
    exact ⟨.Ok (), hpcc_gen, history, by simp [h1], by simp [h1v]⟩
  · by_cases h2 : hpcc_gen.snd_una ≥ hpcc_gen.pacer.total_bytes
    · have h2v : hpcc_gen.snd_una.val ≥ hpcc_gen.pacer.total_bytes.val := (UScalar.le_equiv _ _).mp h2
      exact ⟨.Ok (), hpcc_gen, history, by simp [h1, h2], by simp [h2v]⟩
    · have hlive : ¬(snd_una_before.val ≥ hpcc_gen.pacer.total_bytes.val ∨
          hpcc_gen.snd_una.val ≥ hpcc_gen.pacer.total_bytes.val) := by
        have ha := (UScalar.le_equiv hpcc_gen.pacer.total_bytes snd_una_before).not.mp h1
        have hb := (UScalar.le_equiv hpcc_gen.pacer.total_bytes hpcc_gen.snd_una).not.mp h2
        omega
      obtain ⟨os, hos, hosv⟩ := reconstruct_samples_refines switch_links hops
      cases os with
      | none =>
        simp only [Option.map_none] at hosv
        refine ⟨.Err (.InconsistentRocePacket packet.flow packet.id), hpcc_gen, history, ?_, ?_⟩
        · simp [h1, h2, hos]
        · simp [hlive, ← hosv]
      | some samples_vec =>
        simp only [Option.map_some] at hosv
        let st0 : hpcc.HpccControlState := {
          window_bytes := hpcc_gen.window_bytes,
          reference_window_bytes := hpcc_gen.reference_window_bytes,
          current_rate_bps := hpcc_gen.current_rate_bps,
          last_update_seq := hpcc_gen.last_update_seq,
          smoothed_u_q32 := hpcc_gen.smoothed_u_q32,
          inc_stage := hpcc_gen.inc_stage
        }
        obtain ⟨ost, hist1, hon, honv⟩ := on_ack_refines hpcc_gen.config st0 history
          acknowledgment hpcc_gen.next_psn (alloc.vec.Vec.deref samples_vec) hvalid
        have hderef : (alloc.vec.Vec.deref samples_vec).val = samples_vec.val := by
          simp [alloc.vec.Vec.deref]
        rw [hderef] at honv
        cases ost with
        | none =>
          simp only [Option.map_none] at honv
          refine ⟨.Err (.InconsistentRocePacket packet.flow packet.id), hpcc_gen, hist1, ?_, ?_⟩
          · simp [h1, h2, hos, hpcc.HpccGenerator.control_state, hon, st0]
          · simp only [hlive, ↓reduceIte, ← hosv]
            change match HpccSpec.onAck (cfgOf hpcc_gen.config) (stateOf st0 history.val)
              acknowledgment.val hpcc_gen.next_psn.val (samples_vec.val.map sampleOf) with
              | none => _ | some _ => _
            rw [← honv]
            trivial
        | some st1 =>
          simp only [Option.map_some] at honv
          let gen1 : hpcc.HpccGenerator := {
            hpcc_gen with
            window_bytes := st1.window_bytes,
            reference_window_bytes := st1.reference_window_bytes,
            current_rate_bps := st1.current_rate_bps,
            last_update_seq := st1.last_update_seq,
            smoothed_u_q32 := st1.smoothed_u_q32,
            inc_stage := st1.inc_stage
          }
          refine ⟨.Ok (), gen1, hist1, ?_, ?_⟩
          · simp [h1, h2, hos, hpcc.HpccGenerator.control_state, hon,
              hpcc.HpccGenerator.apply_control_state, st0, gen1]
          · simp only [hlive, ↓reduceIte, ← hosv]
            change match HpccSpec.onAck (cfgOf hpcc_gen.config) (stateOf st0 history.val)
              acknowledgment.val hpcc_gen.next_psn.val (samples_vec.val.map sampleOf) with
              | none => _ | some s' => _
            rw [← honv]
            exact ⟨trivial, rfl, rfl, rfl, rfl, rfl⟩

theorem live_timeout_refines (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (parent : event.Event) :
    scalar.hpcc.live_timeout g sender parent =
      ok (decide (sender.rto_ns.val ≠ 0 ∧ sender.snd_una.val < g.bytes_emitted.val ∧
        sender.rto_deadline_ns = parent.key.time_ns ∧
        sender.pacing_timer_payload = parent.payload)) := by
  unfold scalar.hpcc.live_timeout
  by_cases h1 : sender.rto_ns = 0#u64
  · have h1v : sender.rto_ns.val = 0 := by rw [h1]; rfl
    have h1b : (sender.rto_ns != 0#u64) = false := by simp [h1]
    simp [h1b, h1v]
  · have h1v : sender.rto_ns.val ≠ 0 := fun hz => h1 ((UScalar.eq_equiv _ _).mpr hz)
    have h1b : (sender.rto_ns != 0#u64) = true := by simp [h1]
    by_cases h2 : sender.snd_una < g.bytes_emitted
    · have h2v := (UScalar.lt_equiv _ _).mp h2
      by_cases h3 : sender.rto_deadline_ns = parent.key.time_ns
      · simp [h1b, h2, h3, h1v, h2v, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
      · simp [h1b, h2, h3]
    · have h2v : ¬(sender.snd_una.val < g.bytes_emitted.val) := (UScalar.lt_equiv _ _).not.mp h2
      simp [h1b, h2, h2v]

/-- RTO timeout rewinds `next_psn := snd_una` and arms the next deadline without cutting
`window_bytes`, `reference_window_bytes`, `current_rate_bps`, `smoothed_u_q32`, or `inc_stage`. -/
theorem timeout_refines (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (flow : event.FlowId) (now stop : U64)
    (hpos : 0 < sender.pacer.pacing_interval_ns.val)
    (hle : sender.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ r g' s', scalar.hpcc.timeout g sender flow now stop = ok (r, g', s') ∧
      s'.next_psn = sender.snd_una ∧
      s'.window_bytes = sender.window_bytes ∧
      s'.reference_window_bytes = sender.reference_window_bytes ∧
      s'.current_rate_bps = sender.current_rate_bps ∧
      s'.smoothed_u_q32 = sender.smoothed_u_q32 ∧
      s'.inc_stage = sender.inc_stage ∧
      s'.last_update_seq = sender.last_update_seq ∧
      (match r with
       | .Err e => e = .GeneratorTimeOverflow flow ∨ e = .GeneratorTimeOverflow g.flow
       | .Ok (deadline, _) => deadline.val = now.val + sender.rto_ns.val ∧
           s'.rto_deadline_ns = deadline ∧ g'.kind = .Hpcc s') := by
  have hadd := U64.checked_add_bv_spec now sender.rto_ns
  unfold scalar.hpcc.timeout
  cases e : U64.checked_add now sender.rto_ns with
  | none =>
    exact ⟨.Err (.GeneratorTimeOverflow flow), g, { sender with next_psn := sender.snd_una },
      by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | some deadline =>
    rw [e] at hadd
    obtain ⟨_, hdv, _⟩ := hadd
    let s0 : hpcc.HpccGenerator := { sender with next_psn := sender.snd_una, rto_deadline_ns := deadline }
    obtain ⟨rp, g1, s1, hrp, hw, hwc, hrate, hseq, hu, hst, hnp, hsu, hdl_s1, hbe_g1, hspec⟩ :=
      restart_pacer_refines g s0 now stop false hpos
    cases rp with
    | Err err =>
      exact ⟨.Err err, g1, s1, by simp [s0, hrp], hnp, hw, hwc, hrate, hu, hst, hseq, Or.inr hspec⟩
    | Ok tick_ns =>
      obtain ⟨g2, st, hsettle, _⟩ := settle_sender_refines g1 s1 g1.next_emission.status (by rw [hbe_g1, hsu]; exact hle)
      exact ⟨.Ok (deadline, tick_ns), { g2 with kind := .Hpcc s1 }, s1,
        by simp [s0, hrp, hsettle], hnp, hw, hwc, hrate, hu, hst, hseq, hdv, hdl_s1, rfl⟩

/-! ### `pace_reschedule` and `pace` window-parking / control-state preservation -/

theorem pace_window_park_refines (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (next sourced node count : U64) (parent : event.Event) (flow : event.FlowId) (stop : U64)
    (hlt : sender.next_psn.val < sender.pacer.total_bytes.val)
    (hbound : HpccSpec.windowBound sender.next_psn.val sender.snd_una.val sender.window_bytes.val = true)
    (hle : sender.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ (g' : image.FlowGeneratorState), scalar.hpcc.pace g sender next sourced node count parent flow stop =
        ok (.Ok { emission := none, tick_ns := none, timer_ns := none },
            { g' with kind := .Hpcc { sender with window_parked := true } },
            { sender with window_parked := true }, next, sourced) ∧
      g'.bytes_emitted = g.bytes_emitted := by
  have hlt_u : sender.next_psn < sender.pacer.total_bytes := (UScalar.lt_equiv _ _).mpr hlt
  have hwb := window_bound_refines sender.next_psn sender.snd_una sender.window_bytes
  rw [hbound] at hwb
  obtain ⟨g', st, hsettle, _, _, _, _, hbe, _⟩ :=
    settle_sender_refines g { sender with window_parked := true } .Blocked hle
  refine ⟨g', ?_, hbe⟩
  simp only [scalar.hpcc.pace, hlt_u, ↓reduceIte, hwb, hsettle, bind_ok]

/-! ### `switch_int_drop` and `switch_int_dequeue` -/

theorem switch_int_drop_refines (int : hpcc.SwitchIntState) (packet : image.PacketDescriptor)
    (is_first_switch_hop : Bool)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) int.live_int.val) :
    ∃ r int', scalar.hpcc.switch_int_drop int packet is_first_switch_hop = ok (r, int') ∧
      StrictlySortedBy (fun x => x.payload.val) int'.live_int.val ∧
      int'.tx_bytes = int.tx_bytes ∧ int'.stamps = int.stamps ∧
      match packet.kind with
      | .HpccData _ =>
        if is_first_switch_hop then r = .Ok () ∧ int' = int
        else
          (∃ e ∈ int.live_int.val, e.payload = packet.id) ∧ r = .Ok () ∧
            int'.live_int.val.length + 1 = int.live_int.val.length ∨
          (∀ e ∈ int.live_int.val, e.payload ≠ packet.id) ∧
            r = .Err (.InconsistentRocePacket packet.flow packet.id) ∧ int' = int
      | .HpccAck _ | .HpccNack _ =>
        (∃ e ∈ int.live_int.val, e.payload = packet.id) ∧ r = .Ok () ∧
          int'.live_int.val.length + 1 = int.live_int.val.length ∨
        (∀ e ∈ int.live_int.val, e.payload ≠ packet.id) ∧
          r = .Err (.InconsistentRocePacket packet.flow packet.id) ∧ int' = int
      | _ => r = .Ok () ∧ int' = int := by
  have hrem_case :
      ∃ (r : core.result.Result Unit scalar.ExecutionError) (int' : hpcc.SwitchIntState),
        (do
          let (o, v) ← hpcc.live_int_remove int.live_int packet.id
          if core.option.Option.is_none o then
            ok (core.result.Result.Err (.InconsistentRocePacket packet.flow packet.id), { int with live_int := v })
          else ok (core.result.Result.Ok (), { int with live_int := v })) = ok (r, int') ∧
        StrictlySortedBy (fun x => x.payload.val) int'.live_int.val ∧
        int'.tx_bytes = int.tx_bytes ∧ int'.stamps = int.stamps ∧
        ((∃ e ∈ int.live_int.val, e.payload = packet.id) ∧ r = core.result.Result.Ok () ∧
           int'.live_int.val.length + 1 = int.live_int.val.length ∨
         (∀ e ∈ int.live_int.val, e.payload ≠ packet.id) ∧
           r = core.result.Result.Err (.InconsistentRocePacket packet.flow packet.id) ∧ int' = int) := by
    obtain ⟨rem, v, hrem, hspec⟩ := live_int_remove_spec int.live_int packet.id hsorted
    cases rem with
    | none =>
      obtain ⟨rfl, hnot⟩ := hspec
      exact ⟨.Err (.InconsistentRocePacket packet.flow packet.id), int,
        by simp [hrem, core.option.Option.is_none], hsorted, rfl, rfl, Or.inr ⟨hnot, rfl, rfl⟩⟩
    | some x =>
      obtain ⟨p, hp, rfl, hpid, hv, hvs⟩ := hspec
      have hlen : v.val.length + 1 = int.live_int.val.length := by
        rw [hv, List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
      exact ⟨.Ok (), { int with live_int := v }, by simp [hrem, core.option.Option.is_none],
        hvs, rfl, rfl, Or.inl ⟨⟨_, List.getElem_mem hp, hpid⟩, rfl, hlen⟩⟩
  cases hk : packet.kind with
  | HpccData _ =>
    cases is_first_switch_hop with
    | true => exact ⟨.Ok (), int, by simp [scalar.hpcc.switch_int_drop, hk], hsorted, rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨r, int', hrun, hs, htx, hst, hcase⟩ := hrem_case
      exact ⟨r, int', by simp only [scalar.hpcc.switch_int_drop, hk, Bool.false_eq_true, ↓reduceIte]; exact hrun,
        hs, htx, hst, hcase⟩
  | HpccAck _ =>
    obtain ⟨r, int', hrun, hs, htx, hst, hcase⟩ := hrem_case
    exact ⟨r, int', by simp only [scalar.hpcc.switch_int_drop, hk]; exact hrun, hs, htx, hst, hcase⟩
  | HpccNack _ =>
    obtain ⟨r, int', hrun, hs, htx, hst, hcase⟩ := hrem_case
    exact ⟨r, int', by simp only [scalar.hpcc.switch_int_drop, hk]; exact hrun, hs, htx, hst, hcase⟩
  | _ =>
    exact ⟨.Ok (), int, by simp [scalar.hpcc.switch_int_drop, hk], hsorted, rfl, rfl, rfl, rfl⟩

/-- Switch egress dequeue on an `HpccData` packet stamps `(waiting_after_dequeue, now_ns, tx_bytes_before)`
matching `HpccSpec.stampDequeue` and advances `tx_bytes` by `packet.size_bytes`. -/
theorem switch_int_dequeue_data_refines
    (node : event.NodeId) (int : hpcc.SwitchIntState) (packet : image.PacketDescriptor)
    (hdr : hpcc.HpccDataHeader) (waiting now_ns : U64) (is_first_switch_hop : Bool)
    (hk : packet.kind = .HpccData hdr)
    (hstamps : int.stamps = true)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) int.live_int.val)
    (hroom : ∀ e ∈ int.live_int.val, e.hops.val.length < Usize.max) :
    ∃ r int', scalar.hpcc.switch_int_dequeue node int packet waiting now_ns is_first_switch_hop =
        ok (r, int') ∧
      StrictlySortedBy (fun x => x.payload.val) int'.live_int.val ∧
      if is_first_switch_hop then
        match HpccSpec.stampDequeue true true waiting.val now_ns.val int.tx_bytes.val packet.size_bytes.val [] with
        | none => r = .Err (.CounterOverflow node)
        | some (nextTx, hopsSpec) =>
          ∃ rec_, r = .Ok (some rec_) ∧ rec_.payload = packet.id ∧
            rec_.hops.val.map hopOf = hopsSpec ∧ int'.tx_bytes.val = nextTx ∧
            int'.live_int = int.live_int
      else
        match int.live_int.val.find? (fun e => e.payload == packet.id) with
        | none => r = .Err (.InconsistentRocePacket packet.flow packet.id)
        | some prevRec =>
          match HpccSpec.stampDequeue true true waiting.val now_ns.val int.tx_bytes.val packet.size_bytes.val
              (prevRec.hops.val.map hopOf) with
          | none => r = .Err (.CounterOverflow node)
          | some (nextTx, hopsSpec) =>
            ∃ rec_, r = .Ok (some rec_) ∧ rec_.payload = packet.id ∧
              rec_.hops.val.map hopOf = hopsSpec ∧ int'.tx_bytes.val = nextTx := by
  cases is_first_switch_hop with
  | true =>
    let emptyHops := alloc.vec.Vec.with_capacity hpcc.HpccIntHop 1#usize
    have h0_lt : emptyHops.val.length < Usize.max := by
      rw [vec_with_capacity_val]; simp only [List.length_nil]
      cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]
    obtain ⟨o, hops1, hst, hstv⟩ := stamp_dequeue_refines true true waiting now_ns int.tx_bytes
      packet.size_bytes emptyHops (fun _ _ => h0_lt)
    have hemp : emptyHops.val.map hopOf = [] := by
      dsimp only [emptyHops]; rw [vec_with_capacity_val, List.map_nil]
    cases o with
    | none =>
      refine ⟨.Err (.CounterOverflow node), int, ?_, hsorted, ?_⟩
      · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps,
          show alloc.vec.Vec.with_capacity hpcc.HpccIntHop 1#usize = emptyHops from rfl, hst]
      · simp only [hemp] at hstv
        simp [hstv.1]
    | some nextTx =>
      refine ⟨.Ok (some { payload := packet.id, hops := hops1 }), { int with tx_bytes := nextTx },
        ?_, hsorted, ?_⟩
      · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps,
          show alloc.vec.Vec.with_capacity hpcc.HpccIntHop 1#usize = emptyHops from rfl, hst]
      · simp only [hemp] at hstv
        dsimp only
        rw [hstv]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨rem, v, hrem, hspec⟩ := live_int_remove_spec int.live_int packet.id hsorted
    cases rem with
    | none =>
      obtain ⟨rfl, hnot⟩ := hspec
      have hfind : int.live_int.val.find? (fun e => e.payload == packet.id) = none := by
        rw [List.find?_eq_none]
        intro e he; simp [hnot e he]
      refine ⟨.Err (.InconsistentRocePacket packet.flow packet.id), int, ?_, hsorted, ?_⟩
      · cases int; simp_all [scalar.hpcc.switch_int_dequeue]
      · simp [hfind]
    | some prevRec =>
      obtain ⟨p, hp, rfl, hpid, hv, hvs⟩ := hspec
      have hfind : int.live_int.val.find? (fun e => e.payload == packet.id) = some int.live_int.val[p] := by
        have hmem := List.getElem_mem hp
        cases hf : int.live_int.val.find? (fun e => e.payload == packet.id) with
        | none =>
          have := (List.find?_eq_none.mp hf) _ hmem
          simp [hpid] at this
        | some found =>
          have hf_mem := List.mem_of_find?_eq_some hf
          have hf_pred := List.find?_some hf
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hf_mem
          have hqid : int.live_int.val[q].payload = packet.id := by simpa using hf_pred
          have hqp : q = p := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have := hsorted q p hq hp hlt; dsimp only at this; rw [hqid, hpid] at this; exact Nat.lt_irrefl _ this
            · have := hsorted p q hp hq hgt; dsimp only at this; rw [hqid, hpid] at this; exact Nat.lt_irrefl _ this
          subst hqp; rfl
      obtain ⟨o, hops1, hst, hstv⟩ := stamp_dequeue_refines true true waiting now_ns int.tx_bytes
        packet.size_bytes int.live_int.val[p].hops (fun _ _ => hroom _ (List.getElem_mem hp))
      cases o with
      | none =>
        refine ⟨.Err (.CounterOverflow node), { int with live_int := v }, ?_, hvs, ?_⟩
        · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps, hrem, hst]
        · simp [hfind, hstv.1]
      | some nextTx =>
        refine ⟨.Ok (some { payload := packet.id, hops := hops1 }),
          { int with tx_bytes := nextTx, live_int := v }, ?_, hvs, ?_⟩
        · simp [scalar.hpcc.switch_int_dequeue, hk, hstamps, hrem, hst]
        · simp only [Bool.false_eq_true, ↓reduceIte, hfind, hstv]
          exact ⟨_, rfl, rfl, rfl, trivial⟩

end HpccProof
