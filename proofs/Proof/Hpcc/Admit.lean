import Proof.Hpcc.Host

/-!
# HPCC validation and checkpoint admission proofs

Refines all six pure validation functions in `days_executor::validate::hpcc`:
`validate_config`, `validate_generator_state`, `validate_receiver`,
`live_int_is_sorted`, `histories_are_sorted`, and `live_int_matches`.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime

private theorem bne_false_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : ¬((a != b) = true)) : a = b := by
  have hf : (a != b) = false := Bool.eq_false_iff.mpr h
  simp only [bne, Bool.not_eq_false', beq_iff_eq] at hf
  exact hf

/-! ### `validate_config` soundness -/

theorem validate_config_props
    (c : hpcc.HpccConfig) (hops mtu total rto ack_every interval int_wire : U64)
    (hok : validate.hpcc.validate_config c hops mtu total rto ack_every interval int_wire = ok none) :
    0 < hops.val ∧
    HpccSpec.validConfig (cfgOf c) = true ∧
    HpccSpec.intWireBytes (cfgOf c) hops.val = some int_wire.val ∧
    0 < mtu.val ∧ mtu.val ≤ HpccSpec.maxU32 ∧
    0 < total.val ∧
    (∃ wire_mtu,
      HpccSpec.dataWireBytes (cfgOf c) hops.val mtu.val = some wire_mtu ∧
      HpccSpec.pacingIntervalNs wire_mtu c.max_rate_bps.val = some interval.val) ∧
    (0 < ack_every.val →
      HpccSpec.canReachAcks (cfgOf c) mtu.val total.val rto.val ack_every.val = true) := by
  unfold validate.hpcc.validate_config at hok
  split at hok; · simp at hok
  rename_i hhops0
  have hhops_pos : 0 < hops.val := by
    have : hops.val ≠ 0 := fun h => hhops0 ((UScalar.eq_equiv _ _).mpr h); omega
  rw [valid_config_refines] at hok
  simp only [bind_ok] at hok
  split at hok; swap; · simp at hok
  rename_i hvc
  obtain ⟨oi, hoi, hoiv⟩ := int_wire_bytes_refines c hops
  rw [hoi] at hok; simp only [bind_ok] at hok
  cases oi with
  | none => simp at hok
  | some exp_ov =>
    dsimp only at hok
    split at hok; · simp at hok
    rename_i hov_eq
    have hov_eq' : int_wire = exp_ov := bne_false_eq hov_eq
    split at hok; · simp at hok
    rename_i hmtu0
    simp only [lift, bind_ok] at hok
    split at hok; · simp at hok
    rename_i hmtubig
    split at hok; · simp at hok
    rename_i htot0
    obtain ⟨od, hod, hodv⟩ := data_wire_bytes_refines c hops mtu
    rw [hod] at hok; simp only [bind_ok] at hok
    cases od with
    | none => simp at hok
    | some wire_mtu =>
      dsimp only at hok
      obtain ⟨op, hop, hopv⟩ := pacing_interval_ns_refines wire_mtu c.max_rate_bps
      rw [hop] at hok; simp only [bind_ok] at hok
      cases op with
      | none => simp at hok
      | some exp_int =>
        dsimp only at hok
        split at hok; · simp at hok
        rename_i hint_eq
        have hint_eq' : interval = exp_int := bne_false_eq hint_eq
        have hmtu_pos : 0 < mtu.val := by
          have : mtu.val ≠ 0 := fun h => hmtu0 ((UScalar.eq_equiv _ _).mpr h); omega
        have hmtu_le : mtu.val ≤ HpccSpec.maxU32 := by
          have hmax32 : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = HpccSpec.maxU32 := by
            rw [core.convert.num.FromU64U32.from_val_eq]; decide
          have := (UScalar.lt_equiv _ _).not.mp hmtubig
          rw [hmax32] at this; omega
        have htot_pos : 0 < total.val := by
          have : total.val ≠ 0 := fun h => htot0 ((UScalar.eq_equiv _ _).mpr h); omega
        refine ⟨hhops_pos, hvc, ?_, hmtu_pos, hmtu_le, htot_pos, ⟨wire_mtu.val, ?_, ?_⟩, ?_⟩
        · rw [← hoiv, hov_eq']; rfl
        · rw [← hodv]; rfl
        · rw [← hopv, hint_eq']; rfl
        · intro hack_pos
          rw [can_reach_acks_refines c mtu total rto ack_every hvc hmtu_pos hack_pos] at hok
          simp only [bind_ok] at hok
          split at hok
          · assumption
          · simp at hok

theorem validate_config_sound
    (c : hpcc.HpccConfig) (hops mtu total rto ack_every interval int_wire : U64)
    (hok : validate.hpcc.validate_config c hops mtu total rto ack_every interval int_wire = ok none)
    (hack_pos : 0 < ack_every.val) :
    HpccSpec.canReachAcks (cfgOf c) mtu.val total.val rto.val ack_every.val = true :=
  (validate_config_props c hops mtu total rto ack_every interval int_wire hok).2.2.2.2.2.2.2 hack_pos

/-! ### `validate_generator_state` soundness -/

private theorem validate_generator_counters_total
    (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (hmtu : 0 < sender.pacer.mtu_bytes.val) :
    ∃ o, validate.hpcc.validate_generator_counters g sender = ok o ∧
      (o = none →
        g.bytes_emitted.val ≤ sender.pacer.total_bytes.val ∧
        sender.snd_una.val ≤ g.bytes_emitted.val ∧
        sender.next_psn.val ≤ sender.pacer.total_bytes.val ∧
        sender.snd_una.val ≤ sender.next_psn.val ∧
        g.feedback.outstanding_bytes.val = g.bytes_emitted.val - sender.snd_una.val ∧
        g.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - sender.snd_una.val) := by
  unfold validate.hpcc.validate_generator_counters
  by_cases h0 : (sender.pacer.credit_quanta != 0#u128) = true
  · exact ⟨some _, by simp only [h0, ite_true]; rfl, fun h => by cases h⟩
  simp only [h0, Bool.false_eq_true, ite_false]
  by_cases h1 : g.bytes_emitted > sender.pacer.total_bytes
  · exact ⟨some _, by simp [h1]; rfl, fun h => by cases h⟩
  · by_cases h2 : sender.snd_una > g.bytes_emitted
    · exact ⟨some _, by simp [h1, h2]; rfl, fun h => by cases h⟩
    · by_cases h3 : sender.next_psn > sender.pacer.total_bytes
      · exact ⟨some _, by simp [h1, h2, h3]; rfl, fun h => by cases h⟩
      by_cases h4 : sender.snd_una > sender.next_psn
      · exact ⟨some _, by simp [h1, h2, h3, h4]; rfl, fun h => by cases h⟩
      · have hb1 : g.bytes_emitted.val ≤ sender.pacer.total_bytes.val := by
          have := (UScalar.lt_equiv sender.pacer.total_bytes g.bytes_emitted).not.mp h1; omega
        have hb2 : sender.snd_una.val ≤ g.bytes_emitted.val := by
          have := (UScalar.lt_equiv g.bytes_emitted sender.snd_una).not.mp h2; omega
        have hb3 : sender.next_psn.val ≤ sender.pacer.total_bytes.val := by
          have := (UScalar.lt_equiv sender.pacer.total_bytes sender.next_psn).not.mp h3; omega
        have hb4 : sender.snd_una.val ≤ sender.next_psn.val := by
          have := (UScalar.lt_equiv sender.next_psn sender.snd_una).not.mp h4; omega
        have ha_spec : ∀ x : U64,
            ∃ b, validate.hpcc.is_mtu_aligned x sender.pacer.total_bytes sender.pacer.mtu_bytes = ok b := by
          intro x
          unfold validate.hpcc.is_mtu_aligned
          by_cases hlt : x < sender.pacer.total_bytes
          · obtain ⟨r, hr, _⟩ := u64_rem x sender.pacer.mtu_bytes (by omega)
            exact ⟨decide (r = 0#u64), by simp [hlt, hr]⟩
          · exact ⟨true, by simp [hlt]⟩
        obtain ⟨b0, hb0⟩ := ha_spec sender.snd_una
        obtain ⟨b1, hba1⟩ := ha_spec sender.next_psn
        obtain ⟨b2, hba2⟩ := ha_spec g.bytes_emitted
        obtain ⟨ep, hep, _⟩ := u64_div_ceil g.bytes_emitted sender.pacer.mtu_bytes hmtu
        obtain ⟨out, hout, houtv⟩ := u64_sub g.bytes_emitted sender.snd_una hb2
        cases b0 with
        | false => exact ⟨some _, by simp [h1, h2, h3, h4, hb0]; rfl, fun h => by cases h⟩
        | true =>
          cases b1 with
          | false => exact ⟨some _, by simp [h1, h2, h3, h4, hb0, hba1]; rfl, fun h => by cases h⟩
          | true =>
            cases b2 with
            | false => exact ⟨some _, by simp [h1, h2, h3, h4, hb0, hba1, hba2]; rfl, fun h => by cases h⟩
            | true =>
              by_cases hpk : g.packets_emitted = ep
              · by_cases hfb1 : g.feedback.outstanding_bytes = out
                · by_cases hfb2 : g.feedback.unacknowledged_bytes = out
                  · exact ⟨none, by simp [h1, h2, h3, h4, hb0, hba1, hba2, hep, hpk, hout, hfb1, hfb2],
                      fun _ => ⟨hb1, hb2, hb3, hb4, by rw [hfb1, houtv], by rw [hfb2, houtv]⟩⟩
                  · have hfb2v : g.feedback.unacknowledged_bytes.val ≠ out.val :=
                      fun h => hfb2 ((UScalar.eq_equiv _ _).mpr h)
                    exact ⟨some _, by simp [h1, h2, h3, h4, hb0, hba1, hba2, hep, hpk, hout, hfb1, hfb2v]; rfl,
                      fun h => by cases h⟩
                · have hfb1v : g.feedback.outstanding_bytes.val ≠ out.val :=
                    fun h => hfb1 ((UScalar.eq_equiv _ _).mpr h)
                  exact ⟨some _, by simp [h1, h2, h3, h4, hb0, hba1, hba2, hep, hpk, hout, hfb1v]; rfl,
                    fun h => by cases h⟩
              · have hpkv : g.packets_emitted.val ≠ ep.val :=
                  fun h => hpk ((UScalar.eq_equiv _ _).mpr h)
                exact ⟨some _, by simp [h1, h2, h3, h4, hb0, hba1, hba2, hep, hpkv]; rfl, fun h => by cases h⟩

private theorem is_blocked {s : image.GeneratorStatus} (h : s = .Blocked) :
    core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus s .Blocked = ok false := by
  subst h
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, image.GeneratorStatus.read_discriminant]

private theorem not_blocked {s : image.GeneratorStatus} (h : s ≠ .Blocked) :
    core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus s .Blocked = ok true := by
  cases s <;> first
    | exact absurd rfl h
    | simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, image.GeneratorStatus.read_discriminant]

private theorem validate_generator_flags_total
    (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator) :
    ∃ o, validate.hpcc.validate_generator_flags g sender = ok o ∧
      (o = none →
        ¬(sender.pacer_armed = true ∧ sender.window_parked = true) ∧
        (sender.rto_ns = 0#u64 → sender.rto_deadline_ns = 0#u64)) := by
  unfold validate.hpcc.validate_generator_flags
  cases ha : sender.pacer_armed <;> cases hw : sender.window_parked
  · by_cases hr0 : sender.rto_ns = 0#u64
    · by_cases hd0 : sender.rto_deadline_ns = 0#u64
      · exact ⟨none, by simp [hr0, hd0], fun _ => ⟨(fun h => by cases h.1), fun _ => hd0⟩⟩
      · exact ⟨some _, by simp [hr0, hd0]; rfl, fun h => by cases h⟩
    · by_cases hout : sender.snd_una ≥ g.bytes_emitted
      · by_cases hd0 : sender.rto_deadline_ns = 0#u64
        · exact ⟨none, by simp [hr0, hout, hd0], fun _ => ⟨(fun h => by cases h.1), fun h => absurd h hr0⟩⟩
        · exact ⟨some _, by simp [hr0, hout, hd0]; rfl, fun h => by cases h⟩
      · exact ⟨none, by simp [hr0, hout], fun _ => ⟨(fun h => by cases h.1), fun h => absurd h hr0⟩⟩
  · by_cases hb : g.next_emission.status = .Blocked
    swap; · exact ⟨some _, by simp [not_blocked hb]; rfl, fun h => by cases h⟩
    rw [is_blocked hb]
    by_cases hnp : sender.next_psn ≥ sender.pacer.total_bytes
    · exact ⟨some _, by simp [hnp]; rfl, fun h => by cases h⟩
    · by_cases hsu : sender.snd_una ≥ sender.pacer.total_bytes
      · exact ⟨some _, by simp [hnp, hsu]; rfl, fun h => by cases h⟩
      · by_cases hr0 : sender.rto_ns = 0#u64
        · by_cases hd0 : sender.rto_deadline_ns = 0#u64
          · exact ⟨none, by simp [hnp, hsu, hr0, hd0], fun _ => ⟨(fun h => by cases h.1), fun _ => hd0⟩⟩
          · exact ⟨some _, by simp [hnp, hsu, hr0, hd0]; rfl, fun h => by cases h⟩
        · by_cases hout : sender.snd_una ≥ g.bytes_emitted
          · by_cases hd0 : sender.rto_deadline_ns = 0#u64
            · exact ⟨none, by simp [hnp, hsu, hr0, hout, hd0],
                fun _ => ⟨(fun h => by cases h.1), fun h => absurd h hr0⟩⟩
            · exact ⟨some _, by simp [hnp, hsu, hr0, hout, hd0]; rfl, fun h => by cases h⟩
          · exact ⟨none, by simp [hnp, hsu, hr0, hout],
              fun _ => ⟨(fun h => by cases h.1), fun h => absurd h hr0⟩⟩
  · by_cases hr0 : sender.rto_ns = 0#u64
    · by_cases hd0 : sender.rto_deadline_ns = 0#u64
      · exact ⟨none, by simp [hr0, hd0], fun _ => ⟨(fun h => by cases h.2), fun _ => hd0⟩⟩
      · exact ⟨some _, by simp [hr0, hd0]; rfl, fun h => by cases h⟩
    · by_cases hout : sender.snd_una ≥ g.bytes_emitted
      · by_cases hd0 : sender.rto_deadline_ns = 0#u64
        · exact ⟨none, by simp [hr0, hout, hd0], fun _ => ⟨(fun h => by cases h.2), fun h => absurd h hr0⟩⟩
        · exact ⟨some _, by simp [hr0, hout, hd0]; rfl, fun h => by cases h⟩
      · exact ⟨none, by simp [hr0, hout], fun _ => ⟨(fun h => by cases h.2), fun h => absurd h hr0⟩⟩
  · exact ⟨some _, by simp; rfl, fun h => by cases h⟩

theorem validate_generator_state_sound
    (g : image.FlowGeneratorState) (sender : hpcc.HpccGenerator)
    (hops : Usize) (history : Slice hpcc.HpccHistoryEntry)
    (hvalid : HpccSpec.validConfig (cfgOf sender.config) = true)
    (hmtu : 0 < sender.pacer.mtu_bytes.val)
    (hok : validate.hpcc.validate_generator_state g sender hops history = ok none) :
    g.bytes_emitted.val ≤ sender.pacer.total_bytes.val ∧
    sender.snd_una.val ≤ g.bytes_emitted.val ∧
    sender.next_psn.val ≤ sender.pacer.total_bytes.val ∧
    sender.snd_una.val ≤ sender.next_psn.val ∧
    g.feedback.outstanding_bytes.val = g.bytes_emitted.val - sender.snd_una.val ∧
    g.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - sender.snd_una.val ∧
    HpccSpec.validState (cfgOf sender.config) hops.val
      (stateOf { window_bytes := sender.window_bytes,
                 reference_window_bytes := sender.reference_window_bytes,
                 current_rate_bps := sender.current_rate_bps,
                 last_update_seq := sender.last_update_seq,
                 smoothed_u_q32 := sender.smoothed_u_q32,
                 inc_stage := sender.inc_stage } history.val) = true ∧
    ¬(sender.pacer_armed = true ∧ sender.window_parked = true) ∧
    g.next_emission.payload = sender.pacing_timer_payload := by
  unfold validate.hpcc.validate_generator_state at hok
  obtain ⟨oc, hc, hcs⟩ := validate_generator_counters_total g sender hmtu
  rw [hc] at hok; simp only [bind_ok] at hok
  cases oc with
  | some _ => simp at hok
  | none =>
    obtain ⟨hb1, hb2, hb3, hb4, hfb1, hfb2⟩ := hcs rfl
    dsimp only at hok
    simp only [hpcc.HpccGenerator.control_state, bind_ok] at hok
    rw [valid_control_state_refines _ _ _ _ hvalid] at hok
    simp only [bind_ok] at hok
    split at hok; swap; · simp at hok
    rename_i hvs
    unfold validate.hpcc.validate_generator_status at hok
    obtain ⟨ofl, hf, hfs⟩ := validate_generator_flags_total g sender
    rw [hf] at hok; simp only [bind_ok] at hok
    cases ofl with
    | some _ => simp at hok
    | none =>
      obtain ⟨hflags, _⟩ := hfs rfl
      dsimp only at hok
      have hne_pay :
          core.cmp.PartialEq.ne.trait_default event.PayloadId.Insts.CoreCmpPartialEqPayloadId
            g.next_emission.payload sender.pacing_timer_payload =
            ok (decide (g.next_emission.payload ≠ sender.pacing_timer_payload)) := by
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv]
      rw [hne_pay] at hok; simp only [bind_ok] at hok
      split at hok; · simp at hok
      rename_i hpay
      have hpay_eq : g.next_emission.payload = sender.pacing_timer_payload := by
        by_contra hne
        exact hpay (decide_eq_true hne)
      exact ⟨hb1, hb2, hb3, hb4, hfb1, hfb2, hvs, hflags, hpay_eq⟩

/-! ### `validate_receiver` soundness -/

theorem validate_receiver_sound
    (rec : image.RoceReceiverState) (sender : hpcc.HpccGenerator)
    (hok : validate.hpcc.validate_receiver rec sender = ok none) :
    rec.total_bytes = sender.pacer.total_bytes ∧
    sender.int_wire_bytes.val < rec.ack_size_bytes.val ∧
    0 < rec.ack_every_packets.val ∧
    rec.expected_psn.val ≤ rec.total_bytes.val := by
  unfold validate.hpcc.validate_receiver at hok
  split at hok; · simp at hok
  rename_i h1
  split at hok; · simp at hok
  rename_i h2
  split at hok; · simp at hok
  rename_i h3
  split at hok; · simp at hok
  rename_i h4
  split at hok; · simp at hok
  rename_i h5
  refine ⟨bne_false_eq h1, ?_, ?_, ?_⟩
  · have := (UScalar.le_equiv rec.ack_size_bytes sender.int_wire_bytes).not.mp h3; omega
  · have : rec.ack_every_packets.val ≠ 0 := fun h => h4 ((UScalar.eq_equiv _ _).mpr h); omega
  · have := (UScalar.lt_equiv rec.total_bytes rec.expected_psn).not.mp h5; omega

/-! ### Sortedness and live-INT match checkers (`iff` theorems) -/

private theorem adjacent_implies_sorted {α : Type} (key : α → Nat) (xs : List α)
    (hadj : ∀ k (hk : k + 1 < xs.length), key xs[k] < key xs[k + 1]) :
    StrictlySortedBy key xs := by
  intro i j hi hj hij
  have hstep : ∀ d (hd : i + d + 1 < xs.length), key xs[i] < key xs[i + d + 1] := by
    intro d
    induction d with
    | zero => intro hd; exact hadj i hd
    | succ d ih =>
      intro hd
      exact Nat.lt_trans (ih (by omega)) (hadj (i + d + 1) hd)
  have h1 : i + (j - i - 1) + 1 = j := by omega
  have := hstep (j - i - 1) (by omega)
  simpa [h1] using this

private theorem live_int_is_sorted_loop_spec (table : Slice hpcc.HpccPacketInt) :
    ∀ (n : Nat) (i : Usize),
      1 ≤ i.val →
      i.val + n = max 1 table.val.length →
      ∃ b, validate.hpcc.live_int_is_sorted_loop table i = ok b ∧
        (b = true ↔ ∀ k (hk : k + 1 < table.val.length),
          i.val ≤ k + 1 → table.val[k].payload.val < table.val[k + 1].payload.val) := by
  intro n
  induction n with
  | zero =>
    intro i hi hsum
    have hge : ¬(i < Slice.len table) := by
      intro hlt; have := (UScalar.lt_equiv i (Slice.len table)).mp hlt; rw [slice_len_val] at this; omega
    refine ⟨true, by unfold validate.hpcc.live_int_is_sorted_loop; simp [hge], ?_⟩
    simp only [true_iff]
    intro k hk hle; omega
  | succ n ih =>
    intro i hi hsum
    have hlt_tab : i.val < table.val.length := by omega
    obtain ⟨i2, hi2, hi2v⟩ := usize_sub i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi2v
    have hidx1 := slice_index_usize_eq table i2 (by omega)
    have hidx2 := slice_index_usize_eq table i hlt_tab
    by_cases hbad : table.val[i2.val].payload ≥ table.val[i.val].payload
    · have hbadv : table.val[i.val].payload.val ≤ table.val[i2.val].payload.val := (UScalar.le_equiv _ _).mp hbad
      refine ⟨false, ?_, ?_⟩
      · unfold validate.hpcc.live_int_is_sorted_loop
        have hlt : i < Slice.len table := (UScalar.lt_equiv i (Slice.len table)).mpr (by rw [slice_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hi2, hidx1, hidx2, hbad, bind_ok]
      · simp only [Bool.false_eq_true, false_iff]
        intro hall
        have hstep := hall i2.val (by omega) (by omega)
        have hadd1 : i2.val + 1 = i.val := by omega
        simp only [hadd1] at hstep
        omega
    · have hok_step : table.val[i2.val].payload.val < table.val[i.val].payload.val := by
        have := (UScalar.le_equiv table.val[i.val].payload table.val[i2.val].payload).not.mp hbad; omega
      have hlen_max : table.val.length ≤ Usize.max := by
        have := table.property; omega
      obtain ⟨i5, hi5, hi5v⟩ := usize_add i 1#usize (by
        rw [show (1#usize).val = 1 from rfl]; omega)
      rw [show (1#usize).val = 1 from rfl] at hi5v
      obtain ⟨b, hb, hiff⟩ := ih i5 (by omega) (by omega)
      refine ⟨b, ?_, ?_⟩
      · unfold validate.hpcc.live_int_is_sorted_loop
        have hlt : i < Slice.len table := (UScalar.lt_equiv i (Slice.len table)).mpr (by rw [slice_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hi2, hidx1, hidx2, hbad, hi5, bind_ok, hb]
      · rw [hiff]
        constructor
        · intro hall k hk hle
          rcases Nat.eq_or_lt_of_le hle with heq | hlt'
          · have hk1 : k = i2.val := by omega
            have hadd1 : i2.val + 1 = i.val := by omega
            simp only [hk1, hadd1]
            exact hok_step
          · exact hall k hk (by omega)
        · intro hall k hk hle
          exact hall k hk (by omega)

theorem live_int_is_sorted_iff (table : Slice hpcc.HpccPacketInt) :
    ∃ b, validate.hpcc.live_int_is_sorted table = ok b ∧
      (b = true ↔ StrictlySortedBy (fun x => x.payload.val) table.val) := by
  obtain ⟨b, hb, hiff⟩ := live_int_is_sorted_loop_spec table (max 1 table.val.length - 1) 1#usize
    (by decide) (by rw [show (1#usize).val = 1 from rfl]; omega)
  refine ⟨b, hb, hiff.trans ⟨?_, ?_⟩⟩
  · intro hall
    exact adjacent_implies_sorted (fun x => x.payload.val) table.val (fun k hk =>
      hall k hk (by rw [show (1#usize).val = 1 from rfl]; omega))
  · intro hsorted k hk _
    exact hsorted k (k + 1) (by omega) hk (by omega)

private theorem histories_are_sorted_loop_spec (histories : Slice hpcc.HpccSenderHistory) :
    ∀ (n : Nat) (i : Usize),
      1 ≤ i.val →
      i.val + n = max 1 histories.val.length →
      ∃ b, validate.hpcc.histories_are_sorted_loop histories i = ok b ∧
        (b = true ↔ ∀ k (hk : k + 1 < histories.val.length),
          i.val ≤ k + 1 → histories.val[k].flow.val < histories.val[k + 1].flow.val) := by
  intro n
  induction n with
  | zero =>
    intro i hi hsum
    have hge : ¬(i < Slice.len histories) := by
      intro hlt; have := (UScalar.lt_equiv i (Slice.len histories)).mp hlt; rw [slice_len_val] at this; omega
    refine ⟨true, by unfold validate.hpcc.histories_are_sorted_loop; simp [hge], ?_⟩
    simp only [true_iff]
    intro k hk hle; omega
  | succ n ih =>
    intro i hi hsum
    have hlt_h : i.val < histories.val.length := by omega
    obtain ⟨i2, hi2, hi2v⟩ := usize_sub i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi2v
    have hidx1 := slice_index_usize_eq histories i2 (by omega)
    have hidx2 := slice_index_usize_eq histories i hlt_h
    by_cases hbad : histories.val[i2.val].flow ≥ histories.val[i.val].flow
    · have hbadv : histories.val[i.val].flow.val ≤ histories.val[i2.val].flow.val := (UScalar.le_equiv _ _).mp hbad
      refine ⟨false, ?_, ?_⟩
      · unfold validate.hpcc.histories_are_sorted_loop
        have hlt : i < Slice.len histories := (UScalar.lt_equiv i (Slice.len histories)).mpr (by rw [slice_len_val]; exact hlt_h)
        simp only [hlt, ↓reduceIte, hi2, hidx1, hidx2, hbad, bind_ok]
      · simp only [Bool.false_eq_true, false_iff]
        intro hall
        have hstep := hall i2.val (by omega) (by omega)
        have hadd1 : i2.val + 1 = i.val := by omega
        simp only [hadd1] at hstep
        omega
    · have hok_step : histories.val[i2.val].flow.val < histories.val[i.val].flow.val := by
        have := (UScalar.le_equiv histories.val[i.val].flow histories.val[i2.val].flow).not.mp hbad; omega
      have hlen_max : histories.val.length ≤ Usize.max := by
        have := histories.property; omega
      obtain ⟨i5, hi5, hi5v⟩ := usize_add i 1#usize (by
        rw [show (1#usize).val = 1 from rfl]; omega)
      rw [show (1#usize).val = 1 from rfl] at hi5v
      obtain ⟨b, hb, hiff⟩ := ih i5 (by omega) (by omega)
      refine ⟨b, ?_, ?_⟩
      · unfold validate.hpcc.histories_are_sorted_loop
        have hlt : i < Slice.len histories := (UScalar.lt_equiv i (Slice.len histories)).mpr (by rw [slice_len_val]; exact hlt_h)
        simp only [hlt, ↓reduceIte, hi2, hidx1, hidx2, hbad, hi5, bind_ok, hb]
      · rw [hiff]
        constructor
        · intro hall k hk hle
          rcases Nat.eq_or_lt_of_le hle with heq | hlt'
          · have hk1 : k = i2.val := by omega
            have hadd1 : i2.val + 1 = i.val := by omega
            simp only [hk1, hadd1]
            exact hok_step
          · exact hall k hk (by omega)
        · intro hall k hk hle
          exact hall k hk (by omega)

theorem histories_are_sorted_iff (histories : Slice hpcc.HpccSenderHistory) :
    ∃ b, validate.hpcc.histories_are_sorted histories = ok b ∧
      (b = true ↔ StrictlySortedBy (fun x => x.flow.val) histories.val) := by
  obtain ⟨b, hb, hiff⟩ := histories_are_sorted_loop_spec histories (max 1 histories.val.length - 1) 1#usize
    (by decide) (by rw [show (1#usize).val = 1 from rfl]; omega)
  refine ⟨b, hb, hiff.trans ⟨?_, ?_⟩⟩
  · intro hall
    exact adjacent_implies_sorted (fun x => x.flow.val) histories.val (fun k hk =>
      hall k hk (by rw [show (1#usize).val = 1 from rfl]; omega))
  · intro hsorted k hk _
    exact hsorted k (k + 1) (by omega) hk (by omega)

private theorem live_int_matches_loop_spec
    (table : Slice hpcc.HpccPacketInt) (payload : event.PayloadId) (expected_hops : Usize)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) table.val) :
    ∀ (n : Nat) (i : Usize) (hi : i.val + n = table.val.length),
      (∀ j (hj : j < i.val), (table.val[j]'(by omega)).payload.val < payload.val) →
      ∃ b, validate.hpcc.live_int_matches_loop table payload expected_hops i = ok b ∧
        (b = true ↔ ∃ e ∈ table.val, e.payload = payload ∧ e.hops.val.length = expected_hops.val) := by
  intro n
  induction n with
  | zero =>
    intro i hi hbefore
    have hge : ¬(i < Slice.len table) := by
      intro hlt; have := (UScalar.lt_equiv i (Slice.len table)).mp hlt; rw [slice_len_val] at this; omega
    refine ⟨false, by unfold validate.hpcc.live_int_matches_loop; simp [hge], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨e, he, heq, _⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have := hbefore j (by omega)
    have := congrArg UScalar.val heq
    omega
  | succ n ih =>
    intro i hi hbefore
    have hlt_tab : i.val < table.val.length := by omega
    have hidx := slice_index_usize_eq table i hlt_tab
    by_cases heq : table.val[i.val].payload = payload
    · refine ⟨decide (alloc.vec.Vec.len table.val[i.val].hops = expected_hops), ?_, ?_⟩
      · unfold validate.hpcc.live_int_matches_loop
        have hlt : i < Slice.len table := (UScalar.lt_equiv i (Slice.len table)).mpr (by rw [slice_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hidx, heq, bind_ok]
      · simp only [decide_eq_true_eq]
        constructor
        · intro hlen
          refine ⟨table.val[i.val], List.getElem_mem hlt_tab, heq, ?_⟩
          have := congrArg UScalar.val hlen
          simpa [vec_len_val] using this
        · rintro ⟨e, he, hpid, hlen⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hji : j = i.val := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with h1 | h2
            · have := hsorted j i.val hj hlt_tab h1; dsimp only at this; rw [hpid, heq] at this; exact Nat.lt_irrefl _ this
            · have := hsorted i.val j hlt_tab hj h2; dsimp only at this; rw [hpid, heq] at this; exact Nat.lt_irrefl _ this
          subst hji
          exact (UScalar.eq_equiv _ _).mpr (by rw [vec_len_val]; exact hlen)
    · by_cases hgt : table.val[i.val].payload > payload
      · have hgtv : payload.val < table.val[i.val].payload.val := (UScalar.lt_equiv _ _).mp hgt
        refine ⟨false, ?_, ?_⟩
        · unfold validate.hpcc.live_int_matches_loop
          have hlt : i < Slice.len table := (UScalar.lt_equiv i (Slice.len table)).mpr (by rw [slice_len_val]; exact hlt_tab)
          simp only [hlt, ↓reduceIte, hidx, heq, hgt, bind_ok]
        · simp only [Bool.false_eq_true, false_iff]
          rintro ⟨e, he, hpid, _⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hv := congrArg UScalar.val hpid
          by_cases hlt' : j < i.val
          · have := hbefore j hlt'; omega
          · rcases Nat.eq_or_lt_of_le (show i.val ≤ j by omega) with rfl | hgt'
            · omega
            · have := hsorted i.val j hlt_tab hj hgt'; dsimp only at this; omega
      · have hlt_key : table.val[i.val].payload.val < payload.val := by
          have hne_v : table.val[i.val].payload.val ≠ payload.val :=
            fun h => heq ((UScalar.eq_equiv _ _).mpr h)
          have hle_v : table.val[i.val].payload.val ≤ payload.val := by
            have := (UScalar.lt_equiv payload table.val[i.val].payload).not.mp hgt; omega
          omega
        have hlen_max : table.val.length ≤ Usize.max := by
          have := table.property; omega
        obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by
          rw [show (1#usize).val = 1 from rfl]; omega)
        rw [show (1#usize).val = 1 from rfl] at hi2v
        have hbefore1 : ∀ j (hj : j < i2.val), (table.val[j]'(by omega)).payload.val < payload.val := by
          intro j hj
          by_cases hj' : j < i.val
          · exact hbefore j hj'
          · have : j = i.val := by omega
            subst this; exact hlt_key
        obtain ⟨b, hb, hiff⟩ := ih i2 (by omega) hbefore1
        refine ⟨b, ?_, hiff⟩
        unfold validate.hpcc.live_int_matches_loop
        have hlt : i < Slice.len table := (UScalar.lt_equiv i (Slice.len table)).mpr (by rw [slice_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hidx, heq, hgt, hi2, bind_ok, hb]

theorem live_int_matches_iff
    (table : Slice hpcc.HpccPacketInt) (payload : event.PayloadId) (expected_hops : Usize)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) table.val) :
    ∃ b, validate.hpcc.live_int_matches table payload expected_hops = ok b ∧
      (b = true ↔ ∃ e ∈ table.val, e.payload = payload ∧ e.hops.val.length = expected_hops.val) :=
  live_int_matches_loop_spec table payload expected_hops hsorted table.val.length 0#usize
    (by simp) (fun j hj => by simp at hj)

/-- **`live_int_is`**: the table has as many records as `expected` has packets, and `live_int_matches` found the record of each. -/
theorem live_int_is_checked {table : Slice hpcc.HpccPacketInt} {expected : Slice (event.PayloadId × Usize)}
    (run : validate.hpcc.live_int_is table expected = ok true) :
    table.val.length = expected.val.length ∧ ∀ e ∈ expected.val, validate.hpcc.live_int_matches table e.1 e.2 = ok true := by
  have loop : ∀ (n : Nat) {i : Usize}, expected.val.length - i.val = n → validate.hpcc.live_int_is_loop table expected i = ok true →
      ∀ (k : Nat) e, i.val ≤ k → expected.val[k]? = some e → validate.hpcc.live_int_matches table e.1 e.2 = ok true := by
    intro n
    induction n with
    | zero => intro i gap _ k e le at'; exact absurd (List.getElem?_eq_some_iff.mp at').1 (by omega)
    | succ n ih =>
      intro i gap run k e le at'
      have low : i.val < expected.val.length := by omega
      rw [validate.hpcc.live_int_is_loop] at run
      have inside : i < Slice.len expected := (UScalar.lt_equiv i (Slice.len expected)).mpr (by rw [slice_len_val]; exact low)
      obtain ⟨j, next, val⟩ := usize_add i 1#usize (by have := expected.property; rw [show (1#usize).val = 1 from rfl]; omega)
      rw [show (1#usize).val = 1 from rfl] at val
      have read : Slice.index_usize expected i = ok expected.val[i.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem low]; rfl
      rcases pair : expected.val[i.val] with ⟨payload, hops⟩
      simp only [inside, ↓reduceIte, read, pair, bind_ok, next] at run
      change (do let b ← validate.hpcc.live_int_matches table payload hops; if b = true then validate.hpcc.live_int_is_loop table expected j else ok false) = ok true at run
      cases here : validate.hpcc.live_int_matches table payload hops with
      | div => simp [here] at run
      | vis e k => cases e; simp [here] at run
      | ret b =>
        cases b with
        | false => simp [here] at run
        | true =>
          rcases Nat.eq_or_lt_of_le le with rfl | less
          · cases Option.some.inj (at'.symm.trans ((List.getElem?_eq_getElem low).trans (congrArg some pair))); exact here
          · exact ih (i := j) (by omega) (by simpa [here] using run) k e (by omega) at'
  unfold validate.hpcc.live_int_is at run
  dsimp only at run
  split at run
  · simp at run
  · rename_i same
    refine ⟨by simpa [UScalar.neq_to_neq_val] using same, fun e mem => ?_⟩
    obtain ⟨k, at'⟩ := List.getElem?_of_mem mem
    exact loop _ rfl run k e (Nat.zero_le _) at'

end HpccProof
