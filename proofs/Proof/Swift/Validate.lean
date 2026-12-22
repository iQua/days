import Proof.Swift.Sender
import Proof.Swift.Receiver

/-!
# Validator soundness for Swift endpoints, timers, FIFO ring, and cut packets

Proves that whenever the shipped validator (`executor/src/validate/swift.rs`) accepts a
Swift sender configuration, sender state & timers, receiver state & ring, or resident/in-flight
Swift packet:
- `validate_sender_config_sound`: `SwiftSpec.validSenderConfig` holds (including 56-bit stop
  range, Q16.16 window bounds, non-degenerate integer square-root scaling domain, target sum
  non-overflow, and forward hop match).
- `validate_sender_state_sound`: `SwiftSpec.validSenderState` and `SenderInv` hold,
  armed/disarmed pacer and RTO timer counts match exactly, and `bytes_emitted ≤ total_bytes`.
- `validate_receiver_state_sound`: `SwiftSpec.validReceiverConfig`, `SwiftSpec.validReceiverState`,
  and `RingInv` hold, active FIFO ring entries have positive bytes summing to `used_bytes` with
  strictly increasing release times, inactive slots are zero, and `drain_armed` matches the ring
  head and pending drain timer count.
- `validate_packet_sound`: resident and in-flight Swift data, feedback (`SwiftAck`, `SwiftNack`,
  `SwiftResourceNack`), and timer packets satisfy exact PSN/alignment/size, 56-bit timestamp
  provenance, reserved metadata zeroing, and turnaround monotonicity invariants.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result Protocols RustSwift SwiftSpec

set_option maxHeartbeats 2000000

private theorem bind_eq_ok_iff {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    (do let x ← m; f x) = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases m with
    | ret x => exact ⟨x, rfl, by simpa [bind_ok] using h⟩
    | vis e k => simp [bind_vis] at h
    | div => simp [bind_div] at h
  · rintro ⟨x, hx, hf⟩; rw [hx, bind_ok, hf]

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by rw [bind_ok]; rfl

private theorem bind_ok_triple {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by rw [bind_ok]; rfl

private theorem err_ne_ok {α ε : Type} (e : ε) (x : α) :
    (ok (core.result.Result.Err e) : Result (core.result.Result α ε)) ≠ ok (core.result.Result.Ok x) := by
  intro h; have := Result.ok_injective h; cases this

private theorem if_err_ok {c : Prop} [Decidable c] {e : validate.swift.SwiftValidationRefusal}
    {t : Result (core.result.Result Unit validate.swift.SwiftValidationRefusal)}
    (h : (if c then ok (.Err e) else t) = ok (.Ok ())) : ¬ c ∧ t = ok (.Ok ()) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact False.elim (err_ne_ok e () h)
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem if_else_err_ok {c : Prop} [Decidable c] {e : validate.swift.SwiftValidationRefusal}
    {t : Result (core.result.Result Unit validate.swift.SwiftValidationRefusal)}
    (h : (if c then t else ok (.Err e)) = ok (.Ok ())) : c ∧ t = ok (.Ok ()) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact False.elim (err_ne_ok e () h)

private theorem bind_try_ok {ε : Type} {r1 : Result (core.result.Result Unit ε)}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) Unit → Result (core.result.Result Unit ε)}
    (h_break : ∀ e, k (.Break (.Err e)) = ok (.Err e))
    (h : (do let r ← r1; let cf ← core.result.Result.Insts.CoreOpsTry.branch r; k cf) = ok (.Ok ())) :
    r1 = ok (.Ok ()) ∧ k (.Continue ()) = ok (.Ok ()) := by
  rw [bind_eq_ok_iff] at h
  obtain ⟨r, hr, h2⟩ := h
  cases r with
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h2
    exact ⟨hr, h2⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h2
    rw [h_break e] at h2
    exact False.elim (err_ne_ok e () h2)

local instance : DecidableEq image.GeneratorStatus := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

private theorem gen_status_eq_iff (a b : image.GeneratorStatus) :
    image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

/-- Accepted `validate_sender_config` implies `SwiftSpec.validSenderConfig` and exact forward hops. -/
theorem validate_sender_config_sound (s : image.SwiftGenerator) (forward_hops : U32) (stop : U64)
    (h : validate.swift.validate_sender_config s forward_hops stop = ok (.Ok ())) :
    SwiftSpec.validSenderConfig (senderConfigOf s) stop.val = true ∧
    s.forward_hops = forward_hops := by
  unfold validate.swift.validate_sender_config at h
  rw [swift_max_time_ns_ok, bind_ok] at h
  obtain ⟨hstop, h⟩ := if_err_ok h
  obtain ⟨hmtu0, h⟩ := if_err_ok h
  obtain ⟨htot0, h⟩ := if_err_ok h
  rw [lift, bind_ok] at h
  obtain ⟨hmtu32, h⟩ := if_err_ok h
  obtain ⟨hmax0, h⟩ := if_err_ok h
  obtain ⟨hmaxb, h⟩ := if_err_ok h
  rw [lift, bind_ok] at h
  obtain ⟨hmul_none, h⟩ := if_err_ok h
  have hstop_le : stop.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp hstop
  have hmtu_pos : 0 < s.mtu_bytes.val := by
    rcases Nat.eq_zero_or_pos s.mtu_bytes.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hmtu0
    · exact e
  have htot_pos : 0 < s.total_bytes.val := by
    rcases Nat.eq_zero_or_pos s.total_bytes.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) htot0
    · exact e
  have hmtu_le32 : s.mtu_bytes.val ≤ SwiftSpec.maxU32 := by
    have := Nat.not_lt.mp hmtu32
    simpa [core.convert.num.FromU64U32.from_val_eq, core.num.U32.MAX,
      show U32.rMax = SwiftSpec.maxU32 from by decide] using this
  have hmax_pos : 1 ≤ s.max_cwnd_packets.val := by
    rcases Nat.eq_zero_or_pos s.max_cwnd_packets.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hmax0
    · exact e
  have hmax_le : s.max_cwnd_packets.val ≤ SwiftSpec.maxCwndPacketsBound := by
    have := Nat.not_lt.mp hmaxb; simpa [max_cwnd_packets_val] using this
  have hmul_le : s.max_cwnd_packets.val * s.mtu_bytes.val ≤ SwiftSpec.maxU64 := by
    have hchk := U64.checked_mul_bv_spec s.max_cwnd_packets s.mtu_bytes
    cases hm : U64.checked_mul s.max_cwnd_packets s.mtu_bytes with
    | none => simp [hm, core.option.Option.is_none] at hmul_none
    | some _ => rw [hm] at hchk; rw [← u64_max_val]; exact hchk.1
  obtain ⟨w_max, hwmax, hwmaxv⟩ := success (U64.mul_spec (x := s.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
    rw [q16_val, u64_max_val, SwiftSpec.maxU64]
    simp only [SwiftSpec.maxCwndPacketsBound, SwiftSpec.Q16] at hmax_le ⊢; nlinarith))
  have hwmax_eq : w_max.val = s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [hwmaxv, q16_val]
  have hwmax32 : w_max.val ≤ 2 ^ 32 := by
    rw [hwmax_eq]; simp only [SwiftSpec.maxCwndPacketsBound, SwiftSpec.Q16] at hmax_le ⊢; omega
  rw [hwmax, bind_ok] at h
  obtain ⟨hmin0, h⟩ := if_err_ok h
  obtain ⟨hmin_gt, h⟩ := if_err_ok h
  have hmin_pos : 1 ≤ s.min_cwnd_q16.val := by
    rcases Nat.eq_zero_or_pos s.min_cwnd_q16.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hmin0
    · exact e
  have hmin_le : s.min_cwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
    rw [← hwmax_eq]; exact Nat.not_lt.mp hmin_gt
  have hfs_dom :
      (s.flow_scale_ns.val = 0 ∨ (s.min_cwnd_q16.val < s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
        SwiftSpec.sqrtScale s.min_cwnd_q16.val < SwiftSpec.sqrtScale (s.max_cwnd_packets.val * SwiftSpec.Q16))) ∧
      s.ai_q16.val ≥ 1 ∧ s.ai_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
      s.beta_q16.val ≤ SwiftSpec.Q16 ∧ s.max_cut_q16.val < SwiftSpec.Q16 ∧
      s.ema_q16.val ≥ 1 ∧ s.ema_q16.val ≤ SwiftSpec.Q16 ∧
      s.rx_target.val ≥ 1 ∧ s.rx_target.val ≤ SwiftSpec.maxRxLevel ∧
      s.forward_hops = forward_hops ∧
      s.base_target_ns.val + s.hop_ns.val * s.forward_hops.val + s.flow_scale_ns.val ≤ SwiftSpec.maxU64 := by
    by_cases hfs : s.flow_scale_ns > 0#u64
    on_goal 2 => (
      simp only [hfs, ↓reduceIte] at h
      have hdom : s.flow_scale_ns.val = 0 ∨ (s.min_cwnd_q16.val < s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
          SwiftSpec.sqrtScale s.min_cwnd_q16.val < SwiftSpec.sqrtScale (s.max_cwnd_packets.val * SwiftSpec.Q16)) := by
        left; have := Nat.not_lt.mp hfs; simp at this; omega)
    on_goal 1 => (
      simp only [hfs, ↓reduceIte] at h
      obtain ⟨hmin_ge, h⟩ := if_err_ok h
      have hmin_lt : s.min_cwnd_q16.val < w_max.val := Nat.lt_of_not_ge hmin_ge
      obtain ⟨smin, hsmin, hsminv, _⟩ := sqrt_scale_refines s.min_cwnd_q16 (by omega)
      obtain ⟨smax, hsmax, hsmaxv, _⟩ := sqrt_scale_refines w_max hwmax32
      rw [hsmin, bind_ok, hsmax, bind_ok] at h
      obtain ⟨hsq_ge, h⟩ := if_err_ok h
      have hdom : s.flow_scale_ns.val = 0 ∨ (s.min_cwnd_q16.val < s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
          SwiftSpec.sqrtScale s.min_cwnd_q16.val < SwiftSpec.sqrtScale (s.max_cwnd_packets.val * SwiftSpec.Q16)) := by
        right; refine ⟨by rw [← hwmax_eq]; exact hmin_lt, ?_⟩
        rw [← hsminv, ← hwmax_eq, ← hsmaxv]; exact Nat.lt_of_not_ge hsq_ge)
    all_goals (
      rw [lift, bind_ok] at h
      obtain ⟨hai0, h⟩ := if_err_ok h
      obtain ⟨haigt, h⟩ := if_err_ok h
      rw [lift, bind_ok] at h
      obtain ⟨hbeta, h⟩ := if_err_ok h
      rw [lift, bind_ok] at h
      obtain ⟨hcut, h⟩ := if_err_ok h
      obtain ⟨hema0, h⟩ := if_err_ok h
      rw [lift, bind_ok] at h
      obtain ⟨hemagt, h⟩ := if_err_ok h
      obtain ⟨hrx0, h⟩ := if_err_ok h
      obtain ⟨hrxgt, h⟩ := if_err_ok h
      obtain ⟨hfh, h⟩ := if_err_ok h
      rw [lift, bind_ok, lift, bind_ok] at h
      cases hm1 : U64.checked_mul s.hop_ns (core.convert.num.FromU64U32.from s.forward_hops) with
      | none => rw [hm1] at h; exact False.elim (err_ne_ok _ () h)
      | some ht =>
        rw [hm1] at h; dsimp only at h
        rw [lift, bind_ok] at h
        cases ha1 : U64.checked_add s.base_target_ns ht with
        | none => rw [ha1] at h; exact False.elim (err_ne_ok _ () h)
        | some bh =>
          rw [ha1] at h; dsimp only at h
          rw [lift, bind_ok] at h
          cases ha2 : U64.checked_add bh s.flow_scale_ns with
          | none =>
            rw [ha2] at h; simp only [core.option.Option.is_none, ↓reduceIte] at h
            exact False.elim (err_ne_ok _ () h)
          | some tot =>
            have hm1s := U64.checked_mul_bv_spec s.hop_ns (core.convert.num.FromU64U32.from s.forward_hops)
            rw [hm1, core.convert.num.FromU64U32.from_val_eq] at hm1s
            have ha1s := U64.checked_add_bv_spec s.base_target_ns ht; rw [ha1] at ha1s
            have ha2s := U64.checked_add_bv_spec bh s.flow_scale_ns; rw [ha2] at ha2s
            have hai_pos : 1 ≤ s.ai_q16.val := by
              rcases Nat.eq_zero_or_pos s.ai_q16.val with e | e
              · exact absurd (UScalar.eq_of_val_eq (by rw [core.convert.num.FromU64U32.from_val_eq, e]; rfl)) hai0
              · exact e
            have hai_le : s.ai_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
              have := Nat.not_lt.mp haigt
              simpa [core.convert.num.FromU64U32.from_val_eq, hwmax_eq] using this
            have hbeta_le : s.beta_q16.val ≤ SwiftSpec.Q16 := by
              have := Nat.not_lt.mp hbeta
              simpa [core.convert.num.FromU64U32.from_val_eq, q16_val] using this
            have hcut_lt : s.max_cut_q16.val < SwiftSpec.Q16 := by
              have := Nat.lt_of_not_ge hcut
              simpa [core.convert.num.FromU64U32.from_val_eq, q16_val] using this
            have hema_pos : 1 ≤ s.ema_q16.val := by
              rcases Nat.eq_zero_or_pos s.ema_q16.val with e | e
              · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hema0
              · exact e
            have hema_le : s.ema_q16.val ≤ SwiftSpec.Q16 := by
              have := Nat.not_lt.mp hemagt
              simpa [core.convert.num.FromU64U32.from_val_eq, q16_val] using this
            have hrx_pos : 1 ≤ s.rx_target.val := by
              rcases Nat.eq_zero_or_pos s.rx_target.val with e | e
              · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hrx0
              · exact e
            have hrx_le : s.rx_target.val ≤ SwiftSpec.maxRxLevel := by
              have := Nat.not_lt.mp hrxgt; simpa [max_rx_level_val] using this
            have hfh_eq : s.forward_hops = forward_hops := by
              simp only [bne_iff_ne, ne_eq, not_not] at hfh; exact hfh
            have hsum_le : s.base_target_ns.val + s.hop_ns.val * s.forward_hops.val + s.flow_scale_ns.val ≤ SwiftSpec.maxU64 := by
              rw [← u64_max_val]; omega
            exact ⟨hdom, hai_pos, hai_le, hbeta_le, hcut_lt, hema_pos, hema_le, hrx_pos, hrx_le, hfh_eq, hsum_le⟩)
  obtain ⟨hdom, hai1, haile, hbeta, hcut, hema1, hemale, hrx1, hrxle, hfh, hsum⟩ := hfs_dom
  refine ⟨?_, hfh⟩
  have htot_le : s.total_bytes.val ≤ SwiftSpec.maxU64 := U64.le_max s.total_bytes
  have hmrto_le : s.min_rto_ns.val ≤ SwiftSpec.maxU64 := U64.le_max s.min_rto_ns
  unfold SwiftSpec.validSenderConfig
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  simp only [senderConfigOf, SenderConfig.maxCwndQ16]
  exact ⟨hstop_le, hmtu_pos, hmtu_le32, htot_pos, htot_le, hmrto_le, hmax_pos, hmax_le,
    hmul_le, hmin_pos, hmin_le, hdom, hai1, haile, hbeta, hcut, hema1, hemale, hrx1, hrxle, hsum⟩

/-- Accepted `validate_sender_config`, `validate_sender_state`, and `validate_sender_timers`
    imply `SwiftSpec.validSenderState`, `SenderInv`, `bytes_emitted ≤ total_bytes`, and exact
    timer-count invariants. -/
theorem validate_sender_state_sound (gen : image.FlowGeneratorState) (s : image.SwiftGenerator)
    (forward_hops : U32) (stop : U64) (gated : Bool)
    (tok : Option image.PacketDescriptor) (ticks : Usize) (rto_total rto_at_deadline : U64)
    (hcfg : validate.swift.validate_sender_config s forward_hops stop = ok (.Ok ()))
    (hst : validate.swift.validate_sender_state gen s stop = ok (.Ok ()))
    (htim : validate.swift.validate_sender_timers gen s gated tok ticks rto_total rto_at_deadline = ok (.Ok ())) :
    SwiftSpec.validSenderState (senderConfigOf s)
      (senderStateOf s gen.bytes_emitted gen.packets_emitted gen.next_emission.departure_time_ns
        gen.next_emission.status) stop.val = true ∧
    SenderInv s ∧
    gen.bytes_emitted.val ≤ s.total_bytes.val ∧
    (s.pacer_armed = true → ticks.val = 1) ∧
    (s.pacer_armed = false → ticks.val = 0) ∧
    (s.rto_ns.val > 0 ∧ s.snd_una.val < gen.bytes_emitted.val →
      rto_total.val = 1 ∧ rto_at_deadline.val = 1) := by
  obtain ⟨hcfg_valid, _⟩ := validate_sender_config_sound s forward_hops stop hcfg
  unfold SwiftSpec.validSenderConfig at hcfg_valid
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at hcfg_valid
  simp only [senderConfigOf, SenderConfig.maxCwndQ16] at hcfg_valid
  rcases hcfg_valid with ⟨_, hmtu_pos, _, _, _, _, hmax_pos, hmax_le, _, hmin_pos, hmin_le,
    _, _, _, hbeta, hcut, _, hemale, hrx1, _, hsum⟩
  unfold validate.swift.validate_sender_state at hst
  obtain ⟨hseq, hrem⟩ := bind_try_ok (fun _ => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]) hst
  dsimp only at hrem
  obtain ⟨hwin, hstat⟩ := bind_try_ok (fun _ => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]) hrem
  dsimp only at hstat
  -- 1. Sequence invariants from `validate_sender_sequences`
  unfold validate.swift.validate_sender_sequences at hseq
  obtain ⟨hbe_gt, hseq⟩ := if_err_ok hseq
  have hbe_le : gen.bytes_emitted.val ≤ s.total_bytes.val := Nat.not_lt.mp hbe_gt
  rw [lift, bind_ok, lift, bind_ok] at hseq
  obtain ⟨raw_b, hraw_b, hraw_bv⟩ := success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from gen.packets_emitted)
    (y := core.convert.num.FromU128U64.from s.mtu_bytes) (by
      rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq, u128_max_val]
      have h1 : gen.packets_emitted.val ≤ 2 ^ 64 - 1 := U64.le_max gen.packets_emitted
      have h2 : s.mtu_bytes.val ≤ 2 ^ 64 - 1 := U64.le_max s.mtu_bytes
      have : (2 ^ 64 - 1) * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by decide
      nlinarith))
  rw [hraw_b, bind_ok, lift, bind_ok] at hseq
  let exp_b := if raw_b < core.convert.num.FromU128U64.from s.total_bytes then raw_b
    else core.convert.num.FromU128U64.from s.total_bytes
  have hexp_ok : (if raw_b < core.convert.num.FromU128U64.from s.total_bytes then ok raw_b
      else ok (core.convert.num.FromU128U64.from s.total_bytes)) = ok exp_b := by
    dsimp only [exp_b]; split <;> rfl
  have hexp_val : exp_b.val = min (gen.packets_emitted.val * s.mtu_bytes.val) s.total_bytes.val := by
    dsimp only [exp_b]; split
    · rename_i hlt
      have : raw_b.val < s.total_bytes.val := by
        simpa [core.convert.num.FromU128U64.from_val_eq] using hlt
      rw [hraw_bv, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq] at this ⊢
      omega
    · rename_i hge
      have : s.total_bytes.val ≤ raw_b.val := by
        have := Nat.not_lt.mp hge; simpa [core.convert.num.FromU128U64.from_val_eq] using this
      rw [hraw_bv, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq] at this
      rw [core.convert.num.FromU128U64.from_val_eq]; omega
  rw [hexp_ok, bind_ok, lift, bind_ok] at hseq
  obtain ⟨hbe_eq, hseq⟩ := if_err_ok hseq
  obtain ⟨huna_gt, hseq⟩ := if_err_ok hseq
  obtain ⟨hnp_gt, hseq⟩ := if_err_ok hseq
  rw [aligned_refines, bind_ok] at hseq
  obtain ⟨hal_una, hseq⟩ := if_else_err_ok hseq
  rw [aligned_refines, bind_ok] at hseq
  obtain ⟨hal_np, hseq⟩ := if_else_err_ok hseq
  rw [aligned_refines, bind_ok] at hseq
  obtain ⟨hal_be, _⟩ := if_else_err_ok hseq
  have hbe_exp : gen.bytes_emitted.val = min (gen.packets_emitted.val * s.mtu_bytes.val) s.total_bytes.val := by
    simp only [bne_iff_ne, ne_eq, not_not] at hbe_eq
    have := congrArg UScalar.val hbe_eq
    rw [core.convert.num.FromU128U64.from_val_eq, hexp_val] at this; exact this
  have huna_le_np : s.snd_una.val ≤ s.next_psn.val := Nat.not_lt.mp huna_gt
  have hnp_le_be : s.next_psn.val ≤ gen.bytes_emitted.val := Nat.not_lt.mp hnp_gt
  -- 2. Window invariants from `validate_sender_windows`
  unfold validate.swift.validate_sender_windows at hwin
  obtain ⟨w_max, hwmax, hwmaxv⟩ := success (U64.mul_spec (x := s.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
    rw [q16_val, u64_max_val, SwiftSpec.maxU64]
    simp only [SwiftSpec.maxCwndPacketsBound, SwiftSpec.Q16] at hmax_le ⊢; nlinarith))
  have hwmax_eq : w_max.val = s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [hwmaxv, q16_val]
  obtain ⟨eff, heff, heffv⟩ := effective_cwnd_q16_refines s gen.bytes_emitted gen.packets_emitted
    gen.next_emission.departure_time_ns gen.next_emission.status
  obtain ⟨hrto_pair, hwin⟩ := if_err_ok hwin
  have hrto_iff : s.min_rto_ns.val = 0 ↔ s.rto_ns.val = 0 := by
    simp only [bne_iff_ne, ne_eq, not_not] at hrto_pair
    constructor <;> intro hz
    · have : decide (s.min_rto_ns = 0#u64) = true := decide_eq_true (UScalar.eq_of_val_eq (by rw [hz]; rfl))
      rw [hrto_pair] at this; rw [of_decide_eq_true this]; rfl
    · have : decide (s.rto_ns = 0#u64) = true := decide_eq_true (UScalar.eq_of_val_eq (by rw [hz]; rfl))
      rw [← hrto_pair] at this; rw [of_decide_eq_true this]; rfl
  have ⟨hrto_ord, hfl', hfh', hnl', hnh', hdir', hfm', hnm', hls', hsamp_ok, hipg_ok⟩ :
      (s.min_rto_ns.val = 0 ∨ s.min_rto_ns.val ≤ s.rto_ns.val) ∧
      s.min_cwnd_q16.val ≤ s.fcwnd_q16.val ∧ s.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
      s.min_cwnd_q16.val ≤ s.ncwnd_q16.val ∧ s.ncwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
      s.ncwnd_direction.val ≤ 1 ∧
      s.fabric_marker_ns.val ≤ SwiftSpec.maxSwiftTimeNs ∧
      s.nic_marker_ns.val ≤ SwiftSpec.maxSwiftTimeNs ∧
      s.last_send_ns.val ≤ SwiftSpec.maxSwiftTimeNs ∧
      (s.has_sample = true ∨ (s.smoothed_rtt_ns.val = 0 ∧ s.smoothed_delay_ns.val = 0 ∧ s.inter_packet_gap_ns.val = 0)) ∧
      (SwiftSpec.effectiveCwndQ16 (senderStateOf s gen.bytes_emitted gen.packets_emitted gen.next_emission.departure_time_ns gen.next_emission.status) < SwiftSpec.Q16 ∨
        s.inter_packet_gap_ns.val = 0) := by
    by_cases hmr : s.min_rto_ns > 0#u64
    on_goal 2 => (
      simp only [hmr, ↓reduceIte] at hwin
      have hrto_ord : s.min_rto_ns.val = 0 ∨ s.min_rto_ns.val ≤ s.rto_ns.val := by
        left; have := Nat.not_lt.mp hmr; simp at this; omega)
    on_goal 1 => (
      simp only [hmr, ↓reduceIte] at hwin
      obtain ⟨hrlt, hwin⟩ := if_err_ok hwin
      have hrto_ord : s.min_rto_ns.val = 0 ∨ s.min_rto_ns.val ≤ s.rto_ns.val :=
        Or.inr (Nat.not_lt.mp hrlt))
    all_goals (
      rw [hwmax, bind_ok] at hwin
      obtain ⟨hfl, hwin⟩ := if_err_ok hwin
      obtain ⟨hfh, hwin⟩ := if_err_ok hwin
      obtain ⟨hnl, hwin⟩ := if_err_ok hwin
      obtain ⟨hnh, hwin⟩ := if_err_ok hwin
      obtain ⟨hdir, hwin⟩ := if_err_ok hwin
      rw [swift_max_time_ns_ok, bind_ok] at hwin
      obtain ⟨hfm, hwin⟩ := if_err_ok hwin
      obtain ⟨hnm, hwin⟩ := if_err_ok hwin
      obtain ⟨hls, hwin⟩ := if_err_ok hwin
      have hfl' : s.min_cwnd_q16.val ≤ s.fcwnd_q16.val := Nat.not_lt.mp hfl
      have hfh' : s.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [← hwmax_eq]; exact Nat.not_lt.mp hfh
      have hnl' : s.min_cwnd_q16.val ≤ s.ncwnd_q16.val := Nat.not_lt.mp hnl
      have hnh' : s.ncwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [← hwmax_eq]; exact Nat.not_lt.mp hnh
      have hdir' : s.ncwnd_direction.val ≤ 1 := by have := Nat.not_lt.mp hdir; simpa [nic_dec_val] using this
      have hfm' : s.fabric_marker_ns.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp hfm
      have hnm' : s.nic_marker_ns.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp hnm
      have hls' : s.last_send_ns.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp hls
      cases hsamp : s.has_sample
      · simp only [hsamp, Bool.false_eq_true, ↓reduceIte] at hwin
        obtain ⟨hsr, hwin⟩ := if_err_ok hwin
        obtain ⟨hsd, hwin⟩ := if_err_ok hwin
        obtain ⟨hip, _⟩ := if_err_ok hwin
        simp only [bne_iff_ne, ne_eq, not_not] at hsr hsd hip
        exact ⟨hrto_ord, hfl', hfh', hnl', hnh', hdir', hfm', hnm', hls',
          Or.inr ⟨by rw [hsr]; rfl, by rw [hsd]; rfl, by rw [hip]; rfl⟩,
          Or.inr (by rw [hip]; rfl)⟩
      · simp only [hsamp, ↓reduceIte, heff, bind_ok] at hwin
        refine ⟨hrto_ord, hfl', hfh', hnl', hnh', hdir', hfm', hnm', hls', Or.inl rfl, ?_⟩
        by_cases hge : eff ≥ swift.SWIFT_Q16
        · simp only [hge, ↓reduceIte] at hwin
          obtain ⟨hip, _⟩ := if_err_ok hwin
          simp only [bne_iff_ne, ne_eq, not_not] at hip
          exact Or.inr (by rw [hip]; rfl)
        · have hlt : eff.val < SwiftSpec.Q16 := by have := Nat.lt_of_not_ge hge; simpa [q16_val] using this
          rw [heffv] at hlt; exact Or.inl hlt)
  -- 3. Status invariants from `validate_sender_status`
  unfold validate.swift.validate_sender_status at hstat
  have hfin_iff : ∀ h1 : (decide (gen.next_emission.status = .Finished) != decide (s.snd_una = s.total_bytes)) = false,
      statusOf gen.next_emission.status = .finished ↔ s.snd_una.val = s.total_bytes.val := by
    intro h1
    have h1' : decide (gen.next_emission.status = .Finished) = decide (s.snd_una = s.total_bytes) := by
      cases ha : decide (gen.next_emission.status = .Finished) <;>
        cases hb : decide (s.snd_una = s.total_bytes) <;>
        simp only [ha, hb, bne_self_eq_false, Bool.bne_false, Bool.false_bne, reduceCtorEq] at h1 ⊢
    have hst_fin : (gen.next_emission.status = .Finished) ↔ (statusOf gen.next_emission.status = .finished) := by
      cases gen.next_emission.status <;> simp [statusOf]
    have huna_eq : (s.snd_una = s.total_bytes) ↔ (s.snd_una.val = s.total_bytes.val) :=
      ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
    rw [← hst_fin, ← huna_eq]
    exact ⟨fun h => of_decide_eq_true (h1' ▸ decide_eq_true h),
           fun h => of_decide_eq_true (h1'.symm ▸ decide_eq_true h)⟩
  have ⟨hretx_ok, hpp_ok, hfin_ok, hstop_ok⟩ :
      (if s.in_retransmit then s.retransmit_count.val ≥ 1 else s.retransmit_count.val = 0) ∧
      (s.pacer_armed = false ∨ s.pause_parked = false) ∧
      (statusOf gen.next_emission.status = .finished ↔ s.snd_una.val = s.total_bytes.val) ∧
      (statusOf gen.next_emission.status ≠ .stopped ∨ (s.pacer_armed = false ∧ gen.next_emission.departure_time_ns.val > stop.val)) := by
    cases hir : s.in_retransmit
    on_goal 1 => (
      rw [hir] at hstat
      simp only [Bool.false_eq_true, ↓reduceIte] at hstat
      obtain ⟨hrc, hstat⟩ := if_err_ok hstat
      simp only [bne_iff_ne, ne_eq, not_not] at hrc
      have hretx_ok : if false = true then s.retransmit_count.val ≥ 1 else s.retransmit_count.val = 0 := by
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hrc]; rfl)
    on_goal 2 => (
      rw [hir] at hstat
      simp only [↓reduceIte] at hstat
      obtain ⟨hrc, hstat⟩ := if_err_ok hstat
      have hretx_ok : if true = true then s.retransmit_count.val ≥ 1 else s.retransmit_count.val = 0 := by
        simp only [↓reduceIte]
        rcases Nat.eq_zero_or_pos s.retransmit_count.val with e | e
        · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hrc
        · exact e)
    all_goals (
      refine ⟨hretx_ok, ?_⟩
      cases harm : s.pacer_armed <;> simp only [harm, Bool.false_eq_true, ↓reduceIte] at hstat
      · rw [gen_status_eq_iff, bind_ok] at hstat
        obtain ⟨hfeq, hstat⟩ := if_err_ok hstat
        rw [gen_status_eq_iff, bind_ok] at hstat
        refine ⟨Or.inl rfl, hfin_iff (by simpa using hfeq), ?_⟩
        cases hgst : gen.next_emission.status <;> simp only [hgst, statusOf] at hstat ⊢
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · simp only [decide_true, ↓reduceIte] at hstat
          obtain ⟨hdep, _⟩ := if_err_ok hstat
          exact Or.inr ⟨trivial, Nat.lt_of_not_ge hdep⟩
      · cases hpark : s.pause_parked
        · simp only [hpark, Bool.false_eq_true, ↓reduceIte] at hstat
          rw [gen_status_eq_iff, bind_ok] at hstat
          obtain ⟨hfeq, hstat⟩ := if_err_ok hstat
          rw [gen_status_eq_iff, bind_ok] at hstat
          refine ⟨Or.inr rfl, hfin_iff (by simpa using hfeq), ?_⟩
          cases hgst : gen.next_emission.status <;> simp only [hgst, statusOf] at hstat ⊢
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · exact Or.inl (by decide)
          · simp only [decide_true, ↓reduceIte] at hstat
            exact False.elim (err_ne_ok _ () hstat)
        · simp only [hpark, ↓reduceIte] at hstat
          exact False.elim (err_ne_ok _ () hstat))
  -- 4. Timer invariants from `validate_sender_timers`
  unfold validate.swift.validate_sender_timers at htim
  cases tok with
  | none => exact False.elim (err_ne_ok _ () htim)
  | some token =>
    dsimp only at htim
    rw [bind_eq_ok_iff] at htim; obtain ⟨_, _, htim⟩ := htim
    obtain ⟨_, htim⟩ := if_err_ok htim
    rw [bind_eq_ok_iff] at htim; obtain ⟨_, _, htim⟩ := htim
    obtain ⟨_, htim⟩ := if_else_err_ok htim
    obtain ⟨_, htim⟩ := if_err_ok htim
    obtain ⟨_, htim⟩ := if_err_ok htim
    rw [bind_eq_ok_iff] at htim; obtain ⟨_, _, htim⟩ := htim
    obtain ⟨_, htim⟩ := if_err_ok htim
    have ⟨ht1, ht0, hrdl_ok, hrto_cnt⟩ :
        (s.pacer_armed = true → ticks.val = 1) ∧
        (s.pacer_armed = false → ticks.val = 0) ∧
        (if s.rto_ns.val > 0 ∧ s.snd_una.val < gen.bytes_emitted.val then s.rto_deadline_ns.val ≤ SwiftSpec.maxU64
         else s.rto_deadline_ns.val = 0) ∧
        (s.rto_ns.val > 0 ∧ s.snd_una.val < gen.bytes_emitted.val → rto_total.val = 1 ∧ rto_at_deadline.val = 1) := by
      cases harm : s.pacer_armed
      on_goal 1 => (
        simp only [harm, Bool.false_eq_true, ↓reduceIte] at htim
        obtain ⟨htk, htim⟩ := if_err_ok htim
        simp only [bne_iff_ne, ne_eq, not_not] at htk
        have ht1 : false = true → ticks.val = 1 := fun hc => by cases hc
        have ht0 : false = false → ticks.val = 0 := fun _ => by rw [htk]; rfl)
      on_goal 2 => (
        simp only [harm, ↓reduceIte] at htim
        obtain ⟨htk, htim⟩ := if_err_ok htim
        simp only [bne_iff_ne, ne_eq, not_not] at htk
        have ht1 : true = true → ticks.val = 1 := fun _ => by rw [htk]; rfl
        have ht0 : true = false → ticks.val = 0 := fun hc => by cases hc)
      all_goals (
        refine ⟨ht1, ht0, ?_⟩
        by_cases hr0 : s.rto_ns = 0#u64
        · have hr0' : s.rto_ns.val = 0 := by rw [hr0]; rfl
          simp only [hr0, ↓reduceIte] at htim
          obtain ⟨_, htim⟩ := if_err_ok htim
          obtain ⟨hrdl, _⟩ := if_err_ok htim
          simp only [bne_iff_ne, ne_eq, not_not] at hrdl
          exact ⟨by simp [hr0', hrdl], fun h => absurd h.1 (by omega)⟩
        · have hrpos : 0 < s.rto_ns.val := by
            rcases Nat.eq_zero_or_pos s.rto_ns.val with e | e
            · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hr0
            · exact e
          simp only [hr0, ↓reduceIte] at htim
          by_cases heq : s.snd_una = gen.bytes_emitted
          · have heq' : s.snd_una.val = gen.bytes_emitted.val := by rw [heq]
            simp only [heq, ↓reduceIte] at htim
            obtain ⟨_, htim⟩ := if_err_ok htim
            obtain ⟨hrdl, _⟩ := if_err_ok htim
            simp only [bne_iff_ne, ne_eq, not_not] at hrdl
            exact ⟨by simp [heq', hrdl], fun h => absurd h.2 (by omega)⟩
          · have hlt : s.snd_una.val < gen.bytes_emitted.val := by
              have : s.snd_una.val ≠ gen.bytes_emitted.val := fun e => heq (UScalar.eq_of_val_eq e)
              omega
            simp only [heq, ↓reduceIte] at htim
            obtain ⟨hrt1, htim⟩ := if_err_ok htim
            obtain ⟨hrad1, _⟩ := if_err_ok htim
            simp only [bne_iff_ne, ne_eq, not_not] at hrt1 hrad1
            exact ⟨by simp only [hrpos, hlt, and_self, ↓reduceIte]; exact U64.le_max s.rto_deadline_ns,
              fun _ => ⟨by rw [hrt1]; rfl, by rw [hrad1]; rfl⟩⟩)
    have hinv : SenderInv s :=
      { mtu_pos := hmtu_pos, max_cwnd_pos := hmax_pos, max_cwnd_bound := hmax_le,
        min_cwnd_pos := hmin_pos, min_le_max := hmin_le,
        fcwnd_lo := hfl', fcwnd_hi := hfh', ncwnd_lo := hnl', ncwnd_hi := hnh',
        beta_le := hbeta, max_cut_lt := hcut, ema_le := hemale, rx_target_pos := hrx1,
        target_sum := hsum, dir_valid := hdir', una_le_next := huna_le_np,
        next_le_total := hnp_le_be.trans hbe_le }
    refine ⟨?_, hinv, hbe_le, ht1, ht0, hrto_cnt⟩
    unfold SwiftSpec.validSenderState
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
    simp only [senderConfigOf, senderStateOf, SenderConfig.maxCwndQ16]
    have hinv_rto : s.rto_ns.val ≤ SwiftSpec.maxU64 := U64.le_max s.rto_ns
    have hpp_bool : ((!s.pacer_armed) = true ∨ (!s.pause_parked) = true) := by
      rcases hpp_ok with h | h <;> simp [h]
    have hrdl_bool : (if s.rto_ns.val > 0 ∧ s.snd_una.val < gen.bytes_emitted.val then
        decide (s.rto_deadline_ns.val ≤ SwiftSpec.maxU64) else decide (s.rto_deadline_ns.val = 0)) = true := by
      by_cases hc : s.rto_ns.val > 0 ∧ s.snd_una.val < gen.bytes_emitted.val
      · simp only [hc, and_self, ↓reduceIte, decide_eq_true_eq] at hrdl_ok ⊢; exact hrdl_ok
      · simp only [hc, and_self, ↓reduceIte, decide_eq_true_eq] at hrdl_ok ⊢; exact hrdl_ok
    have hretx_bool : (if s.in_retransmit = true then decide (s.retransmit_count.val ≥ 1)
        else decide (s.retransmit_count.val = 0)) = true := by
      cases h : s.in_retransmit
      · simp only [h, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hretx_ok ⊢; exact hretx_ok
      · simp only [h, ↓reduceIte, decide_eq_true_eq] at hretx_ok ⊢; exact hretx_ok
    have hstop_bool : statusOf gen.next_emission.status ≠ .stopped ∨
        (!s.pacer_armed) = true ∧ gen.next_emission.departure_time_ns.val > stop.val := by
      rcases hstop_ok with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by simp [h2], h3⟩
    exact ⟨huna_le_np, hnp_le_be, hbe_le, hbe_exp,
      by rw [hal_una], by rw [hal_np], by rw [hal_be], hrto_iff, hrto_ord, hinv_rto,
      hrdl_bool, hfl', hfh', hnl', hnh', hfm', hnm', hls', hsamp_ok,
      by simpa [senderStateOf] using hipg_ok, hretx_bool, hpp_bool, hfin_ok, hstop_bool⟩

/-- Helper relating `sumBytes` over `a ++ [x]`. -/
private theorem sumBytes_append_singleton (rs : List SwiftSpec.RxReservation) (x : SwiftSpec.RxReservation) :
    SwiftSpec.sumBytes (rs ++ [x]) = SwiftSpec.sumBytes rs + x.bytes := by
  unfold SwiftSpec.sumBytes
  simp [List.foldl_append]

private theorem strictFinishes_append_singleton (rs : List SwiftSpec.RxReservation) (x : SwiftSpec.RxReservation)
    (hs : SwiftSpec.strictFinishes rs = true)
    (hlast : ∀ l, rs.getLast? = some l → l.finishNs < x.finishNs) :
    SwiftSpec.strictFinishes (rs ++ [x]) = true := by
  induction rs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, SwiftSpec.strictFinishes, Bool.and_true,
        decide_eq_true_eq]
      exact hlast a (by simp)
    | cons b tail =>
      simp only [SwiftSpec.strictFinishes, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [List.cons_append, SwiftSpec.strictFinishes, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hs.1, ih hs.2 ?_⟩
      intro l hl; exact hlast l (by simpa using hl)

/-- Induction lemma for `validate_receiver_ring_loop`: when it terminates with `ring_err = 0`,
    every active slot in `[i, len)` has positive bytes and strictly increasing finish times,
    every inactive slot in `[max i len, cap)` is zero, and `(sum', prev')` matches the prefix. -/
private theorem validate_receiver_ring_loop_sound
    (v : alloc.vec.Vec image.SwiftRxReservation) (cap len head : Usize)
    (hcap : cap.val = v.val.length) (hcap_pos : 0 < cap.val) (hcap_bound : cap.val ≤ SwiftSpec.maxRxPacketsBound)
    (hhead : head.val < cap.val) (hlen : len.val ≤ cap.val) :
    ∀ rem (i : Usize) (sum_b prev_f sum_out prev_out : U64),
      i.val + rem = cap.val →
      validate.swift.validate_receiver_ring_loop v cap len head sum_b prev_f 0#u8 i =
        ok (sum_out, prev_out, 0#u8) →
      let prefixEntries (k : Nat) : List SwiftSpec.RxReservation :=
        (List.range k).map fun j => rxResOf (v.val[(head.val + j) % cap.val]?.getD ⟨0#u64, 0#u64⟩)
      (i.val ≤ len.val →
        sum_b.val = SwiftSpec.sumBytes (prefixEntries i.val) →
        (prefixEntries i.val).all (fun x => x.bytes > 0 && x.finishNs ≤ SwiftSpec.maxU64) = true →
        SwiftSpec.strictFinishes (prefixEntries i.val) = true →
        (i.val > 0 → (prefixEntries i.val).getLast? = some ⟨prev_f.val, ((prefixEntries i.val).getLast?.getD ⟨0, 0⟩).bytes⟩) →
        sum_out.val = SwiftSpec.sumBytes (prefixEntries len.val) ∧
        (prefixEntries len.val).all (fun x => x.bytes > 0 && x.finishNs ≤ SwiftSpec.maxU64) = true ∧
        SwiftSpec.strictFinishes (prefixEntries len.val) = true ∧
        (len.val > 0 → ∀ l, (prefixEntries len.val).getLast? = some l → l.finishNs = prev_out.val)) ∧
      (∀ j, i.val ≤ j → len.val ≤ j → j < cap.val →
        let e := v.val[(head.val + j) % cap.val]?.getD ⟨0#u64, 0#u64⟩
        e.finish_ns = 0#u64 ∧ e.bytes = 0#u64) := by
  intro rem
  induction rem with
  | zero =>
    intro i sum_b prev_f sum_out prev_out hi hloop
    rw [validate.swift.validate_receiver_ring_loop.eq_def] at hloop
    have hnot : ¬ (i < cap) := by intro hc; have : i.val < cap.val := hc; omega
    simp only [hnot, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hloop
    obtain ⟨hsum_eq, hprev_eq, _⟩ := hloop
    subst hsum_eq; subst hprev_eq
    refine ⟨?_, fun j h1 _ h3 => by omega⟩
    intro hile hsb hall hsf hlast
    have heq : i.val = len.val := by omega
    rw [← heq]
    refine ⟨hsb, hall, hsf, ?_⟩
    intro hpos l hl
    have := hlast hpos
    rw [hl] at this
    exact congrArg RxReservation.finishNs (Option.some.inj this)
  | succ r ih =>
    intro i sum_b prev_f sum_out prev_out hi hloop
    rw [validate.swift.validate_receiver_ring_loop.eq_def] at hloop
    have hlt : i < cap := by show i.val < cap.val; omega
    have hhi_ok : head.val + i.val ≤ Usize.max := by
      have := usize_max_ge_u32; simp only [SwiftSpec.maxRxPacketsBound] at hcap_bound; omega
    obtain ⟨hi1, hhi1, hhi1v⟩ := success (Usize.add_spec (x := head) (y := i) hhi_ok)
    obtain ⟨slot, hslot, hslotv⟩ := success (Usize.rem_spec hi1 (y := cap) (by omega))
    have hslot_eq : slot.val = (head.val + i.val) % cap.val := by rw [hslotv, hhi1v]
    have hslot_lt : slot.val < v.val.length := by rw [← hcap, hslot_eq]; exact Nat.mod_lt _ hcap_pos
    obtain ⟨entry, hentry_idx, hentryv⟩ := vec_index_ok v slot hslot_lt
    have hentry_get : v.val[(head.val + i.val) % cap.val]?.getD ⟨0#u64, 0#u64⟩ = entry := by
      rw [← hslot_eq, List.getElem?_eq_getElem hslot_lt, Option.getD_some, hentryv]
    obtain ⟨i1, hi1_ok, hi1v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      have := usize_max_ge_u32; simp only [SwiftSpec.maxRxPacketsBound] at hcap_bound; simp; omega))
    have hi1_eq : i1.val = i.val + 1 := by simpa using hi1v
    -- Helper: once `ring_err ≠ 0`, the loop never resets `ring_err` back to `0`.
    have herr_sticky : ∀ rem' (k : Usize) (sb pf so po : U64) (e : U8),
        k.val + rem' = cap.val → e ≠ 0#u8 →
        validate.swift.validate_receiver_ring_loop v cap len head sb pf e k ≠ ok (so, po, 0#u8) := by
      intro rem'
      induction rem' with
      | zero =>
        intro k sb pf so po e hk he hc
        rw [validate.swift.validate_receiver_ring_loop.eq_def] at hc
        have hnk : ¬ (k < cap) := by intro h; have : k.val < cap.val := h; omega
        simp only [hnk, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hc
        exact he hc.2.2
      | succ r' ih' =>
        intro k sb pf so po e hk he hc
        rw [validate.swift.validate_receiver_ring_loop.eq_def] at hc
        have hkl : k < cap := by show k.val < cap.val; omega
        obtain ⟨k1, hk1, hk1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by
          have := usize_max_ge_u32; simp only [SwiftSpec.maxRxPacketsBound] at hcap_bound; simp; omega))
        simp only [hkl, he, ↓reduceIte] at hc
        rw [bind_ok_triple, hk1, bind_ok] at hc
        exact ih' k1 sb pf so po e (by simp at hk1v; omega) he hc
    simp only [hlt, ↓reduceIte, hhi1, hslot, hentry_idx, bind_ok] at hloop
    by_cases hilen : i < len
    · have hilen' : i.val < len.val := hilen
      simp only [hilen, ↓reduceIte] at hloop
      by_cases heb0 : entry.bytes = 0#u64
      · simp only [heb0, ↓reduceIte] at hloop
        rw [bind_ok_triple, hi1_ok, bind_ok] at hloop
        exact absurd hloop (herr_sticky r i1 sum_b prev_f sum_out prev_out 1#u8 (by omega) (by decide))
      · have heb_pos : 0 < entry.bytes.val := by
          rcases Nat.eq_zero_or_pos entry.bytes.val with e | e
          · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) heb0
          · exact e
        simp only [heb0, ↓reduceIte] at hloop
        have hstep_add :
            (i.val > 0 → prev_f.val < entry.finish_ns.val) ∧
            ∃ next_sum : U64, next_sum.val = sum_b.val + entry.bytes.val ∧
              validate.swift.validate_receiver_ring_loop v cap len head next_sum entry.finish_ns 0#u8 i1 =
                ok (sum_out, prev_out, 0#u8) := by
          by_cases hi0 : i > 0#usize
          · have hi0' : 0 < i.val := hi0
            simp only [hi0, ↓reduceIte] at hloop
            by_cases hfin_le : entry.finish_ns ≤ prev_f
            · simp only [hfin_le, ↓reduceIte] at hloop
              rw [bind_ok_triple, hi1_ok, bind_ok] at hloop
              exact absurd hloop (herr_sticky r i1 sum_b prev_f sum_out prev_out 2#u8 (by omega) (by decide))
            · have hfin_lt : prev_f.val < entry.finish_ns.val := Nat.lt_of_not_ge hfin_le
              simp only [hfin_le, ↓reduceIte, lift, bind_ok] at hloop
              cases hca : U64.checked_add sum_b entry.bytes with
              | none =>
                rw [hca] at hloop; dsimp only at hloop
                rw [bind_ok_pair, bind_ok_triple, hi1_ok, bind_ok] at hloop
                exact absurd hloop (herr_sticky r i1 sum_b entry.finish_ns sum_out prev_out 3#u8 (by omega) (by decide))
              | some ns =>
                have hcas := U64.checked_add_bv_spec sum_b entry.bytes; rw [hca] at hcas
                rw [hca] at hloop; dsimp only at hloop
                rw [bind_ok_pair, bind_ok_triple, hi1_ok, bind_ok] at hloop
                exact ⟨fun _ => hfin_lt, ns, hcas.2.1, hloop⟩
          · have hi0' : i.val = 0 := by have := Nat.not_lt.mp hi0; simp at this; omega
            simp only [hi0, ↓reduceIte, lift, bind_ok] at hloop
            cases hca : U64.checked_add sum_b entry.bytes with
            | none =>
              rw [hca] at hloop; dsimp only at hloop
              rw [bind_ok_pair, bind_ok_triple, hi1_ok, bind_ok] at hloop
              exact absurd hloop (herr_sticky r i1 sum_b entry.finish_ns sum_out prev_out 3#u8 (by omega) (by decide))
            | some ns =>
              have hcas := U64.checked_add_bv_spec sum_b entry.bytes; rw [hca] at hcas
              rw [hca] at hloop; dsimp only at hloop
              rw [bind_ok_pair, bind_ok_triple, hi1_ok, bind_ok] at hloop
              exact ⟨fun hc => by omega, ns, hcas.2.1, hloop⟩
        obtain ⟨hinc, ns, hnsv, hloop'⟩ := hstep_add
        obtain ⟨ih_act, ih_inact⟩ := ih i1 ns entry.finish_ns sum_out prev_out (by omega) hloop'
        refine ⟨?_, fun j hj1 hj2 hj3 => ih_inact j (by omega) hj2 hj3⟩
        intro _ hsb hall hsf hlast
        have hpref_succ : (List.range i1.val).map (fun j => rxResOf (v.val[(head.val + j) % cap.val]?.getD ⟨0#u64, 0#u64⟩)) =
            ((List.range i.val).map fun j => rxResOf (v.val[(head.val + j) % cap.val]?.getD ⟨0#u64, 0#u64⟩)) ++ [rxResOf entry] := by
          rw [hi1_eq, List.range_succ, List.map_append, List.map_cons, List.map_nil, hentry_get]
        apply ih_act (by omega)
        · dsimp only; rw [hpref_succ, sumBytes_append_singleton, ← hsb, hnsv]; rfl
        · dsimp only; rw [hpref_succ, List.all_append, hall]
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.and_eq_true,
            decide_eq_true_eq, rxResOf]
          exact ⟨heb_pos, U64.le_max entry.finish_ns⟩
        · dsimp only; rw [hpref_succ]
          apply strictFinishes_append_singleton _ _ hsf
          intro l hl
          cases hiz : i.val with
          | zero => simp [hiz] at hl
          | succ k =>
            have hlast' := hlast (by omega)
            rw [hl] at hlast'
            have hfeq : l.finishNs = prev_f.val :=
              congrArg RxReservation.finishNs (Option.some.inj hlast')
            rw [hfeq]; exact hinc (by omega)
        · intro _
          dsimp only; rw [hpref_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp [rxResOf]
    · have hige : len.val ≤ i.val := Nat.not_lt.mp hilen
      simp only [hilen, ↓reduceIte] at hloop
      by_cases hf0 : entry.finish_ns != 0#u64
      · simp only [hf0, ↓reduceIte] at hloop
        rw [bind_ok, bind_ok_triple, hi1_ok, bind_ok] at hloop
        exact absurd hloop (herr_sticky r i1 sum_b prev_f sum_out prev_out 4#u8 (by omega) (by decide))
      · by_cases hb0 : entry.bytes != 0#u64
        · simp only [hf0, hb0, Bool.false_eq_true, ↓reduceIte] at hloop
          rw [bind_ok, bind_ok_triple, hi1_ok, bind_ok] at hloop
          exact absurd hloop (herr_sticky r i1 sum_b prev_f sum_out prev_out 4#u8 (by omega) (by decide))
        · simp only [bne_iff_ne, ne_eq, not_not] at hf0 hb0
          simp only [hf0, hb0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hloop
          rw [bind_ok, bind_ok_triple, hi1_ok, bind_ok] at hloop
          obtain ⟨ih_act, ih_inact⟩ := ih i1 sum_b prev_f sum_out prev_out (by omega) hloop
          refine ⟨?_, ?_⟩
          · intro hile hsb hall hsf hlast
            have hlen_eq : i.val = len.val := by omega
            have heq_out : sum_out = sum_b ∧ prev_out = prev_f := by
              have hconst : ∀ rem' (k : Usize) (sb pf so po : U64),
                  k.val + rem' = cap.val → len.val ≤ k.val →
                  validate.swift.validate_receiver_ring_loop v cap len head sb pf 0#u8 k = ok (so, po, 0#u8) →
                  so = sb ∧ po = pf := by
                intro rem'
                induction rem' with
                | zero =>
                  intro k sb pf so po hk _ hc
                  rw [validate.swift.validate_receiver_ring_loop.eq_def] at hc
                  have hnk : ¬ (k < cap) := by intro h; have : k.val < cap.val := h; omega
                  simp only [hnk, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hc
                  exact ⟨hc.1.symm, hc.2.1.symm⟩
                | succ r' ih' =>
                  intro k sb pf so po hk hkle hc
                  rw [validate.swift.validate_receiver_ring_loop.eq_def] at hc
                  have hkl : k < cap := by show k.val < cap.val; omega
                  obtain ⟨kh, hkh, _⟩ := success (Usize.add_spec (x := head) (y := k) (by
                    have := usize_max_ge_u32; simp only [SwiftSpec.maxRxPacketsBound] at hcap_bound; omega))
                  obtain ⟨sl, hsl, hslv⟩ := success (Usize.rem_spec kh (y := cap) (by omega))
                  have hsl_lt : sl.val < v.val.length := by rw [← hcap, hslv]; exact Nat.mod_lt _ hcap_pos
                  obtain ⟨en, hen_idx, _⟩ := vec_index_ok v sl hsl_lt
                  obtain ⟨k1, hk1, hk1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by
                    have := usize_max_ge_u32; simp only [SwiftSpec.maxRxPacketsBound] at hcap_bound; simp; omega))
                  have hnotlt : ¬ (k < len) := by intro h; have : k.val < len.val := h; omega
                  simp only [hkl, hnotlt, ↓reduceIte, hkh, hsl, hen_idx, bind_ok] at hc
                  by_cases h1 : en.finish_ns != 0#u64
                  · simp only [h1, ↓reduceIte] at hc
                    rw [bind_ok, bind_ok_triple, hk1, bind_ok] at hc
                    exact absurd hc (herr_sticky r' k1 sb pf so po 4#u8 (by simp at hk1v; omega) (by decide))
                  · by_cases h2 : en.bytes != 0#u64
                    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hc
                      rw [bind_ok, bind_ok_triple, hk1, bind_ok] at hc
                      exact absurd hc (herr_sticky r' k1 sb pf so po 4#u8 (by simp at hk1v; omega) (by decide))
                    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hc
                      rw [bind_ok, bind_ok_triple, hk1, bind_ok] at hc
                      exact ih' k1 sb pf so po (by simp at hk1v; omega) (by simp at hk1v; omega) hc
              exact hconst r i1 sum_b prev_f sum_out prev_out (by omega) (by omega) hloop
            rw [← hlen_eq, heq_out.1, heq_out.2]
            refine ⟨hsb, hall, hsf, ?_⟩
            intro hpos l hl
            have := hlast hpos; rw [hl] at this
            exact congrArg RxReservation.finishNs (Option.some.inj this)
          · intro j hj1 hj2 hj3
            by_cases hjeq : j = i.val
            · subst hjeq; simp only [hentry_get]; exact ⟨hf0, hb0⟩
            · exact ih_inact j (by omega) hj2 hj3

/-- Accepted `validate_receiver_state` implies `SwiftSpec.validReceiverConfig`,
    `SwiftSpec.validReceiverState`, `RingInv`, zeroed inactive ring slots, and exact drain-timer
    counts. -/
theorem validate_receiver_state_sound (s : image.SwiftGenerator) (high : U64)
    (r : image.SwiftReceiverState) (stop : U64) (tok : Option image.PacketDescriptor)
    (drain_total drain_at_head : Usize)
    (hmtu : 0 < s.mtu_bytes.val ∧ s.mtu_bytes.val ≤ SwiftSpec.maxU32)
    (htot : 0 < s.total_bytes.val)
    (h : validate.swift.validate_receiver_state s high r stop tok drain_total drain_at_head = ok (.Ok ())) :
    SwiftSpec.validReceiverConfig (receiverConfigOf r) = true ∧
    SwiftSpec.validReceiverState (receiverConfigOf r) (receiverStateOf r) stop.val = true ∧
    RingInv r ∧
    (∀ j, r.ring_len.val ≤ j → j < r.ring.val.length →
      let e := r.ring.val[(r.ring_head.val + j) % r.ring.val.length]?.getD ⟨0#u64, 0#u64⟩
      e.finish_ns = 0#u64 ∧ e.bytes = 0#u64) ∧
    (r.drain_armed = true → drain_total.val = 1 ∧ drain_at_head.val = 1) ∧
    (r.drain_armed = false → drain_total.val = 0) := by
  unfold validate.swift.validate_receiver_state at h
  obtain ⟨hcp, hrem⟩ := bind_try_ok (fun _ => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]) h
  dsimp only at hrem
  obtain ⟨hring, hdrain⟩ := bind_try_ok (fun _ => by
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]) hrem
  dsimp only at hdrain
  -- 1. Config & pool bounds from `validate_receiver_config_and_pools`
  unfold validate.swift.validate_receiver_config_and_pools at hcp
  obtain ⟨hrtot, hcp⟩ := if_err_ok hcp
  obtain ⟨hrmtu, hcp⟩ := if_err_ok hcp
  obtain ⟨hack0, hcp⟩ := if_err_ok hcp
  obtain ⟨haep0, hcp⟩ := if_err_ok hcp
  obtain ⟨hpsa, hcp⟩ := if_err_ok hcp
  rw [aligned_refines, bind_ok] at hcp
  obtain ⟨hal, hcp⟩ := if_else_err_ok hcp
  obtain ⟨_, hcp⟩ := if_err_ok hcp
  obtain ⟨_, hcp⟩ := if_err_ok hcp
  simp only [bne_iff_ne, ne_eq, not_not] at hrtot hrmtu
  have hack_pos : 1 ≤ r.ack_size_bytes.val := by
    rcases Nat.eq_zero_or_pos r.ack_size_bytes.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hack0
    · exact e
  have haep_pos : 1 ≤ r.ack_every_packets.val := by
    rcases Nat.eq_zero_or_pos r.ack_every_packets.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) haep0
    · exact e
  have hpsa_lt : r.packets_since_ack.val < r.ack_every_packets.val := Nat.lt_of_not_ge hpsa
  have ⟨hln_ok, hrxp1, hrxp_le, hrxb1, hrxs1, hsrv_le, hema1, hemale⟩ :
      (r.last_nack.map nackMarkOf).all (fun m => decide (m.expectedPsn ≤ r.expected_psn.val) && decide (m.timeNs ≤ SwiftSpec.maxSwiftTimeNs)) = true ∧
      r.rx_packets.val ≥ 1 ∧ r.rx_packets.val ≤ SwiftSpec.maxRxPacketsBound ∧
      r.rx_bytes.val ≥ 1 ∧ r.rx_service_bps.val ≥ 1 ∧
      SwiftSpec.rxServiceNs (min r.mtu_bytes.val r.total_bytes.val) r.rx_service_bps.val ≤ SwiftSpec.maxU64 ∧
      r.ema_q16.val ≥ 1 ∧ r.ema_q16.val ≤ SwiftSpec.Q16 := by
    cases hln : r.last_nack
    on_goal 1 => (
      rw [hln] at hcp; dsimp only at hcp
      have hln_ok : ((none : Option image.RoceNackMark).map nackMarkOf).all
          (fun m => decide (m.expectedPsn ≤ r.expected_psn.val) && decide (m.timeNs ≤ SwiftSpec.maxSwiftTimeNs)) = true := rfl)
    on_goal 2 => (
      rename_i mark
      rw [hln] at hcp; dsimp only at hcp
      obtain ⟨hmexp, hcp⟩ := if_err_ok hcp
      rw [swift_max_time_ns_ok, bind_ok] at hcp
      obtain ⟨hmt, hcp⟩ := if_err_ok hcp
      have hln_ok : ((some mark).map nackMarkOf).all
          (fun m => decide (m.expectedPsn ≤ r.expected_psn.val) && decide (m.timeNs ≤ SwiftSpec.maxSwiftTimeNs)) = true := by
        simp only [Option.map_some, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, nackMarkOf]
        exact ⟨Nat.not_lt.mp hmexp, Nat.not_lt.mp hmt⟩)
    all_goals (
      obtain ⟨hrxp0, hcp⟩ := if_err_ok hcp
      obtain ⟨hrxpb, hcp⟩ := if_err_ok hcp
      obtain ⟨hrxb0, hcp⟩ := if_err_ok hcp
      obtain ⟨hrxs0, hcp⟩ := if_err_ok hcp
      have hrxp1 : 1 ≤ r.rx_packets.val := by
        rcases Nat.eq_zero_or_pos r.rx_packets.val with e | e
        · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hrxp0
        · exact e
      have hrxp_le : r.rx_packets.val ≤ SwiftSpec.maxRxPacketsBound := by
        have := Nat.not_lt.mp hrxpb; simpa [max_rx_packets_val] using this
      have hrxb1 : 1 ≤ r.rx_bytes.val := by
        rcases Nat.eq_zero_or_pos r.rx_bytes.val with e | e
        · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hrxb0
        · exact e
      have hrxs1 : 1 ≤ r.rx_service_bps.val := by
        rcases Nat.eq_zero_or_pos r.rx_service_bps.val with e | e
        · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) hrxs0
        · exact e
      let mp := if s.mtu_bytes < s.total_bytes then s.mtu_bytes else s.total_bytes
      have hmp_ok : (if s.mtu_bytes < s.total_bytes then ok s.mtu_bytes else ok s.total_bytes) = ok mp := by
        dsimp only [mp]; split <;> rfl
      have hmp_val : mp.val = min r.mtu_bytes.val r.total_bytes.val := by
        rw [hrmtu, hrtot]; dsimp only [mp]; split
        · rename_i hlt; have : s.mtu_bytes.val < s.total_bytes.val := hlt; omega
        · rename_i hge; have : s.total_bytes.val ≤ s.mtu_bytes.val := Nat.not_lt.mp hge; omega
      rw [hmp_ok, bind_ok] at hcp
      obtain ⟨o, hsrv, hrx_ref⟩ := rx_service_ns_refines mp r.rx_service_bps
      rw [hsrv, bind_ok] at hcp
      cases o with
      | none =>
        simp only [core.option.Option.is_none] at hcp
        exact False.elim (err_ne_ok _ () hcp)
      | some d =>
        obtain ⟨_, hcp⟩ := if_err_ok hcp
        obtain ⟨he0, hcp⟩ := if_err_ok hcp
        rw [lift, bind_ok] at hcp
        obtain ⟨hegt, _⟩ := if_err_ok hcp
        have he1 : 1 ≤ r.ema_q16.val := by
          rcases Nat.eq_zero_or_pos r.ema_q16.val with e | e
          · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) he0
          · exact e
        have hele : r.ema_q16.val ≤ SwiftSpec.Q16 := by
          have := Nat.not_lt.mp hegt; simpa [core.convert.num.FromU64U32.from_val_eq, q16_val] using this
        have hsrv_le : SwiftSpec.rxServiceNs (min r.mtu_bytes.val r.total_bytes.val) r.rx_service_bps.val ≤ SwiftSpec.maxU64 := by
          rw [← hmp_val, ← hrx_ref.2]; exact U64.le_max d
        exact ⟨hln_ok, hrxp1, hrxp_le, hrxb1, hrxs1, hsrv_le, he1, hele⟩)
  -- 2. Ring invariants from `validate_receiver_ring`
  unfold validate.swift.validate_receiver_ring at hring
  simp only [lift, bind_ok] at hring
  obtain ⟨hcap_eq, hring⟩ := if_err_ok hring
  obtain ⟨hhead_ge, hring⟩ := if_err_ok hring
  obtain ⟨hlen_used, hring⟩ := if_err_ok hring
  obtain ⟨hup_gt, hring⟩ := if_err_ok hring
  obtain ⟨hub_gt, hring⟩ := if_err_ok hring
  have hcap_val : r.ring.val.length = r.rx_packets.val := by
    simp only [bne_iff_ne, ne_eq, not_not] at hcap_eq
    have := congrArg UScalar.val hcap_eq
    simpa [alloc.vec.Vec.len, cast_usize_u64] using this
  have hhead_lt : r.ring_head.val < r.ring.val.length := by
    have := Nat.lt_of_not_ge hhead_ge; simpa [alloc.vec.Vec.len, cast_u32_usize] using this
  have hlen_eq_used : r.ring_len.val = r.used_packets.val := by
    simp only [bne_iff_ne, ne_eq, not_not] at hlen_used
    have := congrArg UScalar.val hlen_used
    simpa [core.convert.num.FromU64U32.from_val_eq] using this
  have hup_le : r.used_packets.val ≤ r.rx_packets.val := Nat.not_lt.mp hup_gt
  have hub_le : r.used_bytes.val ≤ r.rx_bytes.val := Nat.not_lt.mp hub_gt
  obtain ⟨mep, hmep, hmepv⟩ := success (U64.mul_spec (x := r.rx_packets) (y := swift.SWIFT_Q16) (by
    rw [q16_val, u64_max_val, SwiftSpec.maxU64]
    simp only [SwiftSpec.maxRxPacketsBound, SwiftSpec.Q16] at hrxp_le ⊢; nlinarith))
  obtain ⟨meb, hmeb, hmebv⟩ := success (U128.mul_spec
    (x := core.convert.num.FromU128U64.from r.rx_bytes)
    (y := core.convert.num.FromU128U64.from swift.SWIFT_Q16) (by
      rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
        q16_val, u128_max_val]
      have h1 : r.rx_bytes.val ≤ 2 ^ 64 - 1 := U64.le_max r.rx_bytes
      simp only [SwiftSpec.Q16]
      have : (2 ^ 64 - 1) * 65536 ≤ 2 ^ 128 - 1 := by decide
      nlinarith))
  rw [hmep, bind_ok, hmeb, bind_ok] at hring
  obtain ⟨hep_gt, hring⟩ := if_err_ok hring
  obtain ⟨heb_gt, hring⟩ := if_err_ok hring
  have hep_le : r.ema_packets_q16.val ≤ r.rx_packets.val * SwiftSpec.Q16 := by
    have := Nat.not_lt.mp hep_gt; simpa [hmepv, q16_val] using this
  have heb_le : r.ema_bytes_q16.val ≤ r.rx_bytes.val * SwiftSpec.Q16 := by
    have := Nat.not_lt.mp heb_gt
    simpa [hmebv, core.convert.num.FromU128U64.from_val_eq, q16_val] using this
  rw [bind_eq_ok_iff] at hring
  obtain ⟨⟨sum_b, prev_f, rerr⟩, hloop_res, hring_post0⟩ := hring
  obtain ⟨he1, hring_post1⟩ := if_err_ok hring_post0
  obtain ⟨he2, hring_post2⟩ := if_err_ok hring_post1
  obtain ⟨he3, hring_post3⟩ := if_err_ok hring_post2
  obtain ⟨he4, hring_post4⟩ := if_err_ok hring_post3
  obtain ⟨hsum_ne, hring_post5⟩ := if_err_ok hring_post4
  simp only [bne_iff_ne, ne_eq, not_not] at hsum_ne
  have hrerr0 : rerr = 0#u8 := by
    have hvals : ∀ rem (k : Usize) (sb pf so po : U64) (e eo : U8),
        k.val + rem = r.ring.val.length → (e = 0#u8 ∨ e = 1#u8 ∨ e = 2#u8 ∨ e = 3#u8 ∨ e = 4#u8) →
        validate.swift.validate_receiver_ring_loop r.ring (alloc.vec.Vec.len r.ring)
          (UScalar.cast .Usize r.ring_len) (UScalar.cast .Usize r.ring_head) sb pf e k = ok (so, po, eo) →
        eo = 0#u8 ∨ eo = 1#u8 ∨ eo = 2#u8 ∨ eo = 3#u8 ∨ eo = 4#u8 := by
      intro rem
      induction rem with
      | zero =>
        intro k sb pf so po e eo hk he hc
        rw [validate.swift.validate_receiver_ring_loop.eq_def] at hc
        have hnk : ¬ (k < alloc.vec.Vec.len r.ring) := by
          intro h; have : k.val < r.ring.val.length := h; omega
        simp only [hnk, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hc
        rw [← hc.2.2]; exact he
      | succ r' ih' =>
        intro k sb pf so po e eo hk he hc
        rw [validate.swift.validate_receiver_ring_loop.eq_def] at hc
        have hkl : k < alloc.vec.Vec.len r.ring := by show k.val < r.ring.val.length; omega
        simp only [hkl, ↓reduceIte] at hc
        rw [bind_eq_ok_iff] at hc
        obtain ⟨⟨sb1, pf1, e1⟩, hstep, hrest⟩ := hc
        obtain ⟨k1, hk1, hk1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by
          have := usize_max_ge_u32; simp only [SwiftSpec.maxRxPacketsBound] at hrxp_le; simp; omega))
        change (do
          let i1 ← k + 1#usize
          validate.swift.validate_receiver_ring_loop r.ring
            (alloc.vec.Vec.len r.ring) (UScalar.cast .Usize r.ring_len)
            (UScalar.cast .Usize r.ring_head) sb1 pf1 e1 i1) = ok (so, po, eo) at hrest
        rw [hk1, bind_ok] at hrest
        have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
        apply ih' k1 sb1 pf1 so po e1 eo (by omega) _ hrest
        by_cases he0 : e = 0#u8
        · simp only [he0, ↓reduceIte] at hstep
          rw [bind_eq_ok_iff] at hstep; obtain ⟨_, _, hstep⟩ := hstep
          rw [bind_eq_ok_iff] at hstep; obtain ⟨_, _, hstep⟩ := hstep
          rw [bind_eq_ok_iff] at hstep; obtain ⟨en, _, hstep⟩ := hstep
          by_cases hkl2 : k < UScalar.cast .Usize r.ring_len
          · simp only [hkl2, ↓reduceIte] at hstep
            by_cases heb0 : en.bytes = 0#u64
            · simp only [heb0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep
              rw [← hstep.2.2]; exact Or.inr (Or.inl rfl)
            · simp only [heb0, ↓reduceIte] at hstep
              by_cases hk0 : k > 0#usize
              · simp only [hk0, ↓reduceIte] at hstep
                by_cases hfle : en.finish_ns ≤ pf
                · simp only [hfle, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep
                  rw [← hstep.2.2]; exact Or.inr (Or.inr (Or.inl rfl))
                · simp only [hfle, ↓reduceIte, lift, bind_ok] at hstep
                  cases hca : U64.checked_add sb en.bytes <;> (rw [hca] at hstep; dsimp only at hstep; rw [bind_ok_pair] at hstep; simp only [ok.injEq, Prod.mk.injEq] at hstep)
                  · rw [← hstep.2.2]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · rw [← hstep.2.2]; exact Or.inl rfl
              · simp only [hk0, ↓reduceIte, lift, bind_ok] at hstep
                cases hca : U64.checked_add sb en.bytes <;> (rw [hca] at hstep; dsimp only at hstep; rw [bind_ok_pair] at hstep; simp only [ok.injEq, Prod.mk.injEq] at hstep)
                · rw [← hstep.2.2]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rw [← hstep.2.2]; exact Or.inl rfl
          · simp only [hkl2, ↓reduceIte] at hstep
            by_cases hf0 : en.finish_ns != 0#u64
            · simp only [hf0, ↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq] at hstep
              rw [← hstep.2.2]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · by_cases hb0 : en.bytes != 0#u64
              · simp only [hf0, hb0, Bool.false_eq_true, ↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq] at hstep
                rw [← hstep.2.2]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · simp only [hf0, hb0, Bool.false_eq_true, ↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq] at hstep
                rw [← hstep.2.2]; exact Or.inl rfl
        · simp only [he0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hstep
          rw [← hstep.2.2]; exact he
    have hv := hvals r.ring.val.length 0#usize 0#u64 0#u64 sum_b prev_f 0#u8 rerr (by simp)
      (Or.inl rfl) hloop_res
    rcases hv with h0 | h1 | h2 | h3 | h4
    · exact h0
    · exact absurd h1 he1
    · exact absurd h2 he2
    · exact absurd h3 he3
    · exact absurd h4 he4
  subst hrerr0
  obtain ⟨hloop_act, hloop_inact⟩ := validate_receiver_ring_loop_sound r.ring
    (alloc.vec.Vec.len r.ring) (UScalar.cast .Usize r.ring_len) (UScalar.cast .Usize r.ring_head)
    rfl (by show 0 < r.ring.val.length; omega)
    (by show r.ring.val.length ≤ SwiftSpec.maxRxPacketsBound; omega)
    (by show (UScalar.cast .Usize r.ring_head).val < r.ring.val.length; rw [cast_u32_usize]; exact hhead_lt)
    (by show (UScalar.cast .Usize r.ring_len).val ≤ r.ring.val.length; rw [cast_u32_usize, hlen_eq_used, hcap_val]; exact hup_le)
    r.ring.val.length 0#usize 0#u64 0#u64 sum_b prev_f (by simp) hloop_res
  obtain ⟨hsum_eq, hall_res, hsf_res, hlast_res⟩ := hloop_act (by simp) rfl rfl rfl (by simp)
  dsimp only at hsum_eq hall_res hsf_res hlast_res
  have hring_entries_eq : ringEntries r =
      (List.range (UScalar.cast .Usize r.ring_len).val).map fun j =>
        rxResOf (r.ring.val[((UScalar.cast .Usize r.ring_head).val + j) % (alloc.vec.Vec.len r.ring).val]?.getD ⟨0#u64, 0#u64⟩) := by
    unfold ringEntries
    simp [show r.ring.val.length ≠ 0 by omega, alloc.vec.Vec.len]
  have hlast_le_fin : (match (ringEntries r).getLast? with | none => true | some l => decide (l.finishNs ≤ r.last_finish_ns.val)) = true := by
    cases hgl : (ringEntries r).getLast? with
    | none => rfl
    | some l =>
      have hlen_pos : 0 < r.ring_len.val := by
        by_contra h0; have : r.ring_len.val = 0 := by omega
        simp [ringEntries, this] at hgl
      have hl_eq : l.finishNs = prev_f.val := by
        apply hlast_res (by simpa [cast_u32_usize] using hlen_pos)
        rwa [← hring_entries_eq]
      have hgt0 : UScalar.cast .Usize r.ring_len > 0#usize := by
        show 0 < (UScalar.cast .Usize r.ring_len).val; rw [cast_u32_usize]; exact hlen_pos
      simp only [hgt0, ↓reduceIte] at hring_post5
      obtain ⟨hpf_gt, _⟩ := if_err_ok hring_post5
      simp only [decide_eq_true_eq, hl_eq]; exact Nat.not_lt.mp hpf_gt
  -- 3. Drain invariants from `validate_receiver_drain`
  unfold validate.swift.validate_receiver_drain at hdrain
  cases tok with
  | none => exact False.elim (err_ne_ok _ () hdrain)
  | some token =>
    dsimp only at hdrain
    rw [bind_eq_ok_iff] at hdrain; obtain ⟨_, _, hdrain⟩ := hdrain
    obtain ⟨_, hdrain⟩ := if_err_ok hdrain
    rw [bind_eq_ok_iff] at hdrain; obtain ⟨_, _, hdrain⟩ := hdrain
    obtain ⟨_, hdrain⟩ := if_else_err_ok hdrain
    obtain ⟨_, hdrain⟩ := if_err_ok hdrain
    obtain ⟨_, hdrain⟩ := if_err_ok hdrain
    rw [lift, bind_ok, lift, bind_ok] at hdrain
    let exp_armed : Bool :=
      match (ringEntries r).head? with | none => false | some hd => decide (hd.finishNs ≤ stop.val)
    have hexp_armed_ok :
        (if UScalar.cast .Usize r.ring_len > 0#usize then do
            let srr ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.SwiftRxReservation)
              r.ring (UScalar.cast .Usize r.ring_head)
            ok (decide (srr.finish_ns ≤ stop))
          else ok false) = ok exp_armed := by
      dsimp only [exp_armed]
      rw [ringEntries_head? r (by omega) hhead_lt]
      by_cases hlen0 : r.ring_len.val = 0
      · have hnot : ¬ (UScalar.cast .Usize r.ring_len > 0#usize) := by
          intro hc; have : 0 < (UScalar.cast .Usize r.ring_len).val := hc; rw [cast_u32_usize] at this; omega
        simp [hlen0, hnot]
      · have hpos : UScalar.cast .Usize r.ring_len > 0#usize := by
          show 0 < (UScalar.cast .Usize r.ring_len).val; rw [cast_u32_usize]; omega
        obtain ⟨hd, hhd_idx, hhdv⟩ := vec_index_ok r.ring
          (UScalar.cast .Usize r.ring_head) (by rw [cast_u32_usize]; exact hhead_lt)
        have hhd_get : r.ring.val[r.ring_head.val]?.getD ⟨0#u64, 0#u64⟩ = hd := by
          rw [List.getElem?_eq_getElem hhead_lt, Option.getD_some, hhdv]; simp
        simp only [hpos, hlen0, ↓reduceIte, hhd_idx, bind_ok, hhd_get, rxResOf]; rfl
    rw [hexp_armed_ok, bind_ok] at hdrain
    obtain ⟨harm_ne, hdrain⟩ := if_err_ok hdrain
    have harm_eq : r.drain_armed = exp_armed := by
      simp only [bne_iff_ne, ne_eq, not_not] at harm_ne; exact harm_ne
    have ⟨hd1, hd0⟩ :
        (r.drain_armed = true → drain_total.val = 1 ∧ drain_at_head.val = 1) ∧
        (r.drain_armed = false → drain_total.val = 0) := by
      cases hea : exp_armed <;> simp only [hea, Bool.false_eq_true, ↓reduceIte] at hdrain harm_eq
      · obtain ⟨hdt0, _⟩ := if_err_ok hdrain
        simp only [bne_iff_ne, ne_eq, not_not] at hdt0
        exact ⟨fun h => (by rw [harm_eq] at h; cases h), fun _ => (by rw [hdt0]; rfl)⟩
      · obtain ⟨hdt1, hdrain⟩ := if_err_ok hdrain
        obtain ⟨hdh1, _⟩ := if_err_ok hdrain
        simp only [bne_iff_ne, ne_eq, not_not] at hdt1 hdh1
        exact ⟨fun _ => ⟨by rw [hdt1]; rfl, by rw [hdh1]; rfl⟩, fun h => (by rw [harm_eq] at h; cases h)⟩
    have hring_len : (ringEntries r).length = r.ring_len.val := by
      unfold ringEntries; simp [show r.ring.val.length ≠ 0 by omega]
    have hinv : RingInv r :=
      { cap_eq := hcap_val, cap_pos := by omega, cap_bound := hrxp_le,
        head_lt := hhead_lt, len_le := by omega, len_eq_used := hlen_eq_used,
        used_bytes_le := hub_le, ema_le := hemale, ema_pkts_le := hep_le, ema_bytes_le := heb_le,
        ack_every_pos := haep_pos, packets_since_ack_lt := hpsa_lt, rx_service_pos := hrxs1 }
    refine ⟨?_, ?_, hinv, ?_, hd1, hd0⟩
    · unfold SwiftSpec.validReceiverConfig
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      simp only [receiverConfigOf]
      rw [hrtot, hrmtu] at *
      exact ⟨htot, U64.le_max s.total_bytes, hmtu.1, hmtu.2, haep_pos,
        U64.le_max r.ack_every_packets, U64.le_max r.nack_interval_ns, hack_pos,
        U64.le_max r.ack_size_bytes, hrxp1, hrxp_le, hrxb1, U64.le_max r.rx_bytes,
        hrxs1, U64.le_max r.rx_service_bps, hsrv_le, hema1, hemale⟩
    · unfold SwiftSpec.validReceiverState
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      simp only [receiverConfigOf, receiverStateOf]
      exact ⟨by rw [hrtot, hrmtu]; exact hal, hpsa_lt, hln_ok,
        by rw [hring_len, hlen_eq_used], hup_le,
        by rw [← hsum_ne, hsum_eq, ← hring_entries_eq], hub_le, hep_le, heb_le,
        U64.le_max r.last_finish_ns, by rwa [hring_entries_eq], by rwa [hring_entries_eq],
        hlast_le_fin, harm_eq⟩
    · intro j hj1 hj2
      have h := hloop_inact j (Nat.zero_le _) (by simpa [cast_u32_usize] using hj1) hj2
      simpa [cast_u32_usize, alloc.vec.Vec.len] using h

/-- Accepted `validate_packet` enforces data alignment/size/provenance, feedback alignment/meta
    validity/turnaround monotonicity, and zero-byte unmarked timer tokens. -/
theorem validate_packet_sound (pkt : image.PacketDescriptor) (gen : image.FlowGeneratorState)
    (s : image.SwiftGenerator) (rx_exp rx_ack_size : U64) (remote_arrival : Option U64)
    (hkind : gen.kind = .Swift s)
    (h : validate.swift.validate_packet pkt gen rx_exp rx_ack_size remote_arrival = ok (.Ok ())) :
    match pkt.kind with
    | .SwiftData hdr =>
        SwiftSpec.aligned s.mtu_bytes.val s.total_bytes.val hdr.psn.val = true ∧
        hdr.psn.val < gen.bytes_emitted.val ∧
        pkt.size_bytes.val = SwiftSpec.packetSize s.mtu_bytes.val s.total_bytes.val hdr.psn.val ∧
        hdr.t1_ns.val ≤ SwiftSpec.maxSwiftTimeNs ∧
        (∀ arr, remote_arrival = some arr →
          hdr.departed = true ∧ hdr.t1_ns.val ≤ arr.val ∧ arr.val ≤ SwiftSpec.maxSwiftTimeNs)
    | .SwiftAck hdr | .SwiftNack hdr | .SwiftResourceNack hdr =>
        pkt.size_bytes = rx_ack_size ∧
        SwiftSpec.aligned s.mtu_bytes.val s.total_bytes.val hdr.acknowledgment.val = true ∧
        hdr.acknowledgment.val ≤ rx_exp.val ∧
        hdr.acknowledgment.val ≤ gen.bytes_emitted.val ∧
        ackMetaValidNat hdr.meta.val = true ∧
        hdr.t1_ns.val ≤ SwiftSpec.maxSwiftTimeNs ∧
        ackMetaLevelNat hdr.meta.val ≤ SwiftSpec.maxRxLevel ∧
        (if ackMetaDepartedNat hdr.meta.val then
          ∀ arr, remote_arrival = some arr →
            hdr.t1_ns.val ≤ arr.val ∧ arr.val ≤ SwiftSpec.maxSwiftTimeNs ∧
            ackMetaTimeNat hdr.meta.val ≤ arr.val - hdr.t1_ns.val
         else
          hdr.t1_ns.val ≤ ackMetaTimeNat hdr.meta.val ∧
          ackMetaTimeNat hdr.meta.val ≤ SwiftSpec.maxSwiftTimeNs ∧
          remote_arrival = none)
    | .SwiftPacingTimer | .SwiftDrainTimer =>
        pkt.size_bytes = 0#u64 ∧ pkt.ecn_marked = false
    | _ => True := by
  unfold validate.swift.validate_packet at h
  rw [hkind] at h
  dsimp only at h
  cases hpk : pkt.kind with
  | SwiftData hdr =>
    rw [hpk] at h; dsimp only at h
    rw [aligned_refines, bind_ok] at h
    obtain ⟨hal, h⟩ := if_else_err_ok h
    obtain ⟨hpsn_ge, h⟩ := if_err_ok h
    have hpsn_le_tot : hdr.psn.val ≤ s.total_bytes.val := by
      unfold SwiftSpec.aligned at hal; simp only [Bool.and_eq_true, decide_eq_true_eq] at hal
      exact hal.1.2
    obtain ⟨ps, hps, hpsv⟩ := packet_size_refines s.mtu_bytes s.total_bytes hdr.psn hpsn_le_tot
    rw [hps, bind_ok] at h
    obtain ⟨hsz, h⟩ := if_err_ok h
    rw [swift_max_time_ns_ok, bind_ok] at h
    obtain ⟨ht1, h⟩ := if_err_ok h
    simp only [bne_iff_ne, ne_eq, not_not] at hsz
    refine ⟨hal, Nat.lt_of_not_ge hpsn_ge, by rw [hsz, hpsv], Nat.not_lt.mp ht1, ?_⟩
    intro arr harr; subst harr; dsimp only at h
    cases hd : hdr.departed <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    · exact False.elim (err_ne_ok _ () h)
    · obtain ⟨ha1, h⟩ := if_err_ok h
      obtain ⟨ha2, _⟩ := if_err_ok h
      exact ⟨rfl, Nat.not_lt.mp ha1, Nat.not_lt.mp ha2⟩
  | SwiftAck hdr | SwiftNack hdr | SwiftResourceNack hdr =>
    rw [hpk] at h; dsimp only at h
    obtain ⟨hsz, h⟩ := if_err_ok h
    rw [aligned_refines, bind_ok] at h
    obtain ⟨hal, h⟩ := if_else_err_ok h
    obtain ⟨hrx, h⟩ := if_err_ok h
    obtain ⟨hbe, h⟩ := if_err_ok h
    rw [ack_meta_valid_refines, bind_ok] at h
    obtain ⟨hmv, h⟩ := if_else_err_ok h
    rw [swift_max_time_ns_ok, bind_ok] at h
    obtain ⟨ht1, h⟩ := if_err_ok h
    obtain ⟨lvl, hlvl, hlvlv⟩ := ack_meta_level_refines hdr.meta
    rw [hlvl, bind_ok] at h
    obtain ⟨hlvl_gt, h⟩ := if_err_ok h
    rw [ack_meta_departed_refines, bind_ok] at h
    obtain ⟨tm, htm, htmv⟩ := ack_meta_time_refines hdr.meta
    rw [htm, bind_ok] at h
    simp only [bne_iff_ne, ne_eq, not_not] at hsz
    refine ⟨hsz, hal, Nat.not_lt.mp hrx, Nat.not_lt.mp hbe, hmv, Nat.not_lt.mp ht1,
      by rw [← hlvlv]; simpa [max_rx_level_val] using Nat.not_lt.mp hlvl_gt, ?_⟩
    cases hdep : ackMetaDepartedNat hdr.meta.val <;> simp only [hdep, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · obtain ⟨ht_lt, h⟩ := if_err_ok h
      obtain ⟨ht_gt, h⟩ := if_err_ok h
      obtain ⟨hrem, _⟩ := if_err_ok h
      refine ⟨by rw [← htmv]; exact Nat.not_lt.mp ht_lt,
        by rw [← htmv]; exact Nat.not_lt.mp ht_gt, ?_⟩
      cases remote_arrival with
      | none => rfl
      | some _ => simp [core.option.Option.is_some] at hrem
    · intro arr harr; subst harr; dsimp only at h
      obtain ⟨h1, h⟩ := if_err_ok h
      obtain ⟨h2, h⟩ := if_err_ok h
      have h1' : hdr.t1_ns.val ≤ arr.val := Nat.not_lt.mp h1
      have h2' : arr.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp h2
      obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := arr) (y := hdr.t1_ns) h1')
      rw [hd, bind_ok] at h
      obtain ⟨h3, _⟩ := if_err_ok h
      exact ⟨h1', h2', by rw [← htmv, ← hdv]; exact Nat.not_lt.mp h3⟩
  | SwiftPacingTimer | SwiftDrainTimer =>
    rw [hpk] at h; dsimp only at h
    obtain ⟨hsz, h⟩ := if_err_ok h
    obtain ⟨hecn, _⟩ := if_err_ok h
    simp only [bne_iff_ne, ne_eq, not_not] at hsz
    exact ⟨hsz, by cases h1 : pkt.ecn_marked <;> simp [h1] at hecn ⊢⟩
  | _ => trivial

end SwiftProof
