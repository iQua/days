import Proof.Swift.Scale
import Proof.Swift.Timestamp

/-!
# Sender dual-window congestion control, sub-unity pacing, and timeouts
(Swift §§3.1–3.5, Algorithm 1; Falcon §§9.2.4, 10.1, 10.3.1–10.3.6, 10.5)

Proves exact refinement between the extracted Rust sender functions in `executor/src/swift.rs`
and the independent specification in `Proof/Swift/Spec.lean`:
- `effective_cwnd_q16`, `allowed_packets`, `in_flight_packets`, `window_open`,
  `has_rtt_elapsed`, `update_time_marker`, `compute_ipg`;
- `compute_fabric_window` (including the exact `smoothed_delay_ns ≤ target` tie vs `>` cut
  and the per-RTT fabric guard);
- `compute_nic_window` and `compute_nic_resource_nack` (including immediate first-reversal
  cut and per-RTT NIC guard);
- `validate_feedback_header`, `apply_feedback_frontier`, `apply_feedback_windows`, `on_feedback`;
- `live_timeout`, `on_timeout` (including single first-timeout cut and `retx_count ≥ 5` reset).

These functions do not decide when the sender sends. The steps of the host do (`Settle`, `Steps`).
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result Protocols RustSwift SwiftSpec

set_option maxHeartbeats 1800000

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by rw [bind_ok]; rfl

private theorem bind_ok_triple {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by rw [bind_ok]; rfl

private theorem bind_ok_quad {α β γ δ ε : Type} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ε) :
    (do let (w, x, y, z) ← ok (a, b, c, d); f w x y z) = f a b c d := by rw [bind_ok]; rfl

def nicDirOf (d : U8) : SwiftSpec.NicDirection :=
  if d = swift.SWIFT_NIC_INCREASE then .increase else .decrease

def senderConfigOf (s : image.SwiftGenerator) : SwiftSpec.SenderConfig :=
  { mtuBytes := s.mtu_bytes.val
    totalBytes := s.total_bytes.val
    minRtoNs := s.min_rto_ns.val
    baseTargetNs := s.base_target_ns.val
    hopNs := s.hop_ns.val
    forwardHops := s.forward_hops.val
    flowScaleNs := s.flow_scale_ns.val
    minCwndQ16 := s.min_cwnd_q16.val
    maxCwndPackets := s.max_cwnd_packets.val
    aiQ16 := s.ai_q16.val
    betaQ16 := s.beta_q16.val
    maxCutQ16 := s.max_cut_q16.val
    emaQ16 := s.ema_q16.val
    rxTarget := s.rx_target.val }

/-- The sender, with the counters of its generator. `pacer` is what the sender and its card have agreed on. -/
def senderStateOf (s : image.SwiftGenerator) (bytes_emitted packets_emitted : U64) (pacer : LeanGuard.Days.Turn.Pacer) : SwiftSpec.SenderState :=
  { nextPsn := s.next_psn.val
    sndUna := s.snd_una.val
    bytesEmitted := bytes_emitted.val
    packetsEmitted := packets_emitted.val
    rtoNs := s.rto_ns.val
    rtoDeadlineNs := s.rto_deadline_ns.val
    smoothedRttNs := s.smoothed_rtt_ns.val
    smoothedDelayNs := s.smoothed_delay_ns.val
    fcwndQ16 := s.fcwnd_q16.val
    ncwndQ16 := s.ncwnd_q16.val
    fabricMarkerNs := s.fabric_marker_ns.val
    nicMarkerNs := s.nic_marker_ns.val
    interPacketGapNs := s.inter_packet_gap_ns.val
    lastSendNs := s.last_send_ns.val
    retransmitCount := s.retransmit_count.val
    ncwndDirection := nicDirOf s.ncwnd_direction
    hasSample := s.has_sample
    hasSent := s.has_sent
    inRetransmit := s.in_retransmit
    pacer := pacer }

/-- What a reply or a timeout leaves as it was: the configuration, the token of the timer, the tick and the last packet. -/
def Steady (s s' : image.SwiftGenerator) : Prop :=
  s' = { s with
    next_psn := s'.next_psn, snd_una := s'.snd_una, rto_ns := s'.rto_ns, rto_deadline_ns := s'.rto_deadline_ns
    smoothed_rtt_ns := s'.smoothed_rtt_ns, smoothed_delay_ns := s'.smoothed_delay_ns
    fcwnd_q16 := s'.fcwnd_q16, ncwnd_q16 := s'.ncwnd_q16, fabric_marker_ns := s'.fabric_marker_ns, nic_marker_ns := s'.nic_marker_ns
    inter_packet_gap_ns := s'.inter_packet_gap_ns, retransmit_count := s'.retransmit_count, ncwnd_direction := s'.ncwnd_direction
    has_sample := s'.has_sample, in_retransmit := s'.in_retransmit }

theorem Steady.refl (s : image.SwiftGenerator) : Steady s s := rfl

/-- The precomputed 130-entry flow-scaling table agrees with `SwiftSpec.scaleTableEntry`. -/
def ScaleTableMatches (s : image.SwiftGenerator) (table : swift.SwiftScaleTable) : Prop :=
  ∀ b < SwiftSpec.scaleTableLen,
    (table.entries.val[b]?.getD 0#u64).val =
      SwiftSpec.scaleTableEntry b s.min_cwnd_q16.val
        (s.max_cwnd_packets.val * SwiftSpec.Q16) s.flow_scale_ns.val

/-- Inductive sender invariant required for overflow-free arithmetic and spec correspondence. -/
structure SenderInv (s : image.SwiftGenerator) : Prop where
  mtu_pos : 0 < s.mtu_bytes.val
  max_cwnd_pos : 1 ≤ s.max_cwnd_packets.val
  max_cwnd_bound : s.max_cwnd_packets.val ≤ SwiftSpec.maxCwndPacketsBound
  min_cwnd_pos : 1 ≤ s.min_cwnd_q16.val
  min_le_max : s.min_cwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16
  fcwnd_lo : s.min_cwnd_q16.val ≤ s.fcwnd_q16.val
  fcwnd_hi : s.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16
  ncwnd_lo : s.min_cwnd_q16.val ≤ s.ncwnd_q16.val
  ncwnd_hi : s.ncwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16
  beta_le : s.beta_q16.val ≤ SwiftSpec.Q16
  max_cut_lt : s.max_cut_q16.val < SwiftSpec.Q16
  ema_le : s.ema_q16.val ≤ SwiftSpec.Q16
  rx_target_pos : 1 ≤ s.rx_target.val
  target_sum : s.base_target_ns.val + s.hop_ns.val * s.forward_hops.val +
    s.flow_scale_ns.val ≤ SwiftSpec.maxU64
  dir_valid : s.ncwnd_direction.val ≤ 1
  una_le_next : s.snd_una.val ≤ s.next_psn.val
  next_le_total : s.next_psn.val ≤ s.total_bytes.val

theorem nicDirOf_inc : nicDirOf swift.SWIFT_NIC_INCREASE = .increase := by
  simp [nicDirOf]

theorem nicDirOf_dec : nicDirOf swift.SWIFT_NIC_DECREASE = .decrease := by
  simp [nicDirOf, swift.SWIFT_NIC_INCREASE, swift.SWIFT_NIC_DECREASE]

theorem nicDirOf_eq_dec_iff (d : U8) (hd : d.val ≤ 1) :
    (d = swift.SWIFT_NIC_DECREASE) ↔ nicDirOf d = .decrease := by
  unfold nicDirOf
  by_cases h0 : d = swift.SWIFT_NIC_INCREASE
  · simp [h0, swift.SWIFT_NIC_INCREASE, swift.SWIFT_NIC_DECREASE]
  · have h1 : d = swift.SWIFT_NIC_DECREASE := by
      apply UScalar.eq_of_val_eq
      have : d.val ≠ 0 := fun z => h0 (UScalar.eq_of_val_eq (by rw [z, nic_inc_val]))
      simp only [nic_dec_val]; omega
    simp [h1, swift.SWIFT_NIC_INCREASE, swift.SWIFT_NIC_DECREASE]

theorem nicDirOf_eq_inc_iff (d : U8) :
    (d = swift.SWIFT_NIC_INCREASE) ↔ nicDirOf d = .increase := by
  unfold nicDirOf
  by_cases h0 : d = swift.SWIFT_NIC_INCREASE <;> simp [h0]

theorem effective_cwnd_q16_refines (s : image.SwiftGenerator) (be pe : U64) (p : LeanGuard.Days.Turn.Pacer) :
    ∃ r, swift.effective_cwnd_q16 s = ok r ∧
      r.val = SwiftSpec.effectiveCwndQ16 (senderStateOf s be pe p) := by
  unfold swift.effective_cwnd_q16 SwiftSpec.effectiveCwndQ16
  by_cases h : s.fcwnd_q16 ≤ s.ncwnd_q16
  · have h' : s.fcwnd_q16.val ≤ s.ncwnd_q16.val := h
    exact ⟨s.fcwnd_q16, by simp [h], by simp [senderStateOf]; omega⟩
  · have h' : s.ncwnd_q16.val < s.fcwnd_q16.val := Nat.lt_of_not_ge h
    exact ⟨s.ncwnd_q16, by simp [h], by simp [senderStateOf]; omega⟩

theorem allowed_packets_refines (cwnd_q16 : U64) :
    ∃ r, swift.allowed_packets cwnd_q16 = ok r ∧ r.val = SwiftSpec.allowedPackets cwnd_q16.val := by
  unfold swift.allowed_packets SwiftSpec.allowedPackets
  obtain ⟨w, hw, hwv⟩ := success (U64.div_spec cwnd_q16 (y := swift.SWIFT_Q16) (by simp [SwiftSpec.Q16]))
  by_cases h : w ≥ 1#u64
  · have h' : 1 ≤ w.val := h
    exact ⟨w, by simp only [hw, h, ↓reduceIte, bind_ok], by rw [hwv, q16_val] at h' ⊢; omega⟩
  · have h' : w.val = 0 := by have := Nat.lt_of_not_ge h; simp at this; omega
    exact ⟨1#u64, by simp only [hw, h, ↓reduceIte, bind_ok], by rw [hwv, q16_val] at h'; simp [h']⟩

theorem in_flight_packets_refines (s : image.SwiftGenerator) (be pe : U64) (p : LeanGuard.Days.Turn.Pacer) :
    ∃ r, swift.in_flight_packets s = ok r ∧
      r.val = SwiftSpec.inFlightPackets (senderConfigOf s) (senderStateOf s be pe p) := by
  unfold swift.in_flight_packets SwiftSpec.inFlightPackets SwiftSpec.packetsForBytes
  by_cases h : s.next_psn ≥ s.snd_una
  · have h' : s.snd_una.val ≤ s.next_psn.val := h
    obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := s.next_psn) (y := s.snd_una) h')
    obtain ⟨q, hq, hqv⟩ := div_ceil_u64_refines d s.mtu_bytes
    exact ⟨q, by simp [h, hd, hq], by simp [senderConfigOf, senderStateOf, hqv, hdv]⟩
  · have h' : s.next_psn.val < s.snd_una.val := Nat.lt_of_not_ge h
    obtain ⟨q, hq, hqv⟩ := div_ceil_u64_refines 0#u64 s.mtu_bytes
    have hsub0 : s.next_psn.val - s.snd_una.val = 0 := by omega
    exact ⟨q, by simp [h, hq], by simp [senderConfigOf, senderStateOf, hqv, hsub0]⟩

theorem window_open_refines (s : image.SwiftGenerator) (be pe : U64) (p : LeanGuard.Days.Turn.Pacer) :
    swift.window_open s =
      ok (SwiftSpec.windowOpen (senderConfigOf s) (senderStateOf s be pe p)) := by
  unfold swift.window_open SwiftSpec.windowOpen
  obtain ⟨inf, hinf, hinfv⟩ := in_flight_packets_refines s be pe p
  obtain ⟨eff, heff, heffv⟩ := effective_cwnd_q16_refines s be pe p
  obtain ⟨all, hall, hallv⟩ := allowed_packets_refines eff
  simp only [hinf, heff, hall, bind_ok]
  congr 1; apply decide_eq_decide.mpr
  show inf.val < all.val ↔ _; rw [hinfv, hallv, heffv]

theorem has_rtt_elapsed_refines (marker now rtt : U64) :
    swift.has_rtt_elapsed marker now rtt =
      ok (SwiftSpec.hasRttElapsed marker.val now.val rtt.val) := by
  unfold swift.has_rtt_elapsed SwiftSpec.hasRttElapsed
  by_cases hge : now ≥ marker
  · have hge' : marker.val ≤ now.val := hge
    obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := now) (y := marker) hge')
    simp only [hge, ↓reduceIte, hd, bind_ok, hge', decide_true, Bool.true_and]
    congr 1; apply decide_eq_decide.mpr
    show rtt.val ≤ d.val ↔ _; rw [hdv]
  · have hlt' : ¬ marker.val ≤ now.val := hge
    simp [hge, hlt']

theorem update_time_marker_refines (marker now rtt : U64) :
    ∃ r, swift.update_time_marker marker now rtt = ok r ∧
      r.val = SwiftSpec.updateTimeMarker marker.val now.val rtt.val := by
  unfold swift.update_time_marker SwiftSpec.updateTimeMarker
  by_cases hge : now ≥ marker
  · have hge' : marker.val ≤ now.val := hge
    obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := now) (y := marker) hge')
    by_cases hgt : d > rtt
    · have hgt' : rtt.val < now.val - marker.val := by rw [← hdv]; exact hgt
      obtain ⟨nm, hnm, hnmv, _⟩ := success (U64.sub_spec (x := now) (y := rtt) (by omega))
      exact ⟨nm, by simp only [hge, hd, hgt, hnm, ↓reduceIte, bind_ok], by simp [hge', hgt', hnmv]⟩
    · have hle' : ¬ rtt.val < now.val - marker.val := by rw [← hdv]; exact hgt
      exact ⟨marker, by simp only [hge, hd, hgt, ↓reduceIte, bind_ok], by simp [hge', hle']⟩
  · have hlt' : ¬ marker.val ≤ now.val := hge
    exact ⟨marker, by simp only [hge, ↓reduceIte], by simp [hlt']⟩

theorem compute_ipg_refines (cwnd_q16 rtt_ns : U64) :
    ∃ res, swift.compute_ipg cwnd_q16 rtt_ns = ok res ∧
      match res, SwiftSpec.computeIpg cwnd_q16.val rtt_ns.val with
      | .Ok v, .ok sv => v.val = sv
      | .Err e, .error se => refusalOf e = se
      | _, _ => False := by
  unfold swift.compute_ipg SwiftSpec.computeIpg
  by_cases hge : cwnd_q16 ≥ swift.SWIFT_Q16
  · have hge' : cwnd_q16.val ≥ SwiftSpec.Q16 := by simpa [q16_val] using hge
    exact ⟨.Ok 0#u64, by simp [hge], by simp [hge']⟩
  · have hlt' : cwnd_q16.val < SwiftSpec.Q16 := by
      have := Nat.lt_of_not_ge hge; simpa [q16_val] using this
    by_cases hr0 : rtt_ns = 0#u64
    · have hr0' : rtt_ns.val = 0 := by rw [hr0]; rfl
      exact ⟨.Ok 0#u64, by simp [hge, hr0], by simp [hr0']⟩
    · have hrpos : rtt_ns.val ≠ 0 := fun e => hr0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      obtain ⟨prod, hprod, hprodv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 rtt_ns)
        (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
          rw [cast_u64_u128, cast_u64_u128, q16_val, u128_max_val]
          have hle : rtt_ns.val ≤ SwiftSpec.maxU64 := U64.le_max rtt_ns
          have hq : SwiftSpec.maxU64 * SwiftSpec.Q16 ≤ 2 ^ 128 - 1 := by decide
          exact (Nat.mul_le_mul_right _ hle).trans hq))
      obtain ⟨ipg, hipg, hipgv⟩ := div_ceil_u128_refines prod (UScalar.cast .U128 cwnd_q16)
      have hipg_eq : ipg.val = SwiftSpec.divCeil (rtt_ns.val * SwiftSpec.Q16) cwnd_q16.val := by
        rw [hipgv, hprodv, cast_u64_u128, cast_u64_u128, cast_u64_u128, q16_val]
      simp only [hge, hr0, ↓reduceIte, lift, bind_ok, hprod, hipg,
        show ¬ (cwnd_q16.val ≥ SwiftSpec.Q16 ∨ rtt_ns.val = 0) by omega]
      have hmax_u64 : (UScalar.cast .U128 core.num.U64.MAX).val = U64.max := by
        rw [u64_max_val]; decide
      by_cases hgt : ipg > UScalar.cast .U128 core.num.U64.MAX
      · have hgt' : SwiftSpec.divCeil (rtt_ns.val * SwiftSpec.Q16) cwnd_q16.val > SwiftSpec.maxU64 := by
          have : (UScalar.cast .U128 core.num.U64.MAX).val < ipg.val := hgt
          rw [hmax_u64, u64_max_val, hipg_eq] at this; exact this
        exact ⟨.Err .TimeOverflow, by simp [hgt], by simp [hgt', refusalOf]⟩
      · have hle' : ipg.val ≤ U64.max := by
          have := Nat.not_lt.mp hgt; rwa [hmax_u64] at this
        have hnotgt' : ¬ SwiftSpec.divCeil (rtt_ns.val * SwiftSpec.Q16) cwnd_q16.val > SwiftSpec.maxU64 := by
          rw [← hipg_eq, ← u64_max_val]; omega
        exact ⟨.Ok (UScalar.cast .U64 ipg), by simp [hgt],
          by simp only [hnotgt', ↓reduceIte]; rw [cast_u128_u64 hle', hipg_eq]⟩

/-- `compute_fabric_window` refines `SwiftSpec.computeFabricWindow`, preserving the exact
    `smoothed_delay_ns ≤ target` vs `>` boundary and the per-RTT fabric cut guard. -/
theorem compute_fabric_window_refines (s : image.SwiftGenerator) (table : swift.SwiftScaleTable)
    (smoothed_delay_ns rtt_ns now_ns num_acked : U64)
    (hinv : SenderInv s) (htable : ScaleTableMatches s table) :
    ∃ res, swift.compute_fabric_window s table smoothed_delay_ns rtt_ns now_ns num_acked = ok res ∧
      (res.fcwnd_q16.val, res.fabric_marker_ns.val) =
        SwiftSpec.computeFabricWindow (senderConfigOf s) s.fcwnd_q16.val s.fabric_marker_ns.val
          smoothed_delay_ns.val rtt_ns.val now_ns.val num_acked.val ∧
      s.min_cwnd_q16.val ≤ res.fcwnd_q16.val ∧
      res.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
  unfold swift.compute_fabric_window SwiftSpec.computeFabricWindow
  obtain ⟨w_max, hwmax, hwmaxv⟩ := success (U64.mul_spec (x := s.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
    rw [q16_val, u64_max_val]
    have := hinv.max_cwnd_bound
    have : SwiftSpec.maxCwndPacketsBound * SwiftSpec.Q16 ≤ SwiftSpec.maxU64 := by decide
    nlinarith))
  have hwmax_eq : w_max.val = s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [hwmaxv, q16_val]
  obtain ⟨target, htarget, htargetv⟩ := fabric_delay_target_refines s table
    hinv.max_cwnd_bound hinv.min_cwnd_pos hinv.target_sum htable
  have hraw : ∃ raw : U128,
      (if smoothed_delay_ns ≤ target then do
          let ai ← lift (UScalar.cast .U128 s.ai_q16)
          let acked ← lift (UScalar.cast .U128 num_acked)
          if s.fcwnd_q16 ≥ swift.SWIFT_Q16 then
            let i ← ai * acked
            let i1 ← lift (UScalar.cast .U128 swift.SWIFT_Q16)
            let i2 ← i * i1
            let i3 ← lift (UScalar.cast .U128 s.fcwnd_q16)
            let inc ← i2 / i3
            let i4 ← lift (UScalar.cast .U128 s.fcwnd_q16)
            i4 + inc
          else
            let i ← lift (UScalar.cast .U128 s.fcwnd_q16)
            let i1 ← ai * acked
            i + i1
        else do
          let b ← swift.has_rtt_elapsed s.fabric_marker_ns now_ns rtt_ns
          if b then
            let i ← smoothed_delay_ns - target
            let excess ← lift (UScalar.cast .U128 i)
            let i1 ← lift (UScalar.cast .U128 s.beta_q16)
            let i2 ← i1 * excess
            let i3 ← lift (UScalar.cast .U128 smoothed_delay_ns)
            let cut_q16 ← i2 / i3
            let max_cut ← lift (UScalar.cast .U128 s.max_cut_q16)
            let eff_cut ← if cut_q16 ≤ max_cut then ok cut_q16 else ok max_cut
            let i4 ← lift (UScalar.cast .U128 swift.SWIFT_Q16)
            let factor ← i4 - eff_cut
            let i5 ← lift (UScalar.cast .U128 s.fcwnd_q16)
            let i6 ← i5 * factor
            let i7 ← lift (UScalar.cast .U128 swift.SWIFT_Q16)
            i6 / i7
          else ok (UScalar.cast .U128 s.fcwnd_q16)) = ok raw ∧
      raw.val =
        (if smoothed_delay_ns.val ≤ target.val then
          if s.fcwnd_q16.val ≥ SwiftSpec.Q16 then
            s.fcwnd_q16.val + (s.ai_q16.val * num_acked.val * SwiftSpec.Q16) / s.fcwnd_q16.val
          else s.fcwnd_q16.val + s.ai_q16.val * num_acked.val
        else if SwiftSpec.hasRttElapsed s.fabric_marker_ns.val now_ns.val rtt_ns.val then
          let cutQ16 := (s.beta_q16.val * (smoothed_delay_ns.val - target.val)) / smoothed_delay_ns.val
          let effCut := min cutQ16 s.max_cut_q16.val
          (s.fcwnd_q16.val * (SwiftSpec.Q16 - effCut)) / SwiftSpec.Q16
        else s.fcwnd_q16.val) := by
    by_cases hle : smoothed_delay_ns ≤ target
    · have hle' : smoothed_delay_ns.val ≤ target.val := hle
      have hai_le : s.ai_q16.val ≤ 2 ^ 32 - 1 := U32.le_max s.ai_q16
      have hack_le : num_acked.val ≤ 2 ^ 64 - 1 := U64.le_max num_acked
      have hfc_le : s.fcwnd_q16.val ≤ 2 ^ 32 :=
        hinv.fcwnd_hi.trans ((Nat.mul_le_mul_right _ hinv.max_cwnd_bound).trans (by decide))
      obtain ⟨p1, hp1, hp1v⟩ := success (U128.mul_spec (x := UScalar.cast .U128 s.ai_q16)
        (y := UScalar.cast .U128 num_acked) (by
          rw [cast_u32_u128, cast_u64_u128, u128_max_val]
          have : (2 ^ 32 - 1) * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by decide
          nlinarith))
      have hp1_le : p1.val ≤ (2 ^ 32 - 1) * (2 ^ 64 - 1) := by
        rw [hp1v, cast_u32_u128, cast_u64_u128]; exact Nat.mul_le_mul hai_le hack_le
      by_cases hfc : s.fcwnd_q16 ≥ swift.SWIFT_Q16
      · have hfc' : s.fcwnd_q16.val ≥ SwiftSpec.Q16 := by simpa [q16_val] using hfc
        obtain ⟨p2, hp2, hp2v⟩ := success (U128.mul_spec (x := p1) (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
          rw [cast_u64_u128, q16_val, u128_max_val]
          have : (2 ^ 32 - 1) * (2 ^ 64 - 1) * 65536 ≤ 2 ^ 128 - 1 := by decide
          simp only [SwiftSpec.Q16]; nlinarith))
        obtain ⟨inc, hinc, hincv⟩ := success (U128.div_spec p2 (y := UScalar.cast .U128 s.fcwnd_q16) (by
          rw [cast_u64_u128]; simp only [SwiftSpec.Q16] at hfc'; omega))
        have hinc_le : inc.val ≤ (2 ^ 32 - 1) * (2 ^ 64 - 1) * 65536 := by
          rw [hincv]
          exact (Nat.div_le_self _ _).trans (by
            rw [hp2v, cast_u64_u128, q16_val]; simp only [SwiftSpec.Q16]; nlinarith)
        obtain ⟨sum, hsum, hsumv⟩ := success (U128.add_spec (x := UScalar.cast .U128 s.fcwnd_q16) (y := inc) (by
          rw [cast_u64_u128, u128_max_val]
          have : 2 ^ 32 + (2 ^ 32 - 1) * (2 ^ 64 - 1) * 65536 ≤ 2 ^ 128 - 1 := by decide
          omega))
        refine ⟨sum, by simp [hle, hfc, lift, hp1, hp2, hinc, hsum], ?_⟩
        simp only [hle', hfc', ↓reduceIte, hsumv, hincv, hp2v, hp1v, cast_u64_u128, cast_u32_u128, q16_val]
      · have hfc' : ¬ s.fcwnd_q16.val ≥ SwiftSpec.Q16 := by simpa [q16_val] using hfc
        obtain ⟨sum, hsum, hsumv⟩ := success (U128.add_spec (x := UScalar.cast .U128 s.fcwnd_q16) (y := p1) (by
          rw [cast_u64_u128, u128_max_val]
          have : 2 ^ 32 + (2 ^ 32 - 1) * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by decide
          omega))
        refine ⟨sum, by simp [hle, hfc, lift, hp1, hsum], ?_⟩
        simp only [hle', hfc', ↓reduceIte, hsumv, hp1v, cast_u64_u128, cast_u32_u128]
    · have hgt' : target.val < smoothed_delay_ns.val := Nat.lt_of_not_ge hle
      have hnotle' : ¬ smoothed_delay_ns.val ≤ target.val := by omega
      simp only [hle, hnotle', ↓reduceIte, has_rtt_elapsed_refines, bind_ok]
      cases hel : SwiftSpec.hasRttElapsed s.fabric_marker_ns.val now_ns.val rtt_ns.val
      · exact ⟨UScalar.cast .U128 s.fcwnd_q16, by simp, by simp [cast_u64_u128]⟩
      · obtain ⟨ex, hex, hexv, _⟩ := success (U64.sub_spec (x := smoothed_delay_ns) (y := target) (by omega))
        have hex_le : ex.val ≤ 2 ^ 64 - 1 := U64.le_max ex
        obtain ⟨bp, hbp, hbpv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 s.beta_q16)
          (y := UScalar.cast .U128 ex) (by
            rw [cast_u32_u128, cast_u64_u128, u128_max_val]
            have := hinv.beta_le; simp only [SwiftSpec.Q16] at this
            have : 65536 * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by decide
            nlinarith))
        obtain ⟨cut, hcut, hcutv⟩ := success (U128.div_spec bp (y := UScalar.cast .U128 smoothed_delay_ns) (by
          rw [cast_u64_u128]; omega))
        let eff := if cut ≤ UScalar.cast .U128 s.max_cut_q16 then cut else UScalar.cast .U128 s.max_cut_q16
        have heff_ok : (if cut ≤ UScalar.cast .U128 s.max_cut_q16 then ok cut
            else ok (UScalar.cast .U128 s.max_cut_q16)) = ok eff := by
          dsimp only [eff]; split <;> rfl
        have heff_val : eff.val = min cut.val s.max_cut_q16.val := by
          dsimp only [eff]; split
          · rename_i h; have : cut.val ≤ s.max_cut_q16.val := by simpa [cast_u32_u128] using h
            omega
          · rename_i h; have : s.max_cut_q16.val < cut.val := by
              have := Nat.lt_of_not_ge h; simpa [cast_u32_u128] using this
            rw [cast_u32_u128]; omega
        have heff_lt : eff.val < SwiftSpec.Q16 := by
          rw [heff_val]; have := hinv.max_cut_lt; omega
        obtain ⟨fac, hfac, hfacv, _⟩ := success (U128.sub_spec (x := UScalar.cast .U128 swift.SWIFT_Q16) (y := eff) (by
          rw [cast_u64_u128, q16_val]; omega))
        have hfc_le : s.fcwnd_q16.val ≤ 2 ^ 32 :=
          hinv.fcwnd_hi.trans ((Nat.mul_le_mul_right _ hinv.max_cwnd_bound).trans (by decide))
        obtain ⟨prod, hprod, hprodv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 s.fcwnd_q16) (y := fac) (by
          rw [cast_u64_u128, hfacv, cast_u64_u128, q16_val, u128_max_val]
          exact (Nat.mul_le_mul hfc_le (Nat.sub_le _ _)).trans (by decide)))
        obtain ⟨res, hres, hresv⟩ := success (U128.div_spec prod (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
          rw [cast_u64_u128, q16_val]; decide))
        refine ⟨res, by simp only [hex, lift, hbp, hcut, heff_ok, hfac, hprod, hres, ↓reduceIte, bind_ok], ?_⟩
        simp only [hresv, hprodv, hfacv, heff_val, hcutv, hbpv, hexv, cast_u64_u128, cast_u32_u128,
          q16_val, ↓reduceIte]
  obtain ⟨raw, hraw_ok, hraw_val⟩ := hraw
  obtain ⟨nxt, hnxt, hnxtv⟩ := clamp_u128_to_u64_refines raw s.min_cwnd_q16 w_max (by
    rw [hwmax_eq]; exact hinv.min_le_max)
  have hnxt_bounds : s.min_cwnd_q16.val ≤ nxt.val ∧ nxt.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
    rw [hnxtv, hwmax_eq, SwiftSpec.clampNat]; have := hinv.min_le_max; omega
  have hspec_match : ∀ m : U64,
      (m.val = if nxt.val < s.fcwnd_q16.val ∨ nxt.val = s.min_cwnd_q16.val then now_ns.val
        else SwiftSpec.updateTimeMarker s.fabric_marker_ns.val now_ns.val rtt_ns.val) →
      (nxt.val, m.val) = SwiftSpec.computeFabricWindow (senderConfigOf s) s.fcwnd_q16.val
        s.fabric_marker_ns.val smoothed_delay_ns.val rtt_ns.val now_ns.val num_acked.val := by
    intro m hm
    unfold SwiftSpec.computeFabricWindow
    have ht' : SwiftSpec.fabricDelayTarget (senderConfigOf s).baseTargetNs (senderConfigOf s).hopNs
        (senderConfigOf s).forwardHops (senderConfigOf s).flowScaleNs s.fcwnd_q16.val
        (senderConfigOf s).minCwndQ16 (senderConfigOf s).maxCwndQ16 = target.val := htargetv.symm
    have hraw' : (if smoothed_delay_ns.val ≤ target.val then
          if s.fcwnd_q16.val ≥ SwiftSpec.Q16 then
            s.fcwnd_q16.val + ((senderConfigOf s).aiQ16 * num_acked.val * SwiftSpec.Q16) / s.fcwnd_q16.val
          else s.fcwnd_q16.val + (senderConfigOf s).aiQ16 * num_acked.val
        else if SwiftSpec.hasRttElapsed s.fabric_marker_ns.val now_ns.val rtt_ns.val = true then
          let cutQ16 := ((senderConfigOf s).betaQ16 * (smoothed_delay_ns.val - target.val)) / smoothed_delay_ns.val
          let effCut := min cutQ16 (senderConfigOf s).maxCutQ16
          (s.fcwnd_q16.val * (SwiftSpec.Q16 - effCut)) / SwiftSpec.Q16
        else s.fcwnd_q16.val) = raw.val := hraw_val.symm
    simp only [ht', hraw']
    have hcl' : SwiftSpec.clampNat raw.val (senderConfigOf s).minCwndQ16 (senderConfigOf s).maxCwndQ16 = nxt.val := by
      simp only [senderConfigOf, SenderConfig.maxCwndQ16, ← hwmax_eq, ← hnxtv]
    rw [hcl']
    simp only [senderConfigOf, hm]; rfl
  rw [hwmax, bind_ok, htarget, bind_ok, hraw_ok, bind_ok, hnxt, bind_ok]
  by_cases hlt : nxt < s.fcwnd_q16
  · have hlt' : nxt.val < s.fcwnd_q16.val := hlt
    refine ⟨⟨nxt, now_ns⟩, by simp only [hlt, ↓reduceIte], hspec_match now_ns (by simp [hlt']),
      hnxt_bounds.1, hnxt_bounds.2⟩
  · by_cases heq : nxt = s.min_cwnd_q16
    · have heq' : nxt.val = s.min_cwnd_q16.val := by rw [heq]
      refine ⟨⟨nxt, now_ns⟩, by rw [ite_eq_right hlt, ite_eq_left heq], hspec_match now_ns (by simp [heq']),
        hnxt_bounds.1, hnxt_bounds.2⟩
    · have hnot : ¬ (nxt.val < s.fcwnd_q16.val ∨ nxt.val = s.min_cwnd_q16.val) := by
        have h1 : ¬ nxt.val < s.fcwnd_q16.val := hlt
        have h2 : nxt.val ≠ s.min_cwnd_q16.val := fun e => heq (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨m, hm, hmv⟩ := update_time_marker_refines s.fabric_marker_ns now_ns rtt_ns
      refine ⟨⟨nxt, m⟩, by rw [ite_eq_right hlt, ite_eq_right heq, hm, bind_ok],
        hspec_match m (by simp [hnot, hmv]), hnxt_bounds.1, hnxt_bounds.2⟩

/-- `cut_for_loss` refines `SwiftSpec.cutForLoss`, and the window stays within its bounds. -/
theorem cut_for_loss_refines (s : image.SwiftGenerator) (w : swift.SwiftFabricWindow) (rtt now : U64) (hinv : SenderInv s)
    (low : s.min_cwnd_q16.val ≤ w.fcwnd_q16.val) (high : w.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16) :
    ∃ res, swift.cut_for_loss s w rtt now = ok res ∧
      (res.fcwnd_q16.val, res.fabric_marker_ns.val) =
        SwiftSpec.cutForLoss (senderConfigOf s) (w.fcwnd_q16.val, w.fabric_marker_ns.val) rtt.val now.val ∧
      s.min_cwnd_q16.val ≤ res.fcwnd_q16.val ∧ res.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
  unfold swift.cut_for_loss SwiftSpec.cutForLoss
  simp only [has_rtt_elapsed_refines, bind_ok]
  cases SwiftSpec.hasRttElapsed w.fabric_marker_ns.val now.val rtt.val
  · exact ⟨w, by simp, by simp, low, high⟩
  · obtain ⟨w_max, hwmax, hwmaxv⟩ := success (U64.mul_spec (x := s.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
      rw [q16_val, u64_max_val]
      have := hinv.max_cwnd_bound
      have : SwiftSpec.maxCwndPacketsBound * SwiftSpec.Q16 ≤ SwiftSpec.maxU64 := by decide
      nlinarith))
    have hwmax_eq : w_max.val = s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [hwmaxv, q16_val]
    obtain ⟨fac, hfac, hfacv, _⟩ := success (U128.sub_spec (x := UScalar.cast .U128 swift.SWIFT_Q16)
      (y := UScalar.cast .U128 s.max_cut_q16) (by
        rw [cast_u64_u128, cast_u32_u128, q16_val]; have := hinv.max_cut_lt; omega))
    have hfc_le : w.fcwnd_q16.val ≤ 2 ^ 32 :=
      high.trans ((Nat.mul_le_mul_right _ hinv.max_cwnd_bound).trans (by decide))
    obtain ⟨prod, hprod, hprodv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 w.fcwnd_q16) (y := fac) (by
      rw [cast_u64_u128, hfacv, cast_u64_u128, cast_u32_u128, q16_val, u128_max_val]
      exact (Nat.mul_le_mul hfc_le (Nat.sub_le _ _)).trans (by decide)))
    obtain ⟨raw, hraw, hrawv⟩ := success (U128.div_spec prod (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
      rw [cast_u64_u128, q16_val]; decide))
    obtain ⟨nxt, hnxt, hnxtv⟩ := clamp_u128_to_u64_refines raw s.min_cwnd_q16 w_max (by
      rw [hwmax_eq]; exact hinv.min_le_max)
    refine ⟨⟨nxt, now⟩, by simp [lift, hwmax, hfac, hprod, hraw, hnxt], ?_, ?_, ?_⟩
    · simp [SwiftSpec.lossCut, senderConfigOf, SwiftSpec.SenderConfig.maxCwndQ16, hnxtv, hwmax_eq, hrawv, hprodv, hfacv,
        q16_val]
    all_goals
      dsimp only; rw [hnxtv, hwmax_eq, SwiftSpec.clampNat]; have := hinv.min_le_max; omega

/-- `compute_nic_window` refines `SwiftSpec.computeNicWindow` (Falcon §§10.3.1, 10.3.6). -/
theorem compute_nic_window_refines (s : image.SwiftGenerator) (rx_level : U8)
    (rtt_ns now_ns : U64) (hinv : SenderInv s) :
    ∃ res, swift.compute_nic_window s rx_level rtt_ns now_ns = ok res ∧
      (res.ncwnd_q16.val, nicDirOf res.ncwnd_direction, res.nic_marker_ns.val) =
        SwiftSpec.computeNicWindow (senderConfigOf s) s.ncwnd_q16.val
          (nicDirOf s.ncwnd_direction) s.nic_marker_ns.val rx_level.val rtt_ns.val now_ns.val ∧
      s.min_cwnd_q16.val ≤ res.ncwnd_q16.val ∧
      res.ncwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
      res.ncwnd_direction.val ≤ 1 := by
  unfold swift.compute_nic_window SwiftSpec.computeNicWindow
  obtain ⟨w_max, hwmax, hwmaxv⟩ := success (U64.mul_spec (x := s.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
    rw [q16_val, u64_max_val]
    have := hinv.max_cwnd_bound
    have : SwiftSpec.maxCwndPacketsBound * SwiftSpec.Q16 ≤ SwiftSpec.maxU64 := by decide
    nlinarith))
  have hwmax_eq : w_max.val = s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [hwmaxv, q16_val]
  have hnc_le : s.ncwnd_q16.val ≤ 2 ^ 32 :=
    hinv.ncwnd_hi.trans ((Nat.mul_le_mul_right _ hinv.max_cwnd_bound).trans (by decide))
  have hai_le : s.ai_q16.val ≤ 2 ^ 32 - 1 := U32.le_max s.ai_q16
  have hpair : ∃ (dir : U8) (raw : U128),
      (if rx_level < s.rx_target then
          if s.ncwnd_direction = swift.SWIFT_NIC_DECREASE then do
            let i ← lift (UScalar.cast .U128 s.ncwnd_q16)
            let i1 ← lift (UScalar.cast .U128 s.ai_q16)
            let raw1 ← i + i1
            ok (swift.SWIFT_NIC_INCREASE, raw1)
          else do
            let b ← swift.has_rtt_elapsed s.nic_marker_ns now_ns rtt_ns
            if b then
              let i ← lift (UScalar.cast .U128 s.ncwnd_q16)
              let i1 ← lift (UScalar.cast .U128 s.ai_q16)
              let raw1 ← i + i1
              ok (swift.SWIFT_NIC_INCREASE, raw1)
            else
              let raw1 ← lift (UScalar.cast .U128 s.ncwnd_q16)
              ok (s.ncwnd_direction, raw1)
        else do
          let b ← swift.has_rtt_elapsed s.nic_marker_ns now_ns rtt_ns
          if b then
            let i ← rx_level - s.rx_target
            let rx_delta ← lift (UScalar.cast .U128 i)
            let i1 ← lift (UScalar.cast .U128 swift.SWIFT_Q16)
            let i2 ← i1 * rx_delta
            let i3 ← lift (UScalar.cast .U128 rx_level)
            let cut_q16 ← i2 / i3
            let max_cut ← lift (UScalar.cast .U128 s.max_cut_q16)
            let eff_cut ← if cut_q16 ≤ max_cut then ok cut_q16 else ok max_cut
            let i4 ← lift (UScalar.cast .U128 swift.SWIFT_Q16)
            let factor ← i4 - eff_cut
            let i5 ← lift (UScalar.cast .U128 s.ncwnd_q16)
            let i6 ← i5 * factor
            let i7 ← lift (UScalar.cast .U128 swift.SWIFT_Q16)
            let raw1 ← i6 / i7
            ok (swift.SWIFT_NIC_DECREASE, raw1)
          else
            let raw1 ← lift (UScalar.cast .U128 s.ncwnd_q16)
            ok (s.ncwnd_direction, raw1)) = ok (dir, raw) ∧
      dir.val ≤ 1 ∧
      (raw.val, nicDirOf dir) =
        (if rx_level.val < s.rx_target.val then
          if nicDirOf s.ncwnd_direction = .decrease ∨
              SwiftSpec.hasRttElapsed s.nic_marker_ns.val now_ns.val rtt_ns.val then
            (s.ncwnd_q16.val + s.ai_q16.val, NicDirection.increase)
          else (s.ncwnd_q16.val, nicDirOf s.ncwnd_direction)
        else if SwiftSpec.hasRttElapsed s.nic_marker_ns.val now_ns.val rtt_ns.val then
          let cutQ16 := (SwiftSpec.Q16 * (rx_level.val - s.rx_target.val)) / rx_level.val
          let effCut := min cutQ16 s.max_cut_q16.val
          ((s.ncwnd_q16.val * (SwiftSpec.Q16 - effCut)) / SwiftSpec.Q16, NicDirection.decrease)
        else (s.ncwnd_q16.val, nicDirOf s.ncwnd_direction)) := by
    by_cases hlt : rx_level < s.rx_target
    · have hlt' : rx_level.val < s.rx_target.val := hlt
      obtain ⟨sum, hsum, hsumv⟩ := success (U128.add_spec (x := UScalar.cast .U128 s.ncwnd_q16)
        (y := UScalar.cast .U128 s.ai_q16) (by
          rw [cast_u64_u128, cast_u32_u128, u128_max_val]; omega))
      by_cases hdec : s.ncwnd_direction = swift.SWIFT_NIC_DECREASE
      · have hdec' : nicDirOf s.ncwnd_direction = .decrease := (nicDirOf_eq_dec_iff _ hinv.dir_valid).mp hdec
        refine ⟨swift.SWIFT_NIC_INCREASE, sum, by simp [hlt, hdec, lift, hsum], by simp, ?_⟩
        simp [hlt', hdec', hsumv, cast_u64_u128, cast_u32_u128, nicDirOf_inc]
      · have hndec' : nicDirOf s.ncwnd_direction ≠ .decrease :=
          fun e => hdec ((nicDirOf_eq_dec_iff _ hinv.dir_valid).mpr e)
        simp only [hlt, hdec, ↓reduceIte, has_rtt_elapsed_refines, bind_ok, hlt', hndec', false_or]
        cases hel : SwiftSpec.hasRttElapsed s.nic_marker_ns.val now_ns.val rtt_ns.val
        · exact ⟨s.ncwnd_direction, UScalar.cast .U128 s.ncwnd_q16, by simp [lift], hinv.dir_valid,
            by simp [cast_u64_u128]⟩
        · refine ⟨swift.SWIFT_NIC_INCREASE, sum, by simp [lift, hsum], by simp, ?_⟩
          simp [hsumv, cast_u64_u128, cast_u32_u128, nicDirOf_inc]
    · have hge' : s.rx_target.val ≤ rx_level.val := Nat.not_lt.mp hlt
      have hnotlt' : ¬ rx_level.val < s.rx_target.val := hlt
      simp only [hlt, hnotlt', ↓reduceIte, has_rtt_elapsed_refines, bind_ok]
      cases hel : SwiftSpec.hasRttElapsed s.nic_marker_ns.val now_ns.val rtt_ns.val
      · exact ⟨s.ncwnd_direction, UScalar.cast .U128 s.ncwnd_q16, by simp [lift], hinv.dir_valid,
          by simp [cast_u64_u128]⟩
      · obtain ⟨d, hd, hdv, _⟩ := success (U8.sub_spec (x := rx_level) (y := s.rx_target) hge')
        obtain ⟨qp, hqp, hqpv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 swift.SWIFT_Q16)
          (y := UScalar.cast .U128 d) (by
            rw [cast_u64_u128, cast_u8_u128, q16_val, u128_max_val]
            have := d.hBounds; simp [U8.numBits, SwiftSpec.Q16] at this ⊢; omega))
        obtain ⟨cut, hcut, hcutv⟩ := success (U128.div_spec qp (y := UScalar.cast .U128 rx_level) (by
          rw [cast_u8_u128]; have := hinv.rx_target_pos; omega))
        let eff := if cut ≤ UScalar.cast .U128 s.max_cut_q16 then cut else UScalar.cast .U128 s.max_cut_q16
        have heff_ok : (if cut ≤ UScalar.cast .U128 s.max_cut_q16 then ok cut
            else ok (UScalar.cast .U128 s.max_cut_q16)) = ok eff := by
          dsimp only [eff]; split <;> rfl
        have heff_val : eff.val = min cut.val s.max_cut_q16.val := by
          dsimp only [eff]; split
          · rename_i h; have : cut.val ≤ s.max_cut_q16.val := by simpa [cast_u32_u128] using h
            omega
          · rename_i h; have : s.max_cut_q16.val < cut.val := by
              have := Nat.lt_of_not_ge h; simpa [cast_u32_u128] using this
            rw [cast_u32_u128]; omega
        have heff_lt : eff.val < SwiftSpec.Q16 := by
          rw [heff_val]; have := hinv.max_cut_lt; omega
        obtain ⟨fac, hfac, hfacv, _⟩ := success (U128.sub_spec (x := UScalar.cast .U128 swift.SWIFT_Q16) (y := eff) (by
          rw [cast_u64_u128, q16_val]; omega))
        obtain ⟨prod, hprod, hprodv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 s.ncwnd_q16) (y := fac) (by
          rw [cast_u64_u128, hfacv, cast_u64_u128, q16_val, u128_max_val]
          exact (Nat.mul_le_mul hnc_le (Nat.sub_le _ _)).trans (by decide)))
        obtain ⟨res, hres, hresv⟩ := success (U128.div_spec prod (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
          rw [cast_u64_u128, q16_val]; decide))
        refine ⟨swift.SWIFT_NIC_DECREASE, res,
          by simp only [hd, lift, hqp, hcut, heff_ok, hfac, hprod, hres, ↓reduceIte, bind_ok], by simp, ?_⟩
        simp only [hresv, hprodv, hfacv, heff_val, hcutv, hqpv, hdv, cast_u64_u128, cast_u8_u128,
          q16_val, nicDirOf_dec, ↓reduceIte]
  obtain ⟨dir, raw, hpair_ok, hdir_le, hpair_val⟩ := hpair
  obtain ⟨nxt, hnxt, hnxtv⟩ := clamp_u128_to_u64_refines raw s.min_cwnd_q16 w_max (by
    rw [hwmax_eq]; exact hinv.min_le_max)
  have hnxt_bounds : s.min_cwnd_q16.val ≤ nxt.val ∧ nxt.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
    rw [hnxtv, hwmax_eq, SwiftSpec.clampNat]; have := hinv.min_le_max; omega
  rw [hwmax, bind_ok, hpair_ok, bind_ok_pair, hnxt, bind_ok]
  have hspec_match : ∀ m : U64,
      (m.val =
        if nxt.val < s.ncwnd_q16.val ∨ nxt.val = s.min_cwnd_q16.val then now_ns.val
        else if nxt.val > s.ncwnd_q16.val ∨ nxt.val = s.max_cwnd_packets.val * SwiftSpec.Q16 then now_ns.val
        else SwiftSpec.updateTimeMarker s.nic_marker_ns.val now_ns.val rtt_ns.val) →
      (nxt.val, nicDirOf dir, m.val) =
        SwiftSpec.computeNicWindow (senderConfigOf s) s.ncwnd_q16.val
          (nicDirOf s.ncwnd_direction) s.nic_marker_ns.val rx_level.val rtt_ns.val now_ns.val := by
    intro m hm
    unfold SwiftSpec.computeNicWindow
    have hpair' :
        (if rx_level.val < (senderConfigOf s).rxTarget then
          if nicDirOf s.ncwnd_direction = .decrease ∨
              SwiftSpec.hasRttElapsed s.nic_marker_ns.val now_ns.val rtt_ns.val = true then
            (s.ncwnd_q16.val + (senderConfigOf s).aiQ16, NicDirection.increase)
          else (s.ncwnd_q16.val, nicDirOf s.ncwnd_direction)
        else if SwiftSpec.hasRttElapsed s.nic_marker_ns.val now_ns.val rtt_ns.val = true then
          let cutQ16 := (SwiftSpec.Q16 * (rx_level.val - (senderConfigOf s).rxTarget)) / rx_level.val
          let effCut := min cutQ16 (senderConfigOf s).maxCutQ16
          ((s.ncwnd_q16.val * (SwiftSpec.Q16 - effCut)) / SwiftSpec.Q16, NicDirection.decrease)
        else (s.ncwnd_q16.val, nicDirOf s.ncwnd_direction)) = (raw.val, nicDirOf dir) := hpair_val.symm
    simp only [hpair']
    have hcl' : SwiftSpec.clampNat raw.val (senderConfigOf s).minCwndQ16 (senderConfigOf s).maxCwndQ16 = nxt.val := by
      simp only [senderConfigOf, SenderConfig.maxCwndQ16, ← hwmax_eq, ← hnxtv]
    rw [hcl']
    simp only [senderConfigOf, SenderConfig.maxCwndQ16, hm]; rfl
  by_cases c1 : nxt < s.ncwnd_q16
  · have c1' : nxt.val < s.ncwnd_q16.val := c1
    refine ⟨⟨nxt, dir, now_ns⟩, by rw [ite_eq_left c1], hspec_match now_ns (by simp [c1']),
      hnxt_bounds.1, hnxt_bounds.2, hdir_le⟩
  · by_cases c2 : nxt = s.min_cwnd_q16
    · have c2' : nxt.val = s.min_cwnd_q16.val := by rw [c2]
      refine ⟨⟨nxt, dir, now_ns⟩, by rw [ite_eq_right c1, ite_eq_left c2], hspec_match now_ns (by simp [c2']),
        hnxt_bounds.1, hnxt_bounds.2, hdir_le⟩
    · have hc12 : ¬ (nxt.val < s.ncwnd_q16.val ∨ nxt.val = s.min_cwnd_q16.val) := by
        have h1 : ¬ nxt.val < s.ncwnd_q16.val := c1
        have h2 : nxt.val ≠ s.min_cwnd_q16.val := fun e => c2 (UScalar.eq_of_val_eq e)
        omega
      by_cases c3 : nxt > s.ncwnd_q16
      · have c3' : nxt.val > s.ncwnd_q16.val := c3
        refine ⟨⟨nxt, dir, now_ns⟩, by rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3],
          hspec_match now_ns (by simp [hc12, c3']), hnxt_bounds.1, hnxt_bounds.2, hdir_le⟩
      · by_cases c4 : nxt = w_max
        · have c4' : nxt.val = s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [c4, hwmax_eq]
          refine ⟨⟨nxt, dir, now_ns⟩, by rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4],
            hspec_match now_ns (by simp [hc12, c4']), hnxt_bounds.1, hnxt_bounds.2, hdir_le⟩
        · have hc34 : ¬ (nxt.val > s.ncwnd_q16.val ∨ nxt.val = s.max_cwnd_packets.val * SwiftSpec.Q16) := by
            have h3 : ¬ nxt.val > s.ncwnd_q16.val := c3
            have h4 : nxt.val ≠ s.max_cwnd_packets.val * SwiftSpec.Q16 := fun e =>
              c4 (UScalar.eq_of_val_eq (by rw [hwmax_eq]; exact e))
            omega
          obtain ⟨m, hm, hmv⟩ := update_time_marker_refines s.nic_marker_ns now_ns rtt_ns
          refine ⟨⟨nxt, dir, m⟩, by rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, hm, bind_ok],
            hspec_match m (by simp [hc12, hc34, hmv]), hnxt_bounds.1, hnxt_bounds.2, hdir_le⟩

/-- `compute_nic_resource_nack` refines `SwiftSpec.computeNicResourceNack` (Falcon §10.3.3). -/
theorem compute_nic_resource_nack_refines (s : image.SwiftGenerator) (rtt_ns now_ns : U64)
    (hinv : SenderInv s) :
    ∃ res, swift.compute_nic_resource_nack s rtt_ns now_ns = ok res ∧
      (res.ncwnd_q16.val, nicDirOf res.ncwnd_direction, res.nic_marker_ns.val) =
        SwiftSpec.computeNicResourceNack (senderConfigOf s) s.ncwnd_q16.val
          (nicDirOf s.ncwnd_direction) s.nic_marker_ns.val rtt_ns.val now_ns.val ∧
      s.min_cwnd_q16.val ≤ res.ncwnd_q16.val ∧
      res.ncwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
      res.ncwnd_direction.val ≤ 1 := by
  unfold swift.compute_nic_resource_nack SwiftSpec.computeNicResourceNack
  obtain ⟨w_max, hwmax, hwmaxv⟩ := success (U64.mul_spec (x := s.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
    rw [q16_val, u64_max_val]
    have := hinv.max_cwnd_bound
    have : SwiftSpec.maxCwndPacketsBound * SwiftSpec.Q16 ≤ SwiftSpec.maxU64 := by decide
    nlinarith))
  have hwmax_eq : w_max.val = s.max_cwnd_packets.val * SwiftSpec.Q16 := by rw [hwmaxv, q16_val]
  obtain ⟨fac, hfac, hfacv, _⟩ := success (U128.sub_spec (x := UScalar.cast .U128 swift.SWIFT_Q16)
    (y := UScalar.cast .U128 s.max_cut_q16) (by
      rw [cast_u64_u128, cast_u32_u128, q16_val]; have := hinv.max_cut_lt; omega))
  have hnc_le : s.ncwnd_q16.val ≤ 2 ^ 32 :=
    hinv.ncwnd_hi.trans ((Nat.mul_le_mul_right _ hinv.max_cwnd_bound).trans (by decide))
  obtain ⟨prod, hprod, hprodv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 s.ncwnd_q16) (y := fac) (by
    rw [cast_u64_u128, hfacv, cast_u64_u128, cast_u32_u128, q16_val, u128_max_val]
    exact (Nat.mul_le_mul hnc_le (Nat.sub_le _ _)).trans (by decide)))
  obtain ⟨raw, hraw, hrawv⟩ := success (U128.div_spec prod (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
    rw [cast_u64_u128, q16_val]; decide))
  obtain ⟨nxt, hnxt, hnxtv⟩ := clamp_u128_to_u64_refines raw s.min_cwnd_q16 w_max (by
    rw [hwmax_eq]; exact hinv.min_le_max)
  have hnxt_bounds : s.min_cwnd_q16.val ≤ nxt.val ∧ nxt.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
    rw [hnxtv, hwmax_eq, SwiftSpec.clampNat]; have := hinv.min_le_max; omega
  have hnxt_eq : nxt.val = SwiftSpec.clampNat
      ((s.ncwnd_q16.val * (SwiftSpec.Q16 - s.max_cut_q16.val)) / SwiftSpec.Q16)
      s.min_cwnd_q16.val (s.max_cwnd_packets.val * SwiftSpec.Q16) := by
    rw [hnxtv, hwmax_eq, hrawv, hprodv, hfacv, cast_u64_u128, cast_u64_u128, cast_u32_u128, q16_val]
  by_cases hinc : s.ncwnd_direction = swift.SWIFT_NIC_INCREASE
  · have hinc' : nicDirOf s.ncwnd_direction = .increase := (nicDirOf_eq_inc_iff _).mp hinc
    refine ⟨⟨nxt, swift.SWIFT_NIC_DECREASE, now_ns⟩,
      by simp [hinc, hwmax, lift, hfac, hprod, hraw, hnxt], ?_, hnxt_bounds.1, hnxt_bounds.2, by simp⟩
    simp [hinc', senderConfigOf, SenderConfig.maxCwndQ16, hnxt_eq, nicDirOf_dec]
  · have hninc' : nicDirOf s.ncwnd_direction ≠ .increase :=
      fun e => hinc ((nicDirOf_eq_inc_iff _).mpr e)
    simp only [hinc, ↓reduceIte, has_rtt_elapsed_refines, bind_ok, hninc', false_or]
    cases hel : SwiftSpec.hasRttElapsed s.nic_marker_ns.val now_ns.val rtt_ns.val
    · exact ⟨⟨s.ncwnd_q16, s.ncwnd_direction, s.nic_marker_ns⟩, by simp, rfl,
        hinv.ncwnd_lo, hinv.ncwnd_hi, hinv.dir_valid⟩
    · refine ⟨⟨nxt, swift.SWIFT_NIC_DECREASE, now_ns⟩,
        by simp [hwmax, lift, hfac, hprod, hraw, hnxt], ?_, hnxt_bounds.1, hnxt_bounds.2, by simp⟩
      simp [senderConfigOf, SenderConfig.maxCwndQ16, hnxt_eq, nicDirOf_dec]

theorem compute_nic_for_feedback_refines (s : image.SwiftGenerator) (kind : swift.SwiftFeedbackKind)
    (rx_level : U8) (rtt_ns now_ns : U64) (hinv : SenderInv s) :
    ∃ res, swift.compute_nic_for_feedback s kind rx_level rtt_ns now_ns = ok res ∧
      (res.ncwnd_q16.val, nicDirOf res.ncwnd_direction, res.nic_marker_ns.val) =
        (match feedbackKindOf kind with
         | .resourceNack =>
             SwiftSpec.computeNicResourceNack (senderConfigOf s) s.ncwnd_q16.val
               (nicDirOf s.ncwnd_direction) s.nic_marker_ns.val rtt_ns.val now_ns.val
         | .ack | .nack =>
             SwiftSpec.computeNicWindow (senderConfigOf s) s.ncwnd_q16.val
               (nicDirOf s.ncwnd_direction) s.nic_marker_ns.val rx_level.val rtt_ns.val now_ns.val) ∧
      s.min_cwnd_q16.val ≤ res.ncwnd_q16.val ∧
      res.ncwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 ∧
      res.ncwnd_direction.val ≤ 1 := by
  cases kind with
  | Ack => exact compute_nic_window_refines s rx_level rtt_ns now_ns hinv
  | Nack => exact compute_nic_window_refines s rx_level rtt_ns now_ns hinv
  | ResourceNack => exact compute_nic_resource_nack_refines s rtt_ns now_ns hinv

theorem validate_feedback_header_refines (s : image.SwiftGenerator) (be : U64)
    (k : swift.SwiftFeedbackKind) (h : image.SwiftAckHeader) (now : U64) :
    if ackMetaValidNat h.meta.val then
      let sh := feedbackHeaderOf k h
      if !sh.departed then
        swift.validate_feedback_header s be h now = ok (.Err .UnstampedPacket)
      else if sh.t1Ns > now.val ∨ now.val > SwiftSpec.maxSwiftTimeNs ∨
          sh.turnaroundOrT2Ns > now.val - sh.t1Ns then
        swift.validate_feedback_header s be h now = ok (.Err .NonMonotoneTimestamp)
      else if sh.rxBufferLevel > SwiftSpec.maxRxLevel ∨ sh.acknowledgment > be.val ∨
          !SwiftSpec.aligned s.mtu_bytes.val s.total_bytes.val sh.acknowledgment then
        swift.validate_feedback_header s be h now = ok (.Err .InconsistentPacket)
      else
        ∃ sample, swift.validate_feedback_header s be h now = ok (.Ok sample) ∧
          sample.rtt_ns.val = now.val - sh.t1Ns ∧
          sample.fabric_delay_ns.val = (now.val - sh.t1Ns) - sh.turnaroundOrT2Ns ∧
          sample.rx_level.val = sh.rxBufferLevel
    else
      swift.validate_feedback_header s be h now = ok (.Err .InconsistentPacket) := by
  unfold swift.validate_feedback_header
  rw [ack_meta_valid_refines]
  simp only [bind_ok]
  cases hv : ackMetaValidNat h.meta.val
  · simp
  · simp only [↓reduceIte]
    rw [ack_meta_departed_refines]
    simp only [bind_ok]
    cases hdep : ackMetaDepartedNat h.meta.val
    · simp [feedbackHeaderOf, hdep]
    · simp only [feedbackHeaderOf, hdep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases ht1 : h.t1_ns > now
      · have ht1' : h.t1_ns.val > now.val := ht1
        simp [ht1, ht1']
      · have ht1_le : h.t1_ns.val ≤ now.val := Nat.not_lt.mp ht1
        rw [swift_max_time_ns_ok]
        simp only [ht1, ↓reduceIte, bind_ok]
        by_cases hnow : now > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)
        · have hnow' : now.val > SwiftSpec.maxSwiftTimeNs := hnow
          simp [hnow, hnow']
        · have hnow_le : now.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp hnow
          obtain ⟨rtt, hrtt, hrttv, _⟩ := success (U64.sub_spec (x := now) (y := h.t1_ns) ht1_le)
          obtain ⟨turn, hturn, hturnv⟩ := ack_meta_time_refines h.meta
          simp only [hnow, ↓reduceIte, hrtt, hturn, bind_ok]
          by_cases hturn_gt : turn > rtt
          · have hturn_gt' : ackMetaTimeNat h.meta.val > now.val - h.t1_ns.val := by
              rw [← hturnv, ← hrttv]; exact hturn_gt
            simp [hturn_gt, hturn_gt']
          · have hturn_le : turn.val ≤ rtt.val := Nat.not_lt.mp hturn_gt
            have hnot_nm : ¬ (h.t1_ns.val > now.val ∨ now.val > SwiftSpec.maxSwiftTimeNs ∨
                ackMetaTimeNat h.meta.val > now.val - h.t1_ns.val) := by
              rw [← hturnv, ← hrttv]; omega
            obtain ⟨lvl, hlvl, hlvlv⟩ := ack_meta_level_refines h.meta
            have hlvl_le : ¬ (lvl > swift.SWIFT_MAX_RX_LEVEL) := by
              intro hc; have : SwiftSpec.maxRxLevel < lvl.val := by simpa [max_rx_level_val] using hc
              rw [hlvlv, ackMetaLevelNat, SwiftSpec.maxRxLevel] at this; omega
            have hlvl_le' : ¬ ackMetaLevelNat h.meta.val > SwiftSpec.maxRxLevel := by
              rw [ackMetaLevelNat, SwiftSpec.maxRxLevel]; omega
            simp only [hturn_gt, hnot_nm, ↓reduceIte, hlvl, hlvl_le, hlvl_le', false_or, bind_ok]
            by_cases hack : h.acknowledgment > be
            · have hack' : h.acknowledgment.val > be.val := hack
              simp [hack, hack']
            · have hack_le : ¬ h.acknowledgment.val > be.val := hack
              simp only [hack, hack_le, false_or, ↓reduceIte, aligned_refines, bind_ok]
              cases hal : SwiftSpec.aligned s.mtu_bytes.val s.total_bytes.val h.acknowledgment.val
              · simp
              · obtain ⟨fd, hfd, hfdv, _⟩ := success (U64.sub_spec (x := rtt) (y := turn) hturn_le)
                refine ⟨⟨rtt, fd, lvl⟩, by simp [hfd], hrttv, ?_, hlvlv⟩
                rw [hfdv, hrttv, hturnv]

private theorem bind_left {α β : Type} {x y : Result α} (same : x = y) (f : α → Result β) : Std.bind x f = Std.bind y f := by
  rw [same]

/-- The cut after the ACK rule in `apply_feedback_windows`: only a NACK that reports a loss cuts. -/
private theorem feedback_cut (s : image.SwiftGenerator) (kind : swift.SwiftFeedbackKind) (w : swift.SwiftFabricWindow) (rtt now : U64)
    (hinv : SenderInv s) (low : s.min_cwnd_q16.val ≤ w.fcwnd_q16.val) (high : w.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16) :
    ∃ b res, (match (generalizing := false) kind with | .Ack => ok false | .Nack => ok true | .ResourceNack => ok false) = ok b ∧
      (if b then swift.cut_for_loss s w rtt now else ok w) = ok res ∧
      (kind = .Nack → SwiftSpec.cutForLoss (senderConfigOf s) (w.fcwnd_q16.val, w.fabric_marker_ns.val) rtt.val now.val =
        (res.fcwnd_q16.val, res.fabric_marker_ns.val)) ∧ (kind ≠ .Nack → res = w) ∧
      s.min_cwnd_q16.val ≤ res.fcwnd_q16.val ∧ res.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
  cases kind with
  | Ack | ResourceNack => exact ⟨false, w, rfl, rfl, nofun, fun _ => rfl, low, high⟩
  | Nack =>
    obtain ⟨res, run, same, bounds⟩ := cut_for_loss_refines s w rtt now hinv low high
    exact ⟨true, res, rfl, run, fun _ => same.symm, fun no => absurd rfl no, bounds⟩

/-- `on_feedback` refines `SwiftSpec.applyFeedback` on every valid-metadata feedback packet
    (and refuses corrupted metadata reserved bits with `InconsistentPacket`), preserving `SenderInv`. -/
theorem on_feedback_refines (s : image.SwiftGenerator) (be pe : U64) (p : LeanGuard.Days.Turn.Pacer) (table : swift.SwiftScaleTable)
    (kind : swift.SwiftFeedbackKind) (h : image.SwiftAckHeader) (now : U64)
    (hinv : SenderInv s) (htable : ScaleTableMatches s table) (hbe : be.val ≤ s.total_bytes.val) :
    if ackMetaValidNat h.meta.val then
      ∃ res s', swift.on_feedback s be table kind h now = ok (res, s') ∧
        match res, SwiftSpec.applyFeedback (senderConfigOf s) (senderStateOf s be pe p) now.val (feedbackHeaderOf kind h) with
        | .Ok out, .ok sr =>
            Steady s s' ∧
            senderStateOf s' be pe p = sr.state ∧
            out.superseded_rto_ns.map (·.val) = sr.supersededRtoNs ∧
            out.new_rto_ns.map (·.val) = sr.newRtoNs ∧
            out.completed_now = sr.completedNow ∧
            SenderInv s'
        | .Err e, .error se => refusalOf e = se
        | _, _ => False
    else
      ∃ s', swift.on_feedback s be table kind h now = ok (.Err .InconsistentPacket, s') := by
  have hval := validate_feedback_header_refines s be kind h now
  unfold swift.on_feedback
  cases hv : ackMetaValidNat h.meta.val
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hval ⊢
    exact ⟨s, by simp [hval, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]⟩
  · simp only [hv, ↓reduceIte] at hval ⊢
    unfold SwiftSpec.applyFeedback
    set sh := feedbackHeaderOf kind h
    by_cases c_dep : !sh.departed
    · rw [ite_eq_left c_dep] at hval
      exact ⟨.Err .UnstampedPacket, s,
        by simp [hval, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        by simp [c_dep, refusalOf]⟩
    · rw [ite_eq_right c_dep] at hval
      by_cases c_nm1 : sh.t1Ns > now.val ∨ now.val > SwiftSpec.maxSwiftTimeNs
      · have c_nm : sh.t1Ns > now.val ∨ now.val > SwiftSpec.maxSwiftTimeNs ∨
            sh.turnaroundOrT2Ns > now.val - sh.t1Ns := by omega
        rw [ite_eq_left c_nm] at hval
        exact ⟨.Err .NonMonotoneTimestamp, s,
          by simp [hval, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
          by simp [c_dep, c_nm1, refusalOf]⟩
      · by_cases c_nm2 : sh.turnaroundOrT2Ns > now.val - sh.t1Ns
        · have c_nm : sh.t1Ns > now.val ∨ now.val > SwiftSpec.maxSwiftTimeNs ∨
              sh.turnaroundOrT2Ns > now.val - sh.t1Ns := Or.inr (Or.inr c_nm2)
          rw [ite_eq_left c_nm] at hval
          exact ⟨.Err .NonMonotoneTimestamp, s,
            by simp [hval, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
            by simp [c_dep, c_nm1, c_nm2, refusalOf]⟩
        · have c_nm : ¬ (sh.t1Ns > now.val ∨ now.val > SwiftSpec.maxSwiftTimeNs ∨
              sh.turnaroundOrT2Ns > now.val - sh.t1Ns) := by omega
          rw [ite_eq_right c_nm] at hval
          by_cases c_lvl : sh.rxBufferLevel > SwiftSpec.maxRxLevel
          · rw [ite_eq_left (Or.inl c_lvl)] at hval
            exact ⟨.Err .InconsistentPacket, s,
              by simp [hval, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
              by simp [c_dep, c_nm1, c_nm2, c_lvl, refusalOf]⟩
          · by_cases c_ack : sh.acknowledgment > be.val ∨
                !SwiftSpec.aligned s.mtu_bytes.val s.total_bytes.val sh.acknowledgment
            · rw [ite_eq_left (Or.inr c_ack)] at hval
              refine ⟨.Err .InconsistentPacket, s,
                by simp [hval, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], ?_⟩
              rcases c_ack with h1 | h2
              · simp [c_dep, c_nm1, c_nm2, c_lvl, h1, senderConfigOf, senderStateOf, refusalOf]
              · simp at h2
                simp [c_dep, c_nm1, c_nm2, c_lvl, h2, senderConfigOf, senderStateOf, refusalOf]
            · have c_inc : ¬ (sh.rxBufferLevel > SwiftSpec.maxRxLevel ∨ sh.acknowledgment > be.val ∨
                  !SwiftSpec.aligned s.mtu_bytes.val s.total_bytes.val sh.acknowledgment) := by tauto
              rw [ite_eq_right c_inc] at hval
              obtain ⟨sample, hsample, hrttv, hfdv, hlvlv⟩ := hval
              have hack_le_be : h.acknowledgment.val ≤ be.val := by
                have : ¬ sh.acknowledgment > be.val := fun hc => c_ack (Or.inl hc)
                simp only [sh, feedbackHeaderOf] at this; omega
              have c_ack' : ¬ (sh.acknowledgment > (senderStateOf s be pe p).bytesEmitted ∨
                  !SwiftSpec.aligned (senderConfigOf s).mtuBytes (senderConfigOf s).totalBytes sh.acknowledgment) := c_ack
              simp only [hsample, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
                c_dep, c_nm1, c_nm2, c_lvl, c_ack', Bool.false_eq_true, ↓reduceIte]
              by_cases hfin : s.snd_una ≥ s.total_bytes
              · have hfin' : (senderStateOf s be pe p).sndUna ≥ (senderConfigOf s).totalBytes := hfin
                exact ⟨.Ok ⟨none, none, false, none, none⟩, s, by simp only [hfin, ↓reduceIte],
                  by simp only [hfin', true_or, ↓reduceIte]; simp [hinv, Steady.refl]⟩
              · by_cases hstale : h.acknowledgment < s.snd_una
                · have hstale' : sh.acknowledgment < (senderStateOf s be pe p).sndUna := hstale
                  exact ⟨.Ok ⟨none, none, false, none, none⟩, s, by simp only [hfin, hstale, ↓reduceIte],
                    by simp only [hstale', or_true, ↓reduceIte]; simp [hinv, Steady.refl]⟩
                · have hnot_skip : ¬ ((senderStateOf s be pe p).sndUna ≥ (senderConfigOf s).totalBytes ∨
                      sh.acknowledgment < (senderStateOf s be pe p).sndUna) := by
                    have h1 : ¬ s.snd_una.val ≥ s.total_bytes.val := hfin
                    have h2 : ¬ sh.acknowledgment < s.snd_una.val := hstale
                    simp only [senderStateOf, senderConfigOf]; omega
                  have hack_ge_una : s.snd_una.val ≤ h.acknowledgment.val := Nat.not_lt.mp hstale
                  simp only [hfin, hstale, hnot_skip, ↓reduceIte]
                  -- Evaluate `apply_feedback_frontier`
                  have hema_step : ∃ srtt' sdelay',
                      (if s.has_sample then do
                          let i2 ← swift.ema_update_u64 s.smoothed_rtt_ns sample.rtt_ns s.ema_q16
                          let i3 ← swift.ema_update_u64 s.smoothed_delay_ns sample.fabric_delay_ns s.ema_q16
                          ok (i2, i3, s.has_sample)
                        else ok (sample.rtt_ns, sample.fabric_delay_ns, true)) =
                        ok (srtt', sdelay', true) ∧
                      (srtt'.val, sdelay'.val) =
                        (if !s.has_sample then (now.val - sh.t1Ns, now.val - sh.t1Ns - sh.turnaroundOrT2Ns)
                         else (SwiftSpec.emaUpdate s.smoothed_rtt_ns.val (now.val - sh.t1Ns) s.ema_q16.val,
                               SwiftSpec.emaUpdate s.smoothed_delay_ns.val (now.val - sh.t1Ns - sh.turnaroundOrT2Ns) s.ema_q16.val)) := by
                    cases hsamp : s.has_sample
                    · exact ⟨sample.rtt_ns, sample.fabric_delay_ns, by simp, by simp [hrttv, hfdv]⟩
                    · obtain ⟨sr, hsr, hsrv⟩ := ema_update_u64_refines s.smoothed_rtt_ns sample.rtt_ns s.ema_q16 hinv.ema_le
                      obtain ⟨sd, hsd, hsdv⟩ := ema_update_u64_refines s.smoothed_delay_ns sample.fabric_delay_ns s.ema_q16 hinv.ema_le
                      exact ⟨sr, sd, by simp [hsr, hsd], by simp [hsrv, hsdv, hrttv, hfdv]⟩
                  obtain ⟨srtt', sdelay', hema_ok, hema_val⟩ := hema_step
                  have his_ack : (match kind with | .Ack => ok true | .Nack => ok false | .ResourceNack => ok false) =
                      ok (!(sh.kind != .ack)) := by
                    cases kind <;> rfl
                  have hnew_una : (if h.acknowledgment ≥ s.snd_una then ok h.acknowledgment else ok s.snd_una) =
                      ok h.acknowledgment := by
                    rw [ite_eq_left (by show s.snd_una.val ≤ h.acknowledgment.val; exact hack_ge_una)]
                  have hnew_una_eq : max s.snd_una.val sh.acknowledgment = h.acknowledgment.val := by
                    simp only [sh, feedbackHeaderOf]; omega
                  have hnum_acked : ∃ na : U64,
                      (if h.acknowledgment > s.snd_una then do
                          let i2 ← h.acknowledgment - s.snd_una
                          swift.div_ceil_u64 i2 s.mtu_bytes
                        else ok 0#u64) = ok na ∧
                      na.val = (if h.acknowledgment.val > s.snd_una.val then
                        SwiftSpec.packetsForBytes (h.acknowledgment.val - s.snd_una.val) s.mtu_bytes.val else 0) := by
                    by_cases hgt : h.acknowledgment > s.snd_una
                    · have hgt' : s.snd_una.val < h.acknowledgment.val := hgt
                      obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := h.acknowledgment) (y := s.snd_una) (by omega))
                      obtain ⟨q, hq, hqv⟩ := div_ceil_u64_refines d s.mtu_bytes
                      exact ⟨q, by simp [hgt, hd, hq], by simp [hgt', hqv, hdv, SwiftSpec.packetsForBytes]⟩
                    · have hle' : ¬ h.acknowledgment.val > s.snd_una.val := hgt
                      exact ⟨0#u64, by simp [hgt], by simp [hle']⟩
                  obtain ⟨na, hna_ok, hna_val⟩ := hnum_acked
                  let freshBool : Bool := decide (h.acknowledgment.val > s.snd_una.val ∨
                    ((sh.kind != .ack) = true ∧ h.acknowledgment.val = s.snd_una.val))
                  have hfresh_ok : (if h.acknowledgment > s.snd_una then ok true
                      else if (¬ !(sh.kind != .ack)) then ok (decide (h.acknowledgment = s.snd_una))
                      else ok false) = ok freshBool := by
                    dsimp only [freshBool]
                    by_cases hgt : h.acknowledgment > s.snd_una
                    · have hgt' : h.acknowledgment.val > s.snd_una.val := hgt
                      simp [hgt, hgt']
                    · have hle' : ¬ h.acknowledgment.val > s.snd_una.val := hgt
                      cases hk : (sh.kind != .ack)
                      · simp [hgt, hle', hk]
                      · simp only [hgt, hle', hk, Bool.not_true, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
                          false_or, true_and]
                        congr 1; apply decide_eq_decide.mpr
                        exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
                  let nextPsn' : U64 :=
                    if freshBool then
                      if (sh.kind != .ack) then h.acknowledgment
                      else if s.next_psn < h.acknowledgment then h.acknowledgment else s.next_psn
                    else s.next_psn
                  let sndUna' : U64 := if freshBool then h.acknowledgment else s.snd_una
                  have hnp_ok : (if freshBool then do
                        let i4 ← if ¬ !(sh.kind != .ack) then ok h.acknowledgment
                          else if s.next_psn < h.acknowledgment then ok h.acknowledgment else ok s.next_psn
                        ok (i4, h.acknowledgment)
                      else ok (s.next_psn, s.snd_una)) = ok (nextPsn', sndUna') := by
                    dsimp only [nextPsn', sndUna']
                    cases freshBool
                    · rfl
                    · cases (sh.kind != .ack) <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                        not_true_eq_false, not_false_eq_true, ↓reduceIte, bind_ok]
                      split <;> simp only [bind_ok]
                  have hnp_val : nextPsn'.val =
                      (if !freshBool then s.next_psn.val
                       else if (sh.kind != .ack) = true then h.acknowledgment.val
                       else max s.next_psn.val h.acknowledgment.val) := by
                    dsimp only [nextPsn']
                    cases freshBool
                    · simp
                    · cases (sh.kind != .ack)
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        split
                        · rename_i hlt; have : s.next_psn.val < h.acknowledgment.val := hlt; omega
                        · rename_i hge; have : h.acknowledgment.val ≤ s.next_psn.val := Nat.not_lt.mp hge; omega
                      · simp
                  have huna_val : sndUna'.val = h.acknowledgment.val := by
                    dsimp only [sndUna', freshBool]
                    by_cases hgt : h.acknowledgment.val > s.snd_una.val
                    · simp [hgt]
                    · have : h.acknowledgment.val = s.snd_una.val := by omega
                      split <;> omega
                  have huna_le_np : sndUna'.val ≤ nextPsn'.val := by
                    rw [huna_val, hnp_val]
                    cases hfb : freshBool
                    · have hle_u : h.acknowledgment.val ≤ s.snd_una.val := by
                        by_contra hgt; have : freshBool = true := by simp [freshBool]; omega
                        rw [hfb] at this; cases this
                      simp only [Bool.not_false, ↓reduceIte]; have := hinv.una_le_next; omega
                    · cases (sh.kind != .ack) <;> simp <;> omega
                  have hnp_le_tot : nextPsn'.val ≤ s.total_bytes.val := by
                    rw [hnp_val]
                    cases freshBool
                    · simp only [Bool.not_false, ↓reduceIte]; exact hinv.next_le_total
                    · cases (sh.kind != .ack)
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        have := hinv.next_le_total; omega
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
                  let mkS : U64 → image.SwiftGenerator := fun dl =>
                    { s with
                      next_psn := nextPsn'
                      snd_una := sndUna'
                      rto_deadline_ns := dl
                      smoothed_rtt_ns := srtt'
                      smoothed_delay_ns := sdelay'
                      retransmit_count := 0#u32
                      has_sample := true
                      in_retransmit := false }
                  let mkOut : Option U64 → Option U64 → swift.SwiftFrontierOutcome := fun sup nr =>
                    { num_acked := na
                      superseded_rto_ns := sup
                      new_rto_ns := nr
                      completed_now := decide (s.snd_una < s.total_bytes) && decide (sndUna' ≥ s.total_bytes) }
                  -- Abstract the RTO update across the `freshBool` / `rto_ns > 0` branches
                  have hrto_step : ∃ r1 s1,
                      (if freshBool then
                          if s.rto_ns > 0#u64 then
                            let sup := if s.snd_una < be then some s.rto_deadline_ns else none
                            if sndUna' < be then
                              (match U64.checked_add now s.rto_ns with
                              | none => ok (core.result.Result.Err swift.SwiftRefusal.TimeOverflow, mkS s.rto_deadline_ns)
                              | some d => ok (core.result.Result.Ok (mkOut sup (some d)), mkS d))
                            else
                              ok (core.result.Result.Ok (mkOut sup none), mkS 0#u64)
                          else
                            ok (core.result.Result.Ok (mkOut none none), mkS s.rto_deadline_ns)
                        else
                          ok (core.result.Result.Ok (mkOut none none), mkS s.rto_deadline_ns)) = ok (r1, s1) ∧
                      match r1,
                            (if (freshBool = true) ∧ (senderStateOf s be pe p).rtoNs > 0 then
                              let sup := if (senderStateOf s be pe p).sndUna < (senderStateOf s be pe p).bytesEmitted
                                then some (senderStateOf s be pe p).rtoDeadlineNs else none
                              if h.acknowledgment.val < (senderStateOf s be pe p).bytesEmitted then
                                if now.val + (senderStateOf s be pe p).rtoNs > SwiftSpec.maxU64 then Except.error SwiftSpec.Refusal.timeOverflow
                                else Except.ok (sup, some (now.val + (senderStateOf s be pe p).rtoNs), now.val + (senderStateOf s be pe p).rtoNs)
                              else Except.ok (sup, none, 0)
                            else Except.ok (none, none, (senderStateOf s be pe p).rtoDeadlineNs)) with
                      | .Ok fout, .ok (sup', nrto', rdl') =>
                          fout.num_acked = na ∧
                          fout.superseded_rto_ns.map (·.val) = sup' ∧
                          fout.new_rto_ns.map (·.val) = nrto' ∧
                          fout.completed_now = decide ((senderStateOf s be pe p).sndUna < (senderConfigOf s).totalBytes ∧
                            h.acknowledgment.val ≥ (senderConfigOf s).totalBytes) ∧
                          s1 = mkS s1.rto_deadline_ns ∧
                          s1.rto_deadline_ns.val = rdl'
                      | .Err e, .error se => refusalOf e = se
                      | _, _ => False := by
                    have hcomp_eq : (decide (s.snd_una < s.total_bytes) && decide (sndUna' ≥ s.total_bytes)) =
                        decide ((senderStateOf s be pe p).sndUna < (senderConfigOf s).totalBytes ∧
                          h.acknowledgment.val ≥ (senderConfigOf s).totalBytes) := by
                      apply Bool.eq_iff_iff.mpr
                      simp only [Bool.and_eq_true, decide_eq_true_eq]
                      show (s.snd_una.val < s.total_bytes.val ∧ s.total_bytes.val ≤ sndUna'.val) ↔ _
                      rw [huna_val]; rfl
                    cases hfb : freshBool
                    · exact ⟨.Ok (mkOut none none), mkS s.rto_deadline_ns, rfl,
                        by simp only [Bool.false_eq_true, false_and, ↓reduceIte]
                           exact ⟨rfl, rfl, rfl, hcomp_eq, rfl, rfl⟩⟩
                    · by_cases hrto : s.rto_ns > 0#u64
                      · have hrto' : (senderStateOf s be pe p).rtoNs > 0 := hrto
                        have hsup_eq : (if s.snd_una < be then some s.rto_deadline_ns else none).map (·.val) =
                            (if (senderStateOf s be pe p).sndUna < (senderStateOf s be pe p).bytesEmitted
                             then some (senderStateOf s be pe p).rtoDeadlineNs else none) := by
                          by_cases hc : s.snd_una < be
                          · have hc' : (senderStateOf s be pe p).sndUna < (senderStateOf s be pe p).bytesEmitted := hc
                            simp only [hc, hc', ↓reduceIte, Option.map_some]; rfl
                          · have hc' : ¬ (senderStateOf s be pe p).sndUna < (senderStateOf s be pe p).bytesEmitted := hc
                            simp only [hc, hc', ↓reduceIte, Option.map_none]
                        by_cases hltbe : sndUna' < be
                        · have hltbe' : h.acknowledgment.val < (senderStateOf s be pe p).bytesEmitted := by
                            rw [← huna_val]; exact hltbe
                          simp only [hrto, hrto', hltbe, hltbe', true_and, ↓reduceIte]
                          cases hca : U64.checked_add now s.rto_ns with
                          | none =>
                            have hgt := U64.checked_add_bv_spec now s.rto_ns; rw [hca] at hgt
                            have hgt' : now.val + (senderStateOf s be pe p).rtoNs > SwiftSpec.maxU64 := by
                              simp only [senderStateOf]; rw [← u64_max_val]; exact hgt
                            exact ⟨.Err .TimeOverflow, mkS s.rto_deadline_ns, rfl, by simp [hgt', refusalOf]⟩
                          | some d =>
                            have hsp := U64.checked_add_bv_spec now s.rto_ns; rw [hca] at hsp
                            have hle' : ¬ now.val + (senderStateOf s be pe p).rtoNs > SwiftSpec.maxU64 := by
                              simp only [senderStateOf]; rw [← hsp.2.1]; exact Nat.not_lt.mpr (U64.le_max d)
                            exact ⟨.Ok (mkOut (if s.snd_una < be then some s.rto_deadline_ns else none) (some d)), mkS d, rfl,
                              by simp only [hle', ↓reduceIte]
                                 exact ⟨rfl, hsup_eq, by simp [mkOut, senderStateOf, hsp.2.1], hcomp_eq, rfl, by simpa [senderStateOf] using hsp.2.1⟩⟩
                        · have hgebe' : ¬ h.acknowledgment.val < (senderStateOf s be pe p).bytesEmitted := by
                            rw [← huna_val]; exact hltbe
                          refine ⟨.Ok (mkOut (if s.snd_una < be then some s.rto_deadline_ns else none) none), mkS 0#u64,
                            by simp only [hrto, hltbe, ↓reduceIte], ?_⟩
                          simp only [hrto', hgebe', true_and, ↓reduceIte]
                          exact ⟨rfl, hsup_eq, rfl, hcomp_eq, rfl, rfl⟩
                      · have hrto0 : ¬ (senderStateOf s be pe p).rtoNs > 0 := hrto
                        refine ⟨.Ok (mkOut none none), mkS s.rto_deadline_ns,
                          by simp only [hrto, ↓reduceIte], ?_⟩
                        simp only [hrto0, and_false, ↓reduceIte]
                        exact ⟨rfl, rfl, rfl, hcomp_eq, rfl, rfl⟩
                  obtain ⟨r1, s1, hrto_ok, hrto_match⟩ := hrto_step
                  have hfront_eq : swift.apply_feedback_frontier s be kind h.acknowledgment sample now = ok (r1, s1) := by
                    have hgo : ∀ (k : swift.SwiftFeedbackKind), k = kind →
                        swift.apply_feedback_frontier s be k h.acknowledgment sample now = ok (r1, s1) := by
                      intro k hk
                      unfold swift.apply_feedback_frontier
                      rw [hema_ok, bind_ok_triple]
                      have hfk_step : ∀ (b1 : Bool), b1 = !(sh.kind != .ack) →
                          (if h.acknowledgment > s.snd_una then ok true
                           else if ¬ b1 = true then ok (decide (h.acknowledgment = s.snd_una)) else ok false) = ok freshBool := by
                        intro b1 hb1; rw [hb1]; exact hfresh_ok
                      have hnk_step : ∀ (b1 : Bool), b1 = !(sh.kind != .ack) →
                          (if freshBool = true then do
                             let i4 ← if ¬ b1 = true then ok h.acknowledgment
                               else if s.next_psn < h.acknowledgment then ok h.acknowledgment else ok s.next_psn
                             ok (i4, h.acknowledgment)
                           else ok (s.next_psn, s.snd_una)) = ok (nextPsn', sndUna') := by
                        intro b1 hb1; rw [hb1]; exact hnp_ok
                      have hb1_t : k = .Ack → true = !(sh.kind != .ack) := by
                        intro h1; subst hk; subst h1; rfl
                      have hb1_n : k = .Nack → false = !(sh.kind != .ack) := by
                        intro h1; subst hk; subst h1; rfl
                      have hb1_r : k = .ResourceNack → false = !(sh.kind != .ack) := by
                        intro h1; subst hk; subst h1; rfl
                      cases hk' : k
                      all_goals (
                        dsimp only; rw [bind_ok, hnew_una, bind_ok, hna_ok, bind_ok]
                        first
                        | rw [hfk_step true (hb1_t hk'), bind_ok, hnk_step true (hb1_t hk'), bind_ok_pair]
                        | rw [hfk_step false (hb1_n hk'), bind_ok, hnk_step false (hb1_n hk'), bind_ok_pair]
                        | rw [hfk_step false (hb1_r hk'), bind_ok, hnk_step false (hb1_r hk'), bind_ok_pair]
                        rw [← hrto_ok]
                        cases freshBool
                        · by_cases hlt : s.snd_una < s.total_bytes <;> simp [mkOut, mkS, hlt]
                        · by_cases hr : s.rto_ns > 0#u64
                          · simp only [hr, ↓reduceIte]
                            have hsup_bind : (if s.snd_una < be then ok (some s.rto_deadline_ns) else ok none) =
                                ok (if s.snd_una < be then some s.rto_deadline_ns else none) := by split <;> rfl
                            rw [hsup_bind, bind_ok]
                            by_cases hb : sndUna' < be
                            · simp only [hb, ↓reduceIte, lift, bind_ok]
                              cases hca : U64.checked_add now s.rto_ns with
                              | none => simp [mkS, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                              | some d =>
                                simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                by_cases hlt : s.snd_una < s.total_bytes <;> simp [mkOut, mkS, hlt]
                            · simp only [hb, ↓reduceIte]
                              by_cases hlt : s.snd_una < s.total_bytes <;> simp [mkOut, mkS, hlt]
                          · simp only [hr, ↓reduceIte]
                            by_cases hlt : s.snd_una < s.total_bytes <;> simp [mkOut, mkS, hlt])
                    exact hgo kind rfl
                  rw [hfront_eq, bind_ok_pair]
                  -- Match the spec's RTO calculation against `hrto_match`
                  have hnew_una_eq' : max (senderStateOf s be pe p).sndUna sh.acknowledgment = h.acknowledgment.val :=
                    hnew_una_eq
                  have hspec_fresh_iff : (sh.acknowledgment > (senderStateOf s be pe p).sndUna ∨
                      ((sh.kind != .ack) = true ∧ sh.acknowledgment = (senderStateOf s be pe p).sndUna)) ↔
                      freshBool = true := by
                    simp [freshBool, senderStateOf, sh, feedbackHeaderOf]
                  have hpair_ema : (if !(senderStateOf s be pe p).hasSample then
                        (now.val - sh.t1Ns, now.val - sh.t1Ns - sh.turnaroundOrT2Ns)
                      else (SwiftSpec.emaUpdate (senderStateOf s be pe p).smoothedRttNs (now.val - sh.t1Ns) (senderConfigOf s).emaQ16,
                            SwiftSpec.emaUpdate (senderStateOf s be pe p).smoothedDelayNs (now.val - sh.t1Ns - sh.turnaroundOrT2Ns) (senderConfigOf s).emaQ16)) =
                      (srtt'.val, sdelay'.val) := hema_val.symm
                  simp only [hnew_una_eq', hspec_fresh_iff, hpair_ema]
                  by_cases hov_all : freshBool = true ∧ (senderStateOf s be pe p).rtoNs > 0 ∧
                      h.acknowledgment.val < (senderStateOf s be pe p).bytesEmitted ∧
                      now.val + (senderStateOf s be pe p).rtoNs > SwiftSpec.maxU64
                  · obtain ⟨h1, h2, h3, h4⟩ := hov_all
                    simp only [h1, h2, and_self, h3, h4, ↓reduceIte] at hrto_match ⊢
                    cases r1 with
                    | Ok _ => exact False.elim hrto_match
                    | Err e =>
                      exact ⟨.Err e, s1,
                        by simp [core.result.Result.Insts.CoreOpsTry.branch,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
                        by simp [Bind.bind, Except.bind, hrto_match]⟩
                  · by_cases hfr_rto : freshBool = true ∧ (senderStateOf s be pe p).rtoNs > 0
                    on_goal 2 => simp only [hfr_rto, ↓reduceIte] at hrto_match ⊢
                    on_goal 1 => (
                      by_cases hlt_be : h.acknowledgment.val < (senderStateOf s be pe p).bytesEmitted
                      on_goal 2 => simp only [hfr_rto, hfr_rto.1, hfr_rto.2, hlt_be, and_self, ↓reduceIte] at hrto_match ⊢
                      on_goal 1 => (
                        have hov : ¬ now.val + (senderStateOf s be pe p).rtoNs > SwiftSpec.maxU64 :=
                          fun h4 => hov_all ⟨hfr_rto.1, hfr_rto.2, hlt_be, h4⟩
                        simp only [hfr_rto, hfr_rto.1, hfr_rto.2, hlt_be, hov, and_self, ↓reduceIte] at hrto_match ⊢))
                    all_goals (
                      cases r1 with
                      | Err _ => exact False.elim hrto_match
                      | Ok fout =>
                        obtain ⟨hf_na, hf_sup, hf_nrto, hf_comp, hs1_eq, hrdl_eq⟩ := hrto_match
                        simp only [Bind.bind, Except.bind, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                        have hinv1 : SenderInv s1 := by
                          rw [hs1_eq]
                          exact { hinv with una_le_next := huna_le_np, next_le_total := hnp_le_tot }
                        have htable1 : ScaleTableMatches s1 table := by rw [hs1_eq]; exact htable
                        have hs1_una : s1.snd_una.val = h.acknowledgment.val := by rw [hs1_eq]; exact huna_val
                        have hs1_tot : s1.total_bytes = s.total_bytes := by rw [hs1_eq]
                        have hs1_cfg : senderConfigOf s1 = senderConfigOf s := by rw [hs1_eq]; rfl
                        by_cases hdone : s1.snd_una ≥ s1.total_bytes
                        · have hdone' : h.acknowledgment.val ≥ (senderConfigOf s).totalBytes := by
                            rw [← hs1_una]; simpa [senderConfigOf, ← hs1_tot] using hdone
                          refine ⟨.Ok ⟨fout.superseded_rto_ns, fout.new_rto_ns, fout.completed_now,
                              some sample.rtt_ns, some sample.fabric_delay_ns⟩, s1, by simp only [hdone, ↓reduceIte], ?_⟩
                          simp only [hdone', ↓reduceIte]
                          refine ⟨by rw [hs1_eq]; rfl, ?_, hf_sup, hf_nrto, by simpa [hdone'] using hf_comp, hinv1⟩
                          rw [hs1_eq]
                          simp only [mkS, senderStateOf, hnp_val, huna_val, hrdl_eq]
                          try rw [hfr_rto.1]
                          cases freshBool <;> simp [sh, feedbackHeaderOf]
                        · have hndone' : ¬ h.acknowledgment.val ≥ (senderConfigOf s).totalBytes := by
                            rw [← hs1_una]; simpa [senderConfigOf, ← hs1_tot] using hdone
                          simp only [hdone, hndone', ↓reduceIte]
                          obtain ⟨grown, hfab, hfabv, hgrown_lo, hgrown_hi⟩ :=
                            compute_fabric_window_refines s1 table s1.smoothed_delay_ns sample.rtt_ns now fout.num_acked hinv1 htable1
                          obtain ⟨loses, fab, hloses, hcut, hcut_nack, hcut_same, hfab_lo, hfab_hi⟩ :=
                            feedback_cut s1 kind grown sample.rtt_ns now hinv1 hgrown_lo hgrown_hi
                          rw [hs1_cfg, hrttv] at hcut_nack
                          obtain ⟨nic, hnic, hnicv, hnic_lo, hnic_hi, hnic_dir⟩ :=
                            compute_nic_for_feedback_refines s1 kind sample.rx_level sample.rtt_ns now hinv1
                          let eff := if fab.fcwnd_q16 ≤ nic.ncwnd_q16 then fab.fcwnd_q16 else nic.ncwnd_q16
                          have heff_ok : (if fab.fcwnd_q16 ≤ nic.ncwnd_q16 then ok fab.fcwnd_q16 else ok nic.ncwnd_q16) = ok eff := by
                            dsimp only [eff]; split <;> rfl
                          have heff_val : eff.val = min fab.fcwnd_q16.val nic.ncwnd_q16.val := by
                            dsimp only [eff]; split
                            · rename_i hle; have : fab.fcwnd_q16.val ≤ nic.ncwnd_q16.val := hle; omega
                            · rename_i hgt; have : nic.ncwnd_q16.val < fab.fcwnd_q16.val := Nat.lt_of_not_ge hgt; omega
                          have hfab_spec : (grown.fcwnd_q16.val, grown.fabric_marker_ns.val) =
                              SwiftSpec.computeFabricWindow (senderConfigOf s)
                                (senderStateOf s be pe p).fcwndQ16 (senderStateOf s be pe p).fabricMarkerNs
                                sdelay'.val (now.val - sh.t1Ns) now.val
                                (if h.acknowledgment.val > (senderStateOf s be pe p).sndUna then
                                  SwiftSpec.packetsForBytes (h.acknowledgment.val - (senderStateOf s be pe p).sndUna)
                                    (senderConfigOf s).mtuBytes else 0) := by
                            rw [hfabv, hs1_cfg, hf_na, hna_val, hrttv]
                            rw [hs1_eq]; rfl
                          have hnic_spec : (nic.ncwnd_q16.val, nicDirOf nic.ncwnd_direction, nic.nic_marker_ns.val) =
                              (match feedbackKindOf kind with
                               | .resourceNack =>
                                   SwiftSpec.computeNicResourceNack (senderConfigOf s)
                                     (senderStateOf s be pe p).ncwndQ16
                                     (senderStateOf s be pe p).ncwndDirection
                                     (senderStateOf s be pe p).nicMarkerNs (now.val - h.t1_ns.val) now.val
                               | .ack | .nack =>
                                   SwiftSpec.computeNicWindow (senderConfigOf s)
                                     (senderStateOf s be pe p).ncwndQ16
                                     (senderStateOf s be pe p).ncwndDirection
                                     (senderStateOf s be pe p).nicMarkerNs (ackMetaLevelNat h.meta.val) (now.val - h.t1_ns.val) now.val) := by
                            rw [hnicv, hs1_cfg, hrttv, hlvlv]; rw [hs1_eq]; rfl
                          obtain ⟨r_ipg, hi1, hipg⟩ := compute_ipg_refines eff sample.rtt_ns
                          rw [heff_val, hrttv] at hipg
                          rw [← hfab_spec]
                          have h_ack_eq : kind = .Ack →
                              SwiftSpec.computeNicWindow (senderConfigOf s)
                                (senderStateOf s be pe p).ncwndQ16
                                (senderStateOf s be pe p).ncwndDirection
                                (senderStateOf s be pe p).nicMarkerNs (ackMetaLevelNat h.meta.val) (now.val - h.t1_ns.val) now.val =
                              (nic.ncwnd_q16.val, nicDirOf nic.ncwnd_direction, nic.nic_marker_ns.val) := by
                            intro hk; rw [hk] at hnic_spec; exact hnic_spec.symm
                          have h_nack_eq : kind = .Nack →
                              SwiftSpec.computeNicWindow (senderConfigOf s)
                                (senderStateOf s be pe p).ncwndQ16
                                (senderStateOf s be pe p).ncwndDirection
                                (senderStateOf s be pe p).nicMarkerNs (ackMetaLevelNat h.meta.val) (now.val - h.t1_ns.val) now.val =
                              (nic.ncwnd_q16.val, nicDirOf nic.ncwnd_direction, nic.nic_marker_ns.val) := by
                            intro hk; rw [hk] at hnic_spec; exact hnic_spec.symm
                          have h_rn_eq : kind = .ResourceNack →
                              SwiftSpec.computeNicResourceNack (senderConfigOf s)
                                (senderStateOf s be pe p).ncwndQ16
                                (senderStateOf s be pe p).ncwndDirection
                                (senderStateOf s be pe p).nicMarkerNs (now.val - h.t1_ns.val) now.val =
                              (nic.ncwnd_q16.val, nicDirOf nic.ncwnd_direction, nic.nic_marker_ns.val) := by
                            intro hk; rw [hk] at hnic_spec; exact hnic_spec.symm
                          cases hk_k : kind
                          on_goal 1 => obtain rfl := hcut_same (by rw [hk_k]; nofun)
                          on_goal 3 => obtain rfl := hcut_same (by rw [hk_k]; nofun)
                          on_goal 2 => replace hcut_nack := hcut_nack hk_k
                          on_goal 2 => simp only [sh, feedbackHeaderOf] at hcut_nack
                          on_goal 1 => simp only [sh, feedbackHeaderOf, feedbackKindOf, hk_k, h_ack_eq hk_k] at hipg ⊢
                          on_goal 2 => simp only [sh, feedbackHeaderOf, feedbackKindOf, hk_k, h_nack_eq hk_k, hcut_nack] at hipg ⊢
                          on_goal 3 => simp only [sh, feedbackHeaderOf, feedbackKindOf, hk_k, h_rn_eq hk_k] at hipg ⊢
                          all_goals (
                            cases hi2 : SwiftSpec.computeIpg (min fab.fcwnd_q16.val nic.ncwnd_q16.val) (now.val - h.t1_ns.val) with
                            | error se =>
                              rw [hi2] at hipg
                              cases r_ipg with
                              | Ok _ => exact False.elim hipg
                              | Err e =>
                                have hafw : swift.apply_feedback_windows s1 table kind sample now fout.num_acked =
                                    ok (core.result.Result.Err e, s1) := by
                                  unfold swift.apply_feedback_windows
                                  rw [hfab, bind_ok]
                                  refine (bind_left hloses _).trans ?_
                                  rw [bind_ok, hcut, bind_ok, hnic, bind_ok, heff_ok, bind_ok, hi1, bind_ok]
                                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
                                rw [hk_k] at hafw
                                rw [hafw, bind_ok_pair]
                                exact ⟨.Err e, s1,
                                  by simp [core.result.Result.Insts.CoreOpsTry.branch,
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
                                  by simp [hipg]⟩
                            | ok sipg =>
                              rw [hi2] at hipg
                              cases r_ipg with
                              | Err _ => exact False.elim hipg
                              | Ok ipg =>
                                let s2 : image.SwiftGenerator :=
                                  { s1 with
                                    fcwnd_q16 := fab.fcwnd_q16, ncwnd_q16 := nic.ncwnd_q16,
                                    fabric_marker_ns := fab.fabric_marker_ns, nic_marker_ns := nic.nic_marker_ns,
                                    inter_packet_gap_ns := ipg, ncwnd_direction := nic.ncwnd_direction }
                                have hafw : swift.apply_feedback_windows s1 table kind sample now fout.num_acked =
                                    ok (core.result.Result.Ok (), s2) := by
                                  unfold swift.apply_feedback_windows
                                  rw [hfab, bind_ok]
                                  refine (bind_left hloses _).trans ?_
                                  rw [bind_ok, hcut, bind_ok, hnic, bind_ok, heff_ok, bind_ok, hi1, bind_ok]
                                  simp [s2, core.result.Result.Insts.CoreOpsTry.branch]
                                rw [hk_k] at hafw
                                rw [hafw, bind_ok_pair]
                                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                have hinv2 : SenderInv s2 :=
                                  { hinv1 with
                                    fcwnd_lo := hfab_lo, fcwnd_hi := hfab_hi,
                                    ncwnd_lo := hnic_lo, ncwnd_hi := hnic_hi, dir_valid := hnic_dir }
                                have hs2_cfg : senderConfigOf s2 = senderConfigOf s := hs1_cfg
                                have hs2_st : senderStateOf s2 be pe p =
                                    { senderStateOf s be pe p with
                                      nextPsn := if (!decide (freshBool = true)) = true then (senderStateOf s be pe p).nextPsn
                                        else if (sh.kind != .ack) = true then h.acknowledgment.val
                                        else max (senderStateOf s be pe p).nextPsn h.acknowledgment.val
                                      sndUna := h.acknowledgment.val
                                      rtoDeadlineNs := s1.rto_deadline_ns.val
                                      smoothedRttNs := srtt'.val
                                      smoothedDelayNs := sdelay'.val
                                      fcwndQ16 := fab.fcwnd_q16.val
                                      ncwndQ16 := nic.ncwnd_q16.val
                                      fabricMarkerNs := fab.fabric_marker_ns.val
                                      nicMarkerNs := nic.nic_marker_ns.val
                                      interPacketGapNs := sipg
                                      retransmitCount := 0
                                      ncwndDirection := nicDirOf nic.ncwnd_direction
                                      hasSample := true
                                      inRetransmit := false } := by
                                  dsimp only [s2]; rw [hs1_eq]
                                  simp only [mkS, senderStateOf, hnp_val, huna_val, hipg]
                                  cases freshBool <;> simp
                                rw [hrdl_eq] at hs2_st
                                try rw [hfr_rto.1] at hs2_st
                                refine ⟨.Ok ⟨fout.superseded_rto_ns, fout.new_rto_ns, false,
                                    some sample.rtt_ns, some sample.fabric_delay_ns⟩, s2, rfl, ?_⟩
                                simp only [sh, feedbackHeaderOf, feedbackKindOf, hk_k,
                                  decide_true, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
                                  bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte] at hs2_st ⊢
                                exact ⟨by dsimp only [s2]; rw [hs1_eq]; rfl, hs2_st, hf_sup, hf_nrto, trivial, hinv2⟩))

theorem live_timeout_refines (s : image.SwiftGenerator) (be pe : U64) (p : LeanGuard.Days.Turn.Pacer) (now : U64) :
    swift.live_timeout s be now = ok (SwiftSpec.liveTimeout (senderStateOf s be pe p) now.val) := by
  unfold swift.live_timeout SwiftSpec.liveTimeout
  by_cases hr : s.rto_ns > 0#u64
  · have hr' : s.rto_ns.val > 0 := hr
    by_cases ho : s.snd_una < be
    · have ho' : s.snd_una.val < be.val := ho
      simp only [hr, ho, hr', ho', senderStateOf, decide_true, Bool.true_and, ↓reduceIte]
      congr 1; apply decide_eq_decide.mpr
      exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
    · have ho' : ¬ s.snd_una.val < be.val := ho
      simp [hr, ho, hr', ho', senderStateOf]
  · have hr' : ¬ s.rto_ns.val > 0 := hr
    simp [hr, hr', senderStateOf]

/-- `on_timeout` refines `SwiftSpec.applyTimeout` (Falcon §10.3.2), including single first-timeout
    `max_cut_q16` decrease (RTT-guarded) and `retransmit_count ≥ 5` reset to `min_cwnd_q16`. It returns the next deadline. -/
theorem on_timeout_refines (s : image.SwiftGenerator) (be pe : U64) (p : LeanGuard.Days.Turn.Pacer) (now : U64) (hinv : SenderInv s) :
    ∃ res s', swift.on_timeout s be now = ok (res, s') ∧
      match res, SwiftSpec.applyTimeout (senderConfigOf s) (senderStateOf s be pe p) now.val with
      | .Ok deadline, .ok sr => Steady s s' ∧ senderStateOf s' be pe p = sr ∧ deadline.val = sr.rtoDeadlineNs ∧ SenderInv s'
      | .Err e, .error se => refusalOf e = se
      | _, _ => False := by
  unfold swift.on_timeout SwiftSpec.applyTimeout
  rw [live_timeout_refines s be pe p now, bind_ok]
  cases hlive : SwiftSpec.liveTimeout (senderStateOf s be pe p) now.val
  · exact ⟨.Err .InvalidState, s, by simp, by simp [refusalOf]⟩
  · rw [swift_max_time_ns_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases hnow : now > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)
    · have hnow' : now.val > SwiftSpec.maxSwiftTimeNs := hnow
      exact ⟨.Err .NonMonotoneTimestamp, s, by simp [hnow], by simp [hnow', refusalOf]⟩
    · have hnow_le : ¬ now.val > SwiftSpec.maxSwiftTimeNs := hnow
      simp only [hnow, hnow_le, ↓reduceIte]
      have hmax_u32 : core.num.U32.MAX.val = SwiftSpec.maxU32 := by decide
      have hretx : ∃ rc : U32,
          (if s.in_retransmit then
              if s.retransmit_count < core.num.U32.MAX then s.retransmit_count + 1#u32
              else ok core.num.U32.MAX
            else ok 1#u32) = ok rc ∧
          rc.val = (if !s.in_retransmit then 1
            else if s.retransmit_count.val < SwiftSpec.maxU32 then s.retransmit_count.val + 1
            else SwiftSpec.maxU32) := by
        cases hir : s.in_retransmit
        · exact ⟨1#u32, by simp, by simp⟩
        · by_cases hlt : s.retransmit_count < core.num.U32.MAX
          · have hlt' : s.retransmit_count.val < SwiftSpec.maxU32 := by
              have : s.retransmit_count.val < core.num.U32.MAX.val := hlt
              rwa [hmax_u32] at this
            obtain ⟨rc, hrc, hrcv⟩ := success (U32.add_spec (x := s.retransmit_count) (y := 1#u32) (by
              rw [u32_max_val]; simp; omega))
            exact ⟨rc, by simp [hlt, hrc], by simp [hlt', hrcv]⟩
          · have hge' : ¬ s.retransmit_count.val < SwiftSpec.maxU32 := by
              intro hc; apply hlt; show s.retransmit_count.val < core.num.U32.MAX.val
              rwa [hmax_u32]
            exact ⟨core.num.U32.MAX, by simp [hlt], by simp [hge', hmax_u32]⟩
      obtain ⟨rc, hrc_ok, hrc_val⟩ := hretx
      have hfc_step : ∃ fab : swift.SwiftFabricWindow,
          (if rc = 1#u32 then
              swift.cut_for_loss s { fcwnd_q16 := s.fcwnd_q16, fabric_marker_ns := s.fabric_marker_ns } s.smoothed_rtt_ns now
            else do
              let (i1, i2) ← if rc ≥ swift.SWIFT_RETRANSMIT_LIMIT then ok (s.min_cwnd_q16, now) else ok (s.fcwnd_q16, s.fabric_marker_ns)
              ok ({ fcwnd_q16 := i1, fabric_marker_ns := i2 } : swift.SwiftFabricWindow)) = ok fab ∧
          (fab.fcwnd_q16.val, fab.fabric_marker_ns.val) =
            (if rc.val = 1 then
              SwiftSpec.cutForLoss (senderConfigOf s) (s.fcwnd_q16.val, s.fabric_marker_ns.val) s.smoothed_rtt_ns.val now.val
            else if rc.val ≥ SwiftSpec.retransmitLimit then (s.min_cwnd_q16.val, now.val)
            else (s.fcwnd_q16.val, s.fabric_marker_ns.val)) ∧
          s.min_cwnd_q16.val ≤ fab.fcwnd_q16.val ∧ fab.fcwnd_q16.val ≤ s.max_cwnd_packets.val * SwiftSpec.Q16 := by
        by_cases hrc1 : rc = 1#u32
        · have hrc1' : rc.val = 1 := by rw [hrc1]; rfl
          rw [ite_eq_left hrc1, ite_eq_left hrc1']
          exact cut_for_loss_refines s _ s.smoothed_rtt_ns now hinv hinv.fcwnd_lo hinv.fcwnd_hi
        · have hrcne1 : rc.val ≠ 1 := fun e => hrc1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          rw [ite_eq_right hrc1, ite_eq_right hrcne1]
          by_cases hge5 : rc ≥ swift.SWIFT_RETRANSMIT_LIMIT
          · have hge5' : rc.val ≥ SwiftSpec.retransmitLimit := by simpa [retx_limit_val] using hge5
            exact ⟨⟨s.min_cwnd_q16, now⟩, by rw [ite_eq_left hge5, bind_ok_pair], by rw [ite_eq_left hge5'], le_refl _, hinv.min_le_max⟩
          · have hlt5' : ¬ rc.val ≥ SwiftSpec.retransmitLimit := by simpa [retx_limit_val] using hge5
            exact ⟨⟨s.fcwnd_q16, s.fabric_marker_ns⟩, by rw [ite_eq_right hge5, bind_ok_pair], by rw [ite_eq_right hlt5'],
              hinv.fcwnd_lo, hinv.fcwnd_hi⟩
      obtain ⟨⟨fc', fm'⟩, hfc_ok, hfc_val, hfc_lo, hfc_hi⟩ := hfc_step
      dsimp only at hfc_val hfc_lo hfc_hi
      have hrc_spec : (if !(senderStateOf s be pe p).inRetransmit then 1
          else if (senderStateOf s be pe p).retransmitCount < SwiftSpec.maxU32 then
            (senderStateOf s be pe p).retransmitCount + 1 else SwiftSpec.maxU32) = rc.val := hrc_val.symm
      have hfc_spec : (if rc.val = 1 then
          SwiftSpec.cutForLoss (senderConfigOf s) ((senderStateOf s be pe p).fcwndQ16, (senderStateOf s be pe p).fabricMarkerNs)
            (senderStateOf s be pe p).smoothedRttNs now.val
        else if rc.val ≥ SwiftSpec.retransmitLimit then ((senderConfigOf s).minCwndQ16, now.val)
        else ((senderStateOf s be pe p).fcwndQ16, (senderStateOf s be pe p).fabricMarkerNs)) = (fc'.val, fm'.val) :=
        hfc_val.symm
      rw [hrc_ok, bind_ok, hfc_ok, bind_ok]
      simp only [lift, hrc_spec, hfc_spec, bind_ok]
      cases hmul : U64.checked_mul s.smoothed_rtt_ns swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR with
      | none =>
        have hgt := U64.checked_mul_bv_spec s.smoothed_rtt_ns swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR
        rw [hmul] at hgt
        have hgt' : SwiftSpec.retransmitTimeoutScalar * (senderStateOf s be pe p).smoothedRttNs > SwiftSpec.maxU64 := by
          simp only [senderStateOf]; rw [← u64_max_val, ← retx_scalar_val, Nat.mul_comm]; exact hgt
        exact ⟨.Err .TimeOverflow, s,
          by simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
          by simp [hgt', refusalOf]⟩
      | some scaled =>
        have hms := U64.checked_mul_bv_spec s.smoothed_rtt_ns swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR
        rw [hmul] at hms
        have hscaled_val : scaled.val = SwiftSpec.retransmitTimeoutScalar * s.smoothed_rtt_ns.val := by
          rw [hms.2.1, retx_scalar_val, Nat.mul_comm]
        have hnot_gt1 : ¬ SwiftSpec.retransmitTimeoutScalar * (senderStateOf s be pe p).smoothedRttNs > SwiftSpec.maxU64 := by
          simp only [senderStateOf]; rw [← hscaled_val]; exact Nat.not_lt.mpr (U64.le_max scaled)
        let rto' := if scaled ≥ s.min_rto_ns then scaled else s.min_rto_ns
        have hrto_ok : (if scaled ≥ s.min_rto_ns then ok scaled else ok s.min_rto_ns) = ok rto' := by
          dsimp only [rto']; split <;> rfl
        have hrto_val : rto'.val = max (SwiftSpec.retransmitTimeoutScalar * s.smoothed_rtt_ns.val) s.min_rto_ns.val := by
          dsimp only [rto']; rw [← hscaled_val]
          by_cases hge : scaled ≥ s.min_rto_ns
          · have hge' : s.min_rto_ns.val ≤ scaled.val := hge; simp [hge, hge']
          · have hlt' : scaled.val < s.min_rto_ns.val := Nat.lt_of_not_ge hge; simp [hge, Nat.le_of_lt hlt']
        simp only [hnot_gt1, ↓reduceIte, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, hrto_ok, bind_ok]
        cases hadd : U64.checked_add now rto' with
        | none =>
          have hgt := U64.checked_add_bv_spec now rto'; rw [hadd] at hgt
          have hgt' : now.val + max (SwiftSpec.retransmitTimeoutScalar * (senderStateOf s be pe p).smoothedRttNs)
              (senderConfigOf s).minRtoNs > SwiftSpec.maxU64 := by
            simp only [senderStateOf, senderConfigOf]; rw [← hrto_val, ← u64_max_val]; exact hgt
          exact ⟨.Err .TimeOverflow, s,
            by simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
            by simp [hgt', refusalOf]⟩
        | some dl =>
          have has := U64.checked_add_bv_spec now rto'; rw [hadd] at has
          have hdl_val : dl.val = now.val + max (SwiftSpec.retransmitTimeoutScalar * s.smoothed_rtt_ns.val) s.min_rto_ns.val := by
            rw [has.2.1, hrto_val]
          have hnot_gt2 : ¬ now.val + max (SwiftSpec.retransmitTimeoutScalar * (senderStateOf s be pe p).smoothedRttNs)
              (senderConfigOf s).minRtoNs > SwiftSpec.maxU64 := by
            simp only [senderStateOf, senderConfigOf]; rw [← hdl_val]; exact Nat.not_lt.mpr (U64.le_max dl)
          let eff := if fc' ≤ s.ncwnd_q16 then fc' else s.ncwnd_q16
          have heff_ok : (if fc' ≤ s.ncwnd_q16 then ok fc' else ok s.ncwnd_q16) = ok eff := by
            dsimp only [eff]; split <;> rfl
          have heff_val : eff.val = min fc'.val s.ncwnd_q16.val := by
            dsimp only [eff]; split
            · rename_i hle; have : fc'.val ≤ s.ncwnd_q16.val := hle; omega
            · rename_i hgt; have : s.ncwnd_q16.val < fc'.val := Nat.lt_of_not_ge hgt; omega
          obtain ⟨r_ipg, hi1, hipg⟩ := compute_ipg_refines eff s.smoothed_rtt_ns
          rw [heff_val] at hipg
          simp only [hnot_gt2, ↓reduceIte, core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch, heff_ok, hi1, bind_ok]
          cases hi2 : SwiftSpec.computeIpg (min fc'.val s.ncwnd_q16.val) s.smoothed_rtt_ns.val with
          | error se =>
            rw [hi2] at hipg
            cases r_ipg with
            | Ok _ => exact False.elim hipg
            | Err e =>
              exact ⟨.Err e, s,
                by simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
                by simp [senderStateOf, Bind.bind, Except.bind, hi2, hipg]⟩
          | ok sipg =>
            rw [hi2] at hipg
            cases r_ipg with
            | Err _ => exact False.elim hipg
            | Ok ipg =>
              simp only [Bind.bind, Except.bind, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
              let s1 : image.SwiftGenerator :=
                { s with
                  next_psn := s.snd_una, rto_ns := rto', rto_deadline_ns := dl,
                  fcwnd_q16 := fc', fabric_marker_ns := fm', inter_packet_gap_ns := ipg,
                  retransmit_count := rc, in_retransmit := true }
              have hinv1 : SenderInv s1 :=
                { hinv with
                  fcwnd_lo := hfc_lo, fcwnd_hi := hfc_hi,
                  una_le_next := le_refl _,
                  next_le_total := hinv.una_le_next.trans hinv.next_le_total }
              have hs1_st : senderStateOf s1 be pe p =
                  { senderStateOf s be pe p with
                    nextPsn := (senderStateOf s be pe p).sndUna
                    rtoNs := max (SwiftSpec.retransmitTimeoutScalar * (senderStateOf s be pe p).smoothedRttNs)
                      (senderConfigOf s).minRtoNs
                    rtoDeadlineNs := now.val + max (SwiftSpec.retransmitTimeoutScalar * (senderStateOf s be pe p).smoothedRttNs)
                      (senderConfigOf s).minRtoNs
                    fcwndQ16 := fc'.val
                    fabricMarkerNs := fm'.val
                    interPacketGapNs := sipg
                    retransmitCount := rc.val
                    inRetransmit := true } := by
                simp only [s1, senderStateOf, senderConfigOf, hrto_val, hdl_val, hipg]
              have hi2' : SwiftSpec.computeIpg (min fc'.val (senderStateOf s be pe p).ncwndQ16)
                  (senderStateOf s be pe p).smoothedRttNs = .ok sipg := hi2
              simp only [hi2']
              exact ⟨.Ok dl, s1, rfl, rfl, hs1_st, congrArg SwiftSpec.SenderState.rtoDeadlineNs hs1_st, hinv1⟩

end SwiftProof
