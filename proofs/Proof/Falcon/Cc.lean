import Proof.Falcon.Spec
import Proof.Swift.Sender
import Proof.Time.Funs

/-!
# The congestion control of Falcon

The code calls the windows of Swift. Their proofs are about the Rust of the group Swift, which is the same text.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime FalconSpec

/-! ## The functions of Swift -/

theorem fabric_window_same : RustSwift.swift.compute_fabric_window = swift.compute_fabric_window := by with_unfolding_all rfl
theorem nic_window_same : RustSwift.swift.compute_nic_window = swift.compute_nic_window := by with_unfolding_all rfl
theorem nic_nack_same : RustSwift.swift.compute_nic_resource_nack = swift.compute_nic_resource_nack := by with_unfolding_all rfl
theorem ipg_same : RustSwift.swift.compute_ipg = swift.compute_ipg := by with_unfolding_all rfl
theorem elapsed_same : RustSwift.swift.has_rtt_elapsed = swift.has_rtt_elapsed := by with_unfolding_all rfl
theorem ema_same : RustSwift.swift.ema_update_u64 = swift.ema_update_u64 := by with_unfolding_all rfl
theorem clamp_same : RustSwift.swift.clamp_u128_to_u64 = swift.clamp_u128_to_u64 := by with_unfolding_all rfl
theorem target_same : RustSwift.swift.fabric_delay_target = swift.fabric_delay_target := by with_unfolding_all rfl
theorem allowed_same : RustSwift.swift.allowed_packets = swift.allowed_packets := by with_unfolding_all rfl

theorem q16 : swift.SWIFT_Q16.val = SwiftSpec.Q16 := by simp [swift.SWIFT_Q16, SwiftSpec.Q16]

/-! ## State -/

/-- What the parameters must satisfy here. It follows from `Config.valid`. -/
structure CcConfig (c : Config) : Prop where
  mtu : 0 < c.swift.mtuBytes
  max_pos : 1 ≤ c.swift.maxCwndPackets
  max_le : c.swift.maxCwndPackets ≤ SwiftSpec.maxCwndPacketsBound
  min_pos : 1 ≤ c.swift.minCwndQ16
  min_le : c.swift.minCwndQ16 ≤ c.swift.maxCwndPackets * SwiftSpec.Q16
  beta : c.swift.betaQ16 ≤ SwiftSpec.Q16
  cut : c.swift.maxCutQ16 < SwiftSpec.Q16
  ema : c.swift.emaQ16 ≤ SwiftSpec.Q16
  target : 1 ≤ c.swift.rxTarget
  sum : c.swift.baseTargetNs + c.swift.hopNs * c.swift.forwardHops + c.swift.flowScaleNs ≤ SwiftSpec.maxU64

/-- The generator of the code stands for this control. The label of PLB is not in it. -/
structure Controls (g : image.SwiftGenerator) (c : Config) (k : Control) : Prop where
  config : SwiftProof.senderConfigOf g = c.swift
  fcwnd : g.fcwnd_q16.val = k.fcwndQ16
  ncwnd : g.ncwnd_q16.val = k.ncwndQ16
  fabricMarker : g.fabric_marker_ns.val = k.fabricMarkerNs
  nicMarker : g.nic_marker_ns.val = k.nicMarkerNs
  direction : SwiftProof.nicDirOf g.ncwnd_direction = k.ncwndDirection
  directionLe : g.ncwnd_direction.val ≤ 1
  gap : g.inter_packet_gap_ns.val = k.gapNs
  hasSample : g.has_sample = k.hasSample
  srtt : g.smoothed_rtt_ns.val = k.smoothedRttNs
  sdelay : g.smoothed_delay_ns.val = k.smoothedDelayNs
  rto : g.rto_ns.val = k.rtoNs
  fcwndLo : c.swift.minCwndQ16 ≤ k.fcwndQ16
  fcwndHi : k.fcwndQ16 ≤ c.swift.maxCwndPackets * SwiftSpec.Q16
  ncwndLo : SwiftSpec.Q16 ≤ k.ncwndQ16
  ncwndHi : k.ncwndQ16 ≤ c.swift.maxCwndPackets * SwiftSpec.Q16
  srttLe : k.smoothedRttNs ≤ SwiftSpec.maxSwiftTimeNs
  /-- The byte counters of Swift, which Falcon does not use. -/
  bytes : g.snd_una.val ≤ g.next_psn.val ∧ g.next_psn.val ≤ g.total_bytes.val

/-- What a step of the congestion control does not touch. -/
def Keeps (g g' : image.SwiftGenerator) : Prop :=
  g'.last_send_ns = g.last_send_ns ∧ g'.has_sent = g.has_sent ∧ g'.mtu_bytes = g.mtu_bytes ∧ g'.total_bytes = g.total_bytes

def TableOk (c : Config) (table : swift.SwiftScaleTable) : Prop :=
  ∀ b < SwiftSpec.scaleTableLen, (table.entries.val[b]?.getD 0#u64).val =
    SwiftSpec.scaleTableEntry b c.swift.minCwndQ16 (c.swift.maxCwndPackets * SwiftSpec.Q16) c.swift.flowScaleNs

open SwiftProof in
/-- The invariant of Swift, for a state in which one window stands for both. -/
theorem Controls.inv {g : image.SwiftGenerator} {c : Config} {k : Control} (h : Controls g c k) (hc : CcConfig c) :
    SenderInv { g with ncwnd_q16 := g.fcwnd_q16 } ∧ SenderInv { g with min_cwnd_q16 := swift.SWIFT_Q16, fcwnd_q16 := g.ncwnd_q16 } := by
  have hq : swift.SWIFT_Q16.val = SwiftSpec.Q16 := q16
  have e : ∀ f : SwiftSpec.SenderConfig → Nat, f (senderConfigOf g) = f c.swift := fun f => by rw [h.config]
  have e1 : g.mtu_bytes.val = _ := e (·.mtuBytes)
  have e2 : g.max_cwnd_packets.val = _ := e (·.maxCwndPackets)
  have e3 : g.min_cwnd_q16.val = _ := e (·.minCwndQ16)
  have e4 : g.beta_q16.val = _ := e (·.betaQ16)
  have e5 : g.max_cut_q16.val = _ := e (·.maxCutQ16)
  have e6 : g.ema_q16.val = _ := e (·.emaQ16)
  have e7 : g.rx_target.val = _ := e (·.rxTarget)
  have e8 : g.base_target_ns.val = _ := e (·.baseTargetNs)
  have e9 : g.hop_ns.val = _ := e (·.hopNs)
  have e10 : g.forward_hops.val = _ := e (·.forwardHops)
  have e11 : g.flow_scale_ns.val = _ := e (·.flowScaleNs)
  have f1 := h.fcwnd
  have f2 := h.ncwnd
  have f3 := h.fcwndLo
  have f4 := h.fcwndHi
  have f5 := h.ncwndLo
  have f6 := h.ncwndHi
  have hsum := hc.sum
  constructor
  · constructor <;> dsimp only
    case mtu_pos => rw [e1]; exact hc.mtu
    case max_cwnd_pos => rw [e2]; exact hc.max_pos
    case max_cwnd_bound => rw [e2]; exact hc.max_le
    case min_cwnd_pos => rw [e3]; exact hc.min_pos
    case min_le_max => rw [e3, e2]; exact hc.min_le
    case fcwnd_lo => omega
    case fcwnd_hi => rw [e2]; omega
    case ncwnd_lo => omega
    case ncwnd_hi => rw [e2]; omega
    case beta_le => rw [e4]; exact hc.beta
    case max_cut_lt => rw [e5]; exact hc.cut
    case ema_le => rw [e6]; exact hc.ema
    case rx_target_pos => rw [e7]; exact hc.target
    case target_sum => rw [e8, e9, e10, e11]; exact hsum
    case dir_valid => exact h.directionLe
    case una_le_next => exact h.bytes.1
    case next_le_total => exact h.bytes.2
  · constructor <;> dsimp only
    case mtu_pos => rw [e1]; exact hc.mtu
    case max_cwnd_pos => rw [e2]; exact hc.max_pos
    case max_cwnd_bound => rw [e2]; exact hc.max_le
    case min_cwnd_pos => rw [hq]; decide
    case min_le_max => rw [hq, e2]; exact Nat.le_mul_of_pos_left _ hc.max_pos
    case fcwnd_lo => omega
    case fcwnd_hi => rw [e2]; omega
    case ncwnd_lo => omega
    case ncwnd_hi => rw [e2]; omega
    case beta_le => rw [e4]; exact hc.beta
    case max_cut_lt => rw [e5]; exact hc.cut
    case ema_le => rw [e6]; exact hc.ema
    case rx_target_pos => rw [e7]; exact hc.target
    case target_sum => rw [e8, e9, e10, e11]; exact hsum
    case dir_valid => exact h.directionLe
    case una_le_next => exact h.bytes.1
    case next_le_total => exact h.bytes.2

/-! ## The gap -/

theorem pace_ns_spec (w rtt : U64) : falcon_cc.pace_ns w rtt ⦃ r => r.val = paceNs w.val rtt.val ⦄ := by
  unfold falcon_cc.pace_ns paceNs
  obtain ⟨res, hres, hm⟩ := SwiftProof.compute_ipg_refines w rtt
  rw [← ipg_same, hres]
  simp only [bind_ok]
  revert hm
  cases res <;> cases SwiftSpec.computeIpg w.val rtt.val <;> simp [Except.toOption]
  intro _; decide

/-! ## A retransmission -/

theorem on_repeat_spec {g : image.SwiftGenerator} {c : Config} {k : Control} (h : Controls g c k) (hc : CcConfig c)
    (count now : U64) :
    falcon_cc.on_repeat g count now ⦃ g' => Controls g' c (k.onRepeat c count.val now.val) ∧ Keeps g g' ⦄ := by
  have hq : swift.SWIFT_Q16.val = SwiftSpec.Q16 := q16
  have e : ∀ f : SwiftSpec.SenderConfig → Nat, f (SwiftProof.senderConfigOf g) = f c.swift := fun f => by rw [h.config]
  have e2 : g.max_cwnd_packets.val = _ := e (·.maxCwndPackets)
  have e3 : g.min_cwnd_q16.val = _ := e (·.minCwndQ16)
  have e5 : g.max_cut_q16.val = _ := e (·.maxCutQ16)
  have e6 : g.min_rto_ns.val = _ := e (·.minRtoNs)
  have hb := onRepeat_bounds (count := count.val) (now := now.val) hc.min_le ⟨h.fcwndLo, h.fcwndHi⟩
  unfold falcon_cc.on_repeat
  -- The guard.
  refine WP.spec_bind (Pₘ := fun r : U64 => r.val = if k.hasSample then k.smoothedRttNs else k.rtoNs) ?_ ?_
  · rw [h.hasSample]
    split <;> simp only [WP.spec_ok, *, if_true, if_false]
    · exact h.srtt
    · exact h.rto
  intro guard hguard
  have hone : (count = 1#u64) ↔ count.val = 1 := by
    constructor
    · intro hc; rw [hc]; rfl
    · intro hc; exact UScalar.eq_of_val_eq hc
  have hlimit : (UScalar.cast .U64 swift.SWIFT_RETRANSMIT_LIMIT).val = SwiftSpec.retransmitLimit := by
    simp [swift.SWIFT_RETRANSMIT_LIMIT, SwiftSpec.retransmitLimit]
  have hrest : (do
      let i2 ← lift (UScalar.cast .U64 swift.SWIFT_RETRANSMIT_LIMIT)
      if count >= i2
      then ok (g.min_cwnd_q16, now)
      else ok (g.fcwnd_q16, g.fabric_marker_ns)) ⦃ r => (r.1.val, r.2.val) =
        if count.val ≥ SwiftSpec.retransmitLimit then (c.swift.minCwndQ16, now.val) else (k.fcwndQ16, k.fabricMarkerNs) ⦄ := by
    simp only [lift, bind_ok]
    have hiff : (count ≥ UScalar.cast .U64 swift.SWIFT_RETRANSMIT_LIMIT) ↔ count.val ≥ SwiftSpec.retransmitLimit := by
      rw [← hlimit]; rfl
    by_cases hc : count.val ≥ SwiftSpec.retransmitLimit
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]; simp only [WP.spec_ok]; rw [e3]
    · rw [ite_eq_right (fun x => hc (hiff.mp x)), ite_eq_right hc]; simp only [WP.spec_ok]; rw [h.fcwnd, h.fabricMarker]
  refine WP.spec_bind (Pₘ := fun r : U64 × U64 => (r.1.val, r.2.val) =
    ((k.onRepeat c count.val now.val).fcwndQ16, (k.onRepeat c count.val now.val).fabricMarkerNs)) ?_ ?_
  · unfold Control.onRepeat
    dsimp only
    rw [← hguard, ← h.fabricMarker]
    split
    case isTrue h1 =>
      rw [← elapsed_same, SwiftProof.has_rtt_elapsed_refines]
      simp only [bind_ok]
      by_cases hel : SwiftSpec.hasRttElapsed g.fabric_marker_ns.val now.val guard.val = true
      · rw [ite_eq_left hel, ite_eq_left ⟨hone.mp h1, hel⟩]
        simp only [lift, bind_ok]
        have b1 : (UScalar.cast .U128 swift.SWIFT_Q16).val = SwiftSpec.Q16 := by rw [SwiftProof.cast_u64_u128, hq]
        have b2 : (UScalar.cast .U128 g.max_cut_q16).val = c.swift.maxCutQ16 := by rw [SwiftProof.cast_u32_u128, e5]
        have b3 : (UScalar.cast .U128 g.fcwnd_q16).val = k.fcwndQ16 := by rw [SwiftProof.cast_u64_u128, h.fcwnd]
        have hcut := hc.cut
        have hq0 : 0 < SwiftSpec.Q16 := by decide
        step as ⟨kept, hkept⟩
        have hkept : kept.val = SwiftSpec.Q16 - c.swift.maxCutQ16 := by omega
        have hfb : k.fcwndQ16 ≤ 2 ^ 32 := by
          have h1 := h.fcwndHi
          have h2 := Nat.mul_le_mul_right SwiftSpec.Q16 hc.max_le
          have h3 : SwiftSpec.maxCwndPacketsBound * SwiftSpec.Q16 = 2 ^ 32 := by decide
          omega
        have hprod : k.fcwndQ16 * kept.val ≤ 2 ^ 32 * 2 ^ 16 := by
          apply Nat.mul_le_mul hfb
          have : SwiftSpec.Q16 = 2 ^ 16 := by decide
          omega
        obtain ⟨p, hp, pv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 g.fcwnd_q16) (y := kept) (by
          rw [b3, SwiftProof.u128_max_val]; exact hprod.trans (by decide)))
        rw [hp]
        simp only [bind_ok]
        obtain ⟨q, hq1, qv⟩ := success (U128.div_spec p (y := UScalar.cast .U128 swift.SWIFT_Q16) (by rw [b1]; decide))
        rw [hq1]
        simp only [bind_ok]
        obtain ⟨m, hm, mv⟩ := success (U64.mul_spec (x := g.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
          rw [hq, e2, SwiftProof.u64_max_val]
          exact (Nat.mul_le_mul_right _ hc.max_le).trans (by decide)))
        rw [hm]
        simp only [bind_ok]
        have mv' : m.val = c.swift.maxCwndPackets * SwiftSpec.Q16 := by rw [mv, e2, hq]
        obtain ⟨r, hr, rv⟩ := SwiftProof.clamp_u128_to_u64_refines q g.min_cwnd_q16 m (by rw [e3, mv']; exact hc.min_le)
        rw [← clamp_same, hr]
        simp only [bind_ok, WP.spec_ok, Prod.mk.injEq, and_true]
        rw [rv, qv, pv, b3, b1, hkept, e3, mv']
        rfl
      · have hel' : SwiftSpec.hasRttElapsed g.fabric_marker_ns.val now.val guard.val = false := by simpa using hel
        rw [ite_eq_right hel, ite_eq_right (fun hc => hel hc.2)]
        apply WP.spec_mono hrest
        intro r hr
        rw [hr]
        split <;> simp [h.fabricMarker]
    case isFalse h1 =>
      rw [ite_eq_right (fun hc => h1 (hone.mpr hc.1))]
      apply WP.spec_mono hrest
      intro r hr
      rw [hr]
      split <;> simp [h.fabricMarker]
  rintro ⟨w, m⟩ hwm
  simp only [Prod.mk.injEq] at hwm
  obtain ⟨hw, hm⟩ := hwm
  step with pace_ns_spec as ⟨gap, hgap⟩
  have hs := h.srtt
  have hsl := h.srttLe
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  have htwo : swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR.val = SwiftSpec.retransmitTimeoutScalar := by
    simp [swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR, SwiftSpec.retransmitTimeoutScalar]
  obtain ⟨rto, hrto, rtov⟩ := success (U64.mul_spec (x := swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR) (y := g.smoothed_rtt_ns) (by
    rw [htwo, hs, SwiftProof.u64_max_val, show SwiftSpec.retransmitTimeoutScalar = 2 from rfl]
    have : SwiftSpec.maxU64 = 2 ^ 64 - 1 := rfl
    omega))
  rw [hrto]
  simp only [bind_ok]
  rw [htwo, hs] at rtov
  have main : ∀ x : U64, x.val = max (SwiftSpec.retransmitTimeoutScalar * k.smoothedRttNs) c.swift.minRtoNs →
      Controls { g with rto_ns := x, fcwnd_q16 := w, fabric_marker_ns := m, inter_packet_gap_ns := gap } c
        (k.onRepeat c count.val now.val) := by
    intro x hx
    constructor
    case config => exact h.config
    case fcwnd => exact hw
    case ncwnd => exact h.ncwnd
    case fabricMarker => exact hm
    case nicMarker => exact h.nicMarker
    case direction => exact h.direction
    case directionLe => exact h.directionLe
    case gap => show gap.val = _; rw [hgap, hw, hs]; rfl
    case hasSample => exact h.hasSample
    case srtt => exact hs
    case sdelay => exact h.sdelay
    case rto => exact hx
    case fcwndLo => exact hb.1
    case fcwndHi => exact hb.2
    case ncwndLo => exact h.ncwndLo
    case ncwndHi => exact h.ncwndHi
    case srttLe => exact hsl
    case bytes => exact h.bytes
  split
  case isTrue hge =>
    have hge : g.min_rto_ns.val ≤ rto.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨main rto (by omega), rfl, rfl, rfl, rfl⟩
  case isFalse hlt =>
    have hlt : rto.val < g.min_rto_ns.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨main g.min_rto_ns (by omega), rfl, rfl, rfl, rfl⟩

/-! ## A reply -/

def eventOf (e : falcon_cc.FalconReplyEvent) : ReplyEvent :=
  { nack := e.nack, rttNs := e.rtt_ns.val, delayNs := e.delay_ns.val, rxLevel := e.rx_level.val, numAcked := e.packets_acked.val
    nowNs := e.now_ns.val }

theorem emaUpdate_le {old sample alpha bound : Nat} (ha : alpha ≤ SwiftSpec.Q16) (ho : old ≤ bound) (hs : sample ≤ bound) :
    SwiftSpec.emaUpdate old sample alpha ≤ bound := by
  unfold SwiftSpec.emaUpdate
  have h1 := Nat.mul_le_mul_left (SwiftSpec.Q16 - alpha) ho
  have h2 := Nat.mul_le_mul_left alpha hs
  have h3 : (SwiftSpec.Q16 - alpha) * bound + alpha * bound = SwiftSpec.Q16 * bound := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  exact Nat.div_le_of_le_mul (by omega)

theorem smoothed_spec {g : image.SwiftGenerator} {c : Config} {k : Control} (h : Controls g c k) (hc : CcConfig c)
    (old sample : U64) :
    falcon_cc.smoothed g old sample ⦃ r => r.val =
      if k.hasSample then SwiftSpec.emaUpdate old.val sample.val c.swift.emaQ16 else sample.val ⦄ := by
  unfold falcon_cc.smoothed
  have e6 : g.ema_q16.val = c.swift.emaQ16 := by rw [← h.config]; rfl
  rw [h.hasSample]
  split
  case isTrue ht =>
    obtain ⟨r, hr, rv⟩ := SwiftProof.ema_update_u64_refines old sample g.ema_q16 (by rw [e6]; exact hc.ema)
    rw [← ema_same, hr]
    simp only [WP.spec_ok]
    rw [rv, e6]
  case isFalse hf => simp only [WP.spec_ok]

theorem fabric_window_ncwnd (g : image.SwiftGenerator) (table : swift.SwiftScaleTable) (a b d e : U64) (x : U64) :
    swift.compute_fabric_window { g with ncwnd_q16 := x } table a b d e = swift.compute_fabric_window g table a b d e := rfl

theorem on_reply_event_spec {g : image.SwiftGenerator} {c : Config} {k : Control} (h : Controls g c k) (hc : CcConfig c)
    {table : swift.SwiftScaleTable} (ht : TableOk c table) (e : falcon_cc.FalconReplyEvent)
    (hrtt : e.rtt_ns.val ≤ SwiftSpec.maxSwiftTimeNs) :
    falcon_cc.on_reply_event g table e ⦃ g' => Controls g' c (k.onReply c (eventOf e)) ∧ Keeps g g' ⦄ := by
  obtain ⟨i1, i2⟩ := h.inv hc
  have hq : swift.SWIFT_Q16.val = SwiftSpec.Q16 := q16
  have ex : ∀ f : SwiftSpec.SenderConfig → Nat, f (SwiftProof.senderConfigOf g) = f c.swift := fun f => by rw [h.config]
  have e2 : g.max_cwnd_packets.val = _ := ex (·.maxCwndPackets)
  have e3 : g.min_cwnd_q16.val = _ := ex (·.minCwndQ16)
  have e4 : g.flow_scale_ns.val = _ := ex (·.flowScaleNs)
  unfold falcon_cc.on_reply_event
  step with smoothed_spec h hc g.smoothed_rtt_ns e.rtt_ns as ⟨srtt, hsrtt⟩
  step with smoothed_spec h hc g.smoothed_delay_ns e.delay_ns as ⟨sdelay, hsdelay⟩
  rw [h.srtt] at hsrtt
  rw [h.sdelay] at hsdelay
  obtain ⟨fab, hfab, fabv, fablo, fabhi⟩ := SwiftProof.compute_fabric_window_refines { g with ncwnd_q16 := g.fcwnd_q16 } table
    sdelay e.rtt_ns e.now_ns e.packets_acked i1 (by
      intro b hb
      have := ht b hb
      dsimp only
      rw [e2, e3, e4]; exact this)
  rw [fabric_window_same, fabric_window_ncwnd] at hfab
  rw [hfab]
  simp only [bind_ok]
  have hnicc : SwiftProof.senderConfigOf { g with min_cwnd_q16 := swift.SWIFT_Q16, fcwnd_q16 := g.ncwnd_q16 } = c.nic := by
    unfold Config.nic
    rw [← h.config]
    unfold SwiftProof.senderConfigOf
    dsimp only
    rw [hq]
  have hnic : (if e.nack = true then swift.compute_nic_resource_nack { g with min_cwnd_q16 := swift.SWIFT_Q16 } e.rtt_ns e.now_ns
      else swift.compute_nic_window { g with min_cwnd_q16 := swift.SWIFT_Q16 } e.rx_level e.rtt_ns e.now_ns) ⦃ r =>
      (r.ncwnd_q16.val, SwiftProof.nicDirOf r.ncwnd_direction, r.nic_marker_ns.val) =
        (if e.nack then SwiftSpec.computeNicResourceNack c.nic k.ncwndQ16 k.ncwndDirection k.nicMarkerNs e.rtt_ns.val e.now_ns.val
          else SwiftSpec.computeNicWindow c.nic k.ncwndQ16 k.ncwndDirection k.nicMarkerNs e.rx_level.val e.rtt_ns.val e.now_ns.val) ∧
      SwiftSpec.Q16 ≤ r.ncwnd_q16.val ∧ r.ncwnd_q16.val ≤ c.swift.maxCwndPackets * SwiftSpec.Q16 ∧ r.ncwnd_direction.val ≤ 1 ⦄ := by
    split
    case isTrue hn =>
      obtain ⟨r, hr, r1, r2, r3, r4⟩ := SwiftProof.compute_nic_resource_nack_refines _ e.rtt_ns e.now_ns i2
      rw [nic_nack_same] at hr
      rw [show swift.compute_nic_resource_nack { g with min_cwnd_q16 := swift.SWIFT_Q16 } e.rtt_ns e.now_ns = ok r from hr]
      simp only [WP.spec_ok]
      rw [hnicc] at r1
      dsimp only at r1 r2 r3
      rw [h.ncwnd, h.direction, h.nicMarker] at r1
      rw [hq] at r2
      rw [e2] at r3
      exact ⟨r1, r2, r3, r4⟩
    case isFalse hn =>
      obtain ⟨r, hr, r1, r2, r3, r4⟩ := SwiftProof.compute_nic_window_refines _ e.rx_level e.rtt_ns e.now_ns i2
      rw [nic_window_same] at hr
      rw [show swift.compute_nic_window { g with min_cwnd_q16 := swift.SWIFT_Q16 } e.rx_level e.rtt_ns e.now_ns = ok r from hr]
      simp only [WP.spec_ok]
      rw [hnicc] at r1
      dsimp only at r1 r2 r3
      rw [h.ncwnd, h.direction, h.nicMarker] at r1
      rw [hq] at r2
      rw [e2] at r3
      exact ⟨r1, r2, r3, r4⟩
  apply WP.spec_bind hnic
  rintro nic ⟨n1, n2, n3, n4⟩
  step with pace_ns_spec as ⟨gap, hgap⟩
  have hfc : SwiftProof.senderConfigOf { g with ncwnd_q16 := g.fcwnd_q16 } = c.swift := h.config
  rw [hfc] at fabv
  dsimp only at fabv fablo fabhi
  rw [h.fcwnd, h.fabricMarker, hsdelay] at fabv
  rw [e3] at fablo
  rw [e2] at fabhi
  have f1 : fab.fcwnd_q16.val = (k.onReply c (eventOf e)).fcwndQ16 := congrArg Prod.fst fabv
  have f2 : fab.fabric_marker_ns.val = (k.onReply c (eventOf e)).fabricMarkerNs := congrArg Prod.snd fabv
  have g1 : nic.ncwnd_q16.val = (k.onReply c (eventOf e)).ncwndQ16 := congrArg Prod.fst n1
  have g2 : SwiftProof.nicDirOf nic.ncwnd_direction = (k.onReply c (eventOf e)).ncwndDirection := congrArg (·.2.1) n1
  have g3 : nic.nic_marker_ns.val = (k.onReply c (eventOf e)).nicMarkerNs := congrArg (·.2.2) n1
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  constructor
  case config => exact h.config
  case fcwnd => exact f1
  case ncwnd => exact g1
  case fabricMarker => exact f2
  case nicMarker => exact g3
  case direction => exact g2
  case directionLe => exact n4
  case gap => show gap.val = _; rw [hgap, f1]; rfl
  case hasSample => rfl
  case srtt => exact hsrtt
  case sdelay => exact hsdelay
  case rto => exact h.rto
  case fcwndLo => rw [← f1]; exact fablo
  case fcwndHi => rw [← f1]; exact fabhi
  case ncwndLo => rw [← g1]; exact n2
  case ncwndHi => rw [← g1]; exact n3
  case srttLe =>
    show (if k.hasSample then SwiftSpec.emaUpdate k.smoothedRttNs e.rtt_ns.val c.swift.emaQ16 else e.rtt_ns.val) ≤ _
    split
    · exact emaUpdate_le hc.ema h.srttLe hrtt
    · exact hrtt
  case bytes => exact h.bytes

/-- What the code hands to PLB is what the specification hands to it (`Control.onReply`). -/
theorem plb_event_spec {g : image.SwiftGenerator} {c : Config} {k : Control} (h : Controls g c k) (hc : CcConfig c)
    {table : swift.SwiftScaleTable} (ht : TableOk c table) (e : falcon_cc.FalconReplyEvent) :
    falcon_cc.plb_event g table e ⦃ r =>
      r.packets_acked = e.packets_acked ∧ r.smoothed_delay_ns.val = (k.onReply c (eventOf e)).smoothedDelayNs ∧
      r.delay_target_ns.val = SwiftSpec.fabricDelayTarget c.swift.baseTargetNs c.swift.hopNs c.swift.forwardHops
        c.swift.flowScaleNs k.fcwndQ16 c.swift.minCwndQ16 c.swift.maxCwndQ16 ∧
      r.old_window_q16.val = min k.fcwndQ16 k.ncwndQ16 ⦄ := by
  have ex : ∀ f : SwiftSpec.SenderConfig → Nat, f (SwiftProof.senderConfigOf g) = f c.swift := fun f => by rw [h.config]
  have e2 : g.max_cwnd_packets.val = _ := ex (·.maxCwndPackets)
  have e3 : g.min_cwnd_q16.val = _ := ex (·.minCwndQ16)
  have e4 : g.flow_scale_ns.val = _ := ex (·.flowScaleNs)
  have e8 : g.base_target_ns.val = _ := ex (·.baseTargetNs)
  have e9 : g.hop_ns.val = _ := ex (·.hopNs)
  have e10 : g.forward_hops.val = _ := ex (·.forwardHops)
  unfold falcon_cc.plb_event
  step with smoothed_spec h hc g.smoothed_delay_ns e.delay_ns as ⟨sdelay, hsdelay⟩
  rw [h.sdelay] at hsdelay
  obtain ⟨t, htt, tv⟩ := SwiftProof.fabric_delay_target_refines g table (by rw [e2]; exact hc.max_le) (by rw [e3]; exact hc.min_pos)
    (by rw [e8, e9, e10, e4]; exact hc.sum) (by intro b hb; rw [e2, e3, e4]; exact ht b hb)
  rw [target_same] at htt
  rw [htt]
  simp only [bind_ok]
  rw [e2, e3, e4, e8, e9, e10, h.fcwnd] at tv
  have h1 := h.fcwnd
  have h2 := h.ncwnd
  split
  case isTrue hle =>
    have hle : g.fcwnd_q16.val ≤ g.ncwnd_q16.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨by simp, hsdelay, tv, by omega⟩
  case isFalse hgt =>
    have hgt : g.ncwnd_q16.val < g.fcwnd_q16.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨by simp, hsdelay, tv, by omega⟩

end FalconProof
