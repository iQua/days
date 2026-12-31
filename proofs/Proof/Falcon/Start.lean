import Proof.Falcon.Arrive

/-!
# The parameters and the first states of Falcon
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec

theorem packets_same {c : Config} (h : 0 < c.swift.mtuBytes) :
    SelectiveSpec.totalPackets c.swift.mtuBytes c.swift.totalBytes = c.packets := by
  show (c.swift.totalBytes + c.swift.mtuBytes - 1) / c.swift.mtuBytes = c.packets
  unfold Config.packets SwiftSpec.packetsForBytes SwiftSpec.divCeil
  rw [ite_eq_right (by omega)]

/-! ## The parameters -/

/-- **The check of the code is the check of the specification**, with one more bound on the time to empty the receive buffer. The
parameters of Swift are checked by the function of Swift, those of PLB by the function of PLB. -/
theorem check_config_spec {g : image.SwiftGenerator} {f : falcon.FalconConfig} {c : Config} {stop : Nat}
    (hs : SwiftProof.senderConfigOf g = c.swift) (hv : SwiftSpec.validSenderConfig c.swift stop = true)
    (hp : c.plb.all PlbSpec.Config.valid = true) (hf : Params f c) :
    falcon.check_config g f ⦃ r => (r = .Ok () ↔ c.valid stop = true ∧
      c.rxPackets * SwiftSpec.rxServiceNs c.swift.mtuBytes c.rxServiceBps ≤ 2 ^ 62) ⦄ := by
  have ex : ∀ p : SwiftSpec.SenderConfig → Nat, p (SwiftProof.senderConfigOf g) = p c.swift := fun p => by rw [hs]
  have e1 : g.mtu_bytes.val = c.swift.mtuBytes := ex (·.mtuBytes)
  have e2 : g.total_bytes.val = c.swift.totalBytes := ex (·.totalBytes)
  have e3 : g.max_cwnd_packets.val = c.swift.maxCwndPackets := ex (·.maxCwndPackets)
  have e4 : g.min_cwnd_q16.val = c.swift.minCwndQ16 := ex (·.minCwndQ16)
  have e5 : g.min_rto_ns.val = c.swift.minRtoNs := ex (·.minRtoNs)
  have hv' := hv
  unfold SwiftSpec.validSenderConfig at hv'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
  have hmtu : 0 < c.swift.mtuBytes := by tauto
  have hcw : c.swift.maxCwndPackets ≤ SwiftSpec.maxCwndPacketsBound := by tauto
  have hcb : SwiftSpec.maxCwndPacketsBound = 65536 := rfl
  have hq : swift.SWIFT_Q16.val = SwiftSpec.Q16 := q16
  have hqv : SwiftSpec.Q16 = 65536 := rfl
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17⟩ := hf
  have k1 : (falcon.FALCON_MAX_TX_WINDOW).val = 1024 := by simp [falcon.FALCON_MAX_TX_WINDOW]
  have k2 : (falcon.FALCON_MAX_RX_WINDOW).val = 512 := by simp [falcon.FALCON_MAX_RX_WINDOW]
  have k3 : (falcon.FALCON_BITMAP_PACKETS).val = 128 := by simp [falcon.FALCON_BITMAP_PACKETS]
  have k4 : (swift.SWIFT_MAX_RX_PACKETS).val = SwiftSpec.maxRxPacketsBound := by
    simp [swift.SWIFT_MAX_RX_PACKETS, SwiftSpec.maxRxPacketsBound]
  have m32 : SwiftSpec.maxU32 = 2 ^ 32 - 1 := rfl
  have m64 : SwiftSpec.maxU64 = 2 ^ 64 - 1 := rfl
  -- The specification as a list of bounds.
  have hvalid : c.valid stop = true ↔ (1 ≤ c.swift.minRtoNs ∧ c.packets ≤ 2 ^ 32 - 1 ∧ c.swift.minCwndQ16 ≤ c.firstFcwndQ16 ∧
      c.firstFcwndQ16 ≤ c.swift.maxCwndQ16 ∧ SwiftSpec.Q16 ≤ c.firstNcwndQ16 ∧ c.firstNcwndQ16 ≤ c.swift.maxCwndQ16 ∧
      c.oooThreshold < 128 ∧ 1 ≤ c.rackFactorQ16 ∧ 1 ≤ c.tlpFactorQ16 ∧ 1 ≤ c.minTlpPtoNs ∧ 1 ≤ c.txWindow ∧ c.txWindow ≤ 1024 ∧
      1 ≤ c.rxWindow ∧ c.rxWindow ≤ 512 ∧ c.arThresholdQ16 ≤ c.swift.maxCwndQ16 ∧ c.arRate ≤ 15 ∧ 1 ≤ c.ackTimeoutNs ∧
      1 ≤ c.maxTimeouts ∧ 1 ≤ c.maxEarly ∧ 1 ≤ c.rxPackets ∧ c.rxPackets ≤ SwiftSpec.maxRxPacketsBound ∧
      c.swift.mtuBytes ≤ c.rxBytes ∧ 1 ≤ c.rxServiceBps) := by
    have b1 : c.rackFactorQ16 < 2 ^ 32 := by rw [← p5]; exact f.rack_factor_q16.hBounds
    have b2 : c.tlpFactorQ16 < 2 ^ 32 := by rw [← p6]; exact f.tlp_factor_q16.hBounds
    have b3 : c.minTlpPtoNs < 2 ^ 64 := by rw [← p7]; exact f.min_tlp_ns.hBounds
    have b4 : c.ackTimeoutNs < 2 ^ 64 := by rw [← p12]; exact f.ack_timeout_ns.hBounds
    have b5 : c.maxTimeouts < 2 ^ 32 := by rw [← p13]; exact f.max_timeouts.hBounds
    have b6 : c.maxEarly < 2 ^ 32 := by rw [← p14]; exact f.max_early.hBounds
    have b7 : c.rxBytes < 2 ^ 64 := by rw [← p16]; exact f.rx_bytes.hBounds
    have b8 : c.rxServiceBps < 2 ^ 64 := by rw [← p17]; exact f.rx_service_bps.hBounds
    unfold Config.valid
    rw [hv, hp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
    have w1 : FalconSpec.bitmapBits = 128 := rfl
    have w2 : FalconSpec.txWindowMax = 1024 := rfl
    have w3 : FalconSpec.rxWindowMax = 512 := rfl
    constructor
    · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | tauto | omega
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
      repeat' apply And.intro
      all_goals first | assumption | omega
  rw [hvalid]
  unfold falcon.check_config
  obtain ⟨most, hmost, mv⟩ := success (U64.mul_spec (x := g.max_cwnd_packets) (y := swift.SWIFT_Q16) (by
    rw [e3, hq, hqv, SwiftProof.u64_max_val, m64]; omega))
  rw [hmost, bind_ok]
  have mv : most.val = c.swift.maxCwndQ16 := by rw [mv, e3, hq]; rfl
  have z64 : (0#u64).val = 0 := rfl
  have z32 : (0#u32).val = 0 := rfl
  -- A refusal needs a bound that does not hold.
  have no : ∀ {Q : Prop} (e : falcon.FalconLimit), ¬ Q →
      ok (core.result.Result.Err e : core.result.Result Unit falcon.FalconLimit) ⦃ r => (r = .Ok () ↔ Q) ⦄ := by
    intro Q e h; simp [h]
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h1 =>
  have h1 : g.min_rto_ns.val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq h)
  obtain ⟨n, hn, nv⟩ := SelectiveProof.total_packets_refines g.mtu_bytes g.total_bytes (by omega)
  rw [hn, bind_ok]
  have nv : n.val = c.packets := by rw [nv, e1, e2]; exact packets_same hmtu
  have cm : (UScalar.cast .U64 core.num.U32.MAX).val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  simp only [lift, bind_ok]
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : (UScalar.cast .U64 core.num.U32.MAX).val < n.val := h; omega)
  case isFalse h2 =>
  have h2 : ¬ (UScalar.cast .U64 core.num.U32.MAX).val < n.val := h2
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : f.first_fcwnd_q16.val < g.min_cwnd_q16.val := h; omega)
  case isFalse h3 =>
  have h3 : ¬ f.first_fcwnd_q16.val < g.min_cwnd_q16.val := h3
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : most.val < f.first_fcwnd_q16.val := h; omega)
  case isFalse h4 =>
  have h4 : ¬ most.val < f.first_fcwnd_q16.val := h4
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : f.first_ncwnd_q16.val < swift.SWIFT_Q16.val := h; omega)
  case isFalse h5 =>
  have h5 : ¬ f.first_ncwnd_q16.val < swift.SWIFT_Q16.val := h5
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : most.val < f.first_ncwnd_q16.val := h; omega)
  case isFalse h6 =>
  have h6 : ¬ most.val < f.first_ncwnd_q16.val := h6
  have co : (UScalar.cast .U64 f.ooo_threshold).val = c.oooThreshold := by rw [← p4]; simp
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : (falcon.FALCON_BITMAP_PACKETS).val ≤ (UScalar.cast .U64 f.ooo_threshold).val := h; omega)
  case isFalse h7 =>
  have h7 : ¬ (falcon.FALCON_BITMAP_PACKETS).val ≤ (UScalar.cast .U64 f.ooo_threshold).val := h7
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h8 =>
  have h8 : f.rack_factor_q16.val ≠ 0 := fun h => h8 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h9 =>
  have h9 : f.tlp_factor_q16.val ≠ 0 := fun h => h9 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h10 =>
  have h10 : f.min_tlp_ns.val ≠ 0 := fun h => h10 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h11 =>
  have h11 : f.tx_window.val ≠ 0 := fun h => h11 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : (falcon.FALCON_MAX_TX_WINDOW).val < f.tx_window.val := h; omega)
  case isFalse h12 =>
  have h12 : ¬ (falcon.FALCON_MAX_TX_WINDOW).val < f.tx_window.val := h12
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h13 =>
  have h13 : f.rx_window.val ≠ 0 := fun h => h13 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : (falcon.FALCON_MAX_RX_WINDOW).val < f.rx_window.val := h; omega)
  case isFalse h14 =>
  have h14 : ¬ (falcon.FALCON_MAX_RX_WINDOW).val < f.rx_window.val := h14
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : most.val < f.ar_threshold_q16.val := h; omega)
  case isFalse h15 =>
  have h15 : ¬ most.val < f.ar_threshold_q16.val := h15
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : (15#u32).val < f.ar_rate.val := h; have : (15#u32).val = 15 := rfl; omega)
  case isFalse h16 =>
  have h16 : ¬ (15#u32).val < f.ar_rate.val := h16
  have f15 : (15#u32).val = 15 := rfl
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h17 =>
  have h17 : f.ack_timeout_ns.val ≠ 0 := fun h => h17 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h18 =>
  have h18 : f.max_timeouts.val ≠ 0 := fun h => h18 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h19 =>
  have h19 : f.max_early.val ≠ 0 := fun h => h19 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h20 =>
  have h20 : f.rx_packets.val ≠ 0 := fun h => h20 (UScalar.eq_of_val_eq h)
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : (swift.SWIFT_MAX_RX_PACKETS).val < f.rx_packets.val := h; omega)
  case isFalse h21 =>
  have h21 : ¬ (swift.SWIFT_MAX_RX_PACKETS).val < f.rx_packets.val := h21
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h : f.rx_bytes.val < g.mtu_bytes.val := h; omega)
  case isFalse h22 =>
  have h22 : ¬ f.rx_bytes.val < g.mtu_bytes.val := h22
  apply spec_if <;> intro
  case isTrue h => exact no _ (by have h := congrArg UScalar.val h; omega)
  case isFalse h23 =>
  have h23 : f.rx_service_bps.val ≠ 0 := fun h => h23 (UScalar.eq_of_val_eq h)
  obtain ⟨o, ho, ov⟩ := SwiftProof.rx_service_ns_refines g.mtu_bytes f.rx_service_bps
  rw [show RustSwift.swift.rx_service_ns = swift.rx_service_ns by with_unfolding_all rfl] at ho
  rw [ho, bind_ok]
  rw [e1, p17] at ov
  cases o with
  | none =>
    dsimp only at ov ⊢
    apply no
    rintro ⟨_, h⟩
    have hge : SwiftSpec.rxServiceNs c.swift.mtuBytes c.rxServiceBps ≤
        c.rxPackets * SwiftSpec.rxServiceNs c.swift.mtuBytes c.rxServiceBps := Nat.le_mul_of_pos_left _ (by omega)
    omega
  | some d =>
    dsimp only at ov ⊢
    have hca := U64.checked_mul_bv_spec d f.rx_packets
    have hprod : c.rxPackets * SwiftSpec.rxServiceNs c.swift.mtuBytes c.rxServiceBps = d.val * f.rx_packets.val := by
      rw [ov.2, p15, Nat.mul_comm]
    rw [hprod]
    rcases ho2 : U64.checked_mul d f.rx_packets with _ | all
    · rw [ho2] at hca
      apply no
      rintro ⟨_, h⟩
      have : U64.max < d.val * f.rx_packets.val := by simpa using hca
      rw [SwiftProof.u64_max_val] at this
      omega
    · rw [ho2] at hca
      dsimp only
      have hall : all.val = d.val * f.rx_packets.val := hca.2.1
      have hrx : falcon.FALCON_MAX_RX_TIME_NS = ok 4611686018427387904#u64 := by
        unfold falcon.FALCON_MAX_RX_TIME_NS
        with_unfolding_all rfl
      rw [hrx, bind_ok]
      have hrv : (4611686018427387904#u64).val = 2 ^ 62 := rfl
      apply spec_if <;> intro
      case isTrue h =>
        have h : all.val ≤ (4611686018427387904#u64).val := h
        simp only [WP.spec_ok, true_iff]
        refine ⟨?_, by omega⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      case isFalse h =>
        have h : ¬ all.val ≤ (4611686018427387904#u64).val := h
        exact no _ (by rintro ⟨_, h'⟩; omega)

/-- Valid parameters are enough for the sender. -/
theorem valid_tx {c : Config} {stop : Nat} (h : c.valid stop = true) : TxConfig c := by
  unfold Config.valid SwiftSpec.validSenderConfig at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have m32 : SwiftSpec.maxU32 = 2 ^ 32 - 1 := rfl
  have b : FalconSpec.bitmapBits = 128 := rfl
  have t : FalconSpec.txWindowMax = 1024 := rfl
  have q : c.swift.maxCwndQ16 = c.swift.maxCwndPackets * SwiftSpec.Q16 := rfl
  rw [q] at h
  constructor
  case toCcConfig => constructor <;> first | tauto | omega
  all_goals first | tauto | omega

/-- Valid parameters and the bound on the time are enough for the receiver. -/
theorem valid_rx {c : Config} {stop : Nat} (h : c.valid stop = true)
    (ht : c.rxPackets * SwiftSpec.rxServiceNs c.swift.mtuBytes c.rxServiceBps ≤ 2 ^ 62) : RxConfig c := by
  unfold Config.valid SwiftSpec.validSenderConfig at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have m32 : SwiftSpec.maxU32 = 2 ^ 32 - 1 := rfl
  have m64 : SwiftSpec.maxU64 = 2 ^ 64 - 1 := rfl
  have w : FalconSpec.rxWindowMax = 512 := rfl
  have hp : 1 ≤ c.packets := by
    have h1 : 0 < c.swift.mtuBytes := by tauto
    have h2 : 0 < c.swift.totalBytes := by tauto
    unfold Config.packets SwiftSpec.packetsForBytes SwiftSpec.divCeil
    rw [ite_eq_right (by omega), Nat.le_div_iff_mul_le h1]
    omega
  constructor
  case rxTime => exact ht
  case packets => exact ⟨hp, by omega⟩
  all_goals first | tauto | omega

/-! ## The first states -/

/-- A generator of Swift that has not sent. -/
structure Fresh (g : image.SwiftGenerator) : Prop where
  fabricMarker : g.fabric_marker_ns.val = 0
  nicMarker : g.nic_marker_ns.val = 0
  direction : g.ncwnd_direction = swift.SWIFT_NIC_INCREASE
  gap : g.inter_packet_gap_ns.val = 0
  hasSample : g.has_sample = false
  srtt : g.smoothed_rtt_ns.val = 0
  sdelay : g.smoothed_delay_ns.val = 0
  lastSend : g.last_send_ns.val = 0
  hasSent : g.has_sent = false
  bytes : g.snd_una.val ≤ g.next_psn.val ∧ g.next_psn.val ≤ g.total_bytes.val

theorem new_sender_spec {g : image.SwiftGenerator} {f : falcon.FalconConfig} {c : Config} (hs : SwiftProof.senderConfigOf g = c.swift)
    (hf : Params f c) (hc : TxConfig c) (hg : Fresh g) (start stop : Nat) (gated : Bool) :
    falcon.new_sender g f ⦃ s => ∃ k, Sends 0 s c k (FalconSpec.Sender.init c start stop gated) ⦄ := by
  unfold falcon.new_sender
  have ex : ∀ p : SwiftSpec.SenderConfig → Nat, p (SwiftProof.senderConfigOf g) = p c.swift := fun p => by rw [hs]
  have e1 : g.mtu_bytes.val = c.swift.mtuBytes := ex (·.mtuBytes)
  have e2 : g.total_bytes.val = c.swift.totalBytes := ex (·.totalBytes)
  have e3 : g.max_cwnd_packets.val = c.swift.maxCwndPackets := ex (·.maxCwndPackets)
  have e5 : g.min_rto_ns.val = c.swift.minRtoNs := ex (·.minRtoNs)
  have hmtu := hc.mtu
  have htx := hc.txWindow
  have hfx := hf.txWindow
  obtain ⟨n, hn, nv⟩ := SelectiveProof.total_packets_refines g.mtu_bytes g.total_bytes (by omega)
  rw [hn, bind_ok]
  have nv : n.val = c.packets := by rw [nv, e1, e2]; exact packets_same hmtu
  simp only [lift, bind_ok]
  have ct : (UScalar.cast .U64 f.tx_window).val = c.txWindow := by rw [← hfx]; simp
  refine WP.spec_bind (Pₘ := fun x : U64 => x.val = min c.txWindow c.swift.maxCwndPackets) ?_ ?_
  · split
    case isTrue h =>
      have h : g.max_cwnd_packets.val < (UScalar.cast .U64 f.tx_window).val := h
      simp only [WP.spec_ok]; omega
    case isFalse h =>
      have h : ¬ g.max_cwnd_packets.val < (UScalar.cast .U64 f.tx_window).val := h
      simp only [WP.spec_ok]; omega
  intro room hroom
  refine WP.spec_bind (Pₘ := fun x : U64 => x.val = min c.packets (min c.txWindow c.swift.maxCwndPackets)) ?_ ?_
  · split
    case isTrue h =>
      have h : n.val < room.val := h
      simp only [WP.spec_ok]; omega
    case isFalse h =>
      have h : ¬ n.val < room.val := h
      simp only [WP.spec_ok]; omega
  intro room2 hroom2
  apply WP.spec_bind (new_window_spec room2 (by omega))
  rintro w ⟨k, hw, hk⟩
  simp only [WP.spec_ok]
  have hsrc := hc.min_le
  refine ⟨k, ?_⟩
  constructor
  case params => exact hf
  case packets => exact nv
  case control =>
    constructor
    case config => exact hs
    case fcwnd => exact hf.firstFcwnd
    case ncwnd => exact hf.firstNcwnd
    case fabricMarker => exact hg.fabricMarker
    case nicMarker => exact hg.nicMarker
    case direction => show SwiftProof.nicDirOf g.ncwnd_direction = _; rw [hg.direction]; with_unfolding_all rfl
    case directionLe => show g.ncwnd_direction.val ≤ 1; rw [hg.direction]; simp [swift.SWIFT_NIC_INCREASE]
    case gap => exact hg.gap
    case hasSample => exact hg.hasSample
    case srtt => exact hg.srtt
    case sdelay => exact hg.sdelay
    case rto => exact e5
    case fcwndLo => exact hc.firstFcwndLo
    case fcwndHi => exact hc.firstFcwndHi
    case ncwndLo => exact hc.firstNcwndLo
    case ncwndHi => exact hc.firstNcwndHi
    case srttLe => exact Nat.zero_le _
    case bytes => exact hg.bytes
  case window => exact hw
  case room => omega
  case next => show 0 + ([] : List Packet).length ≤ _; simp
  case probe => intro i p pr hp; simp [FalconSpec.Sender.init] at hp
  case probeOff => intro h; cases h
  case rack => exact ⟨0, by simp, fun i p hp => by simp [FalconSpec.Sender.init] at hp⟩
  case rackLimit => show (0#u64).val ≤ 0 + 128; simp
  case rackSent => exact Nat.le_refl _
  case rackOld => exact .inl rfl
  case rackXmit => rfl
  case rackXmitLt => exact .inl rfl
  case tlp => simp [FalconSpec.Sender.init]
  case lastActivity => rfl
  case sent => intro i p hp; simp [FalconSpec.Sender.init] at hp
  case departures => rfl
  case lastSend => exact hg.lastSend
  case hasSent => show g.has_sent = _; rw [hg.hasSent]; simp [FalconSpec.Sender.init]
  case probed => rfl
  case failed => rfl
  case time => exact Nat.zero_le _

theorem new_receiver_spec {g : image.SwiftGenerator} {f : falcon.FalconConfig} {c : Config} (hs : SwiftProof.senderConfigOf g = c.swift)
    (hf : Params f c) (hc : RxConfig c) (token : event.PayloadId) :
    falcon.new_receiver g f token ⦃ r => RecvIs 0 r c FalconSpec.Receiver.init ∧ ackTimer r = (token, false) ⦄ := by
  unfold falcon.new_receiver
  have ex : ∀ p : SwiftSpec.SenderConfig → Nat, p (SwiftProof.senderConfigOf g) = p c.swift := fun p => by rw [hs]
  have e1 : g.mtu_bytes.val = c.swift.mtuBytes := ex (·.mtuBytes)
  have e2 : g.total_bytes.val = c.swift.totalBytes := ex (·.totalBytes)
  have e3 : g.ema_q16.val = c.swift.emaQ16 := ex (·.emaQ16)
  have hmtu := hc.mtu
  have hrx := hf.rxPackets
  have hr := hc.rxPackets
  have hp := hc.packets
  have hw := hc.rxWindow
  have hbig : SwiftSpec.maxRxPacketsBound = 4096 := rfl
  obtain ⟨n, hn, nv⟩ := SelectiveProof.total_packets_refines g.mtu_bytes g.total_bytes (by omega)
  rw [hn, bind_ok]
  have nv : n.val = c.packets := by rw [nv, e1, e2]; exact packets_same hmtu
  refine WP.spec_bind (Pₘ := fun x : U64 => x.val = min c.packets c.rxPackets) ?_ ?_
  · split
    case isTrue h =>
      have h : n.val < f.rx_packets.val := h
      simp only [WP.spec_ok]; omega
    case isFalse h =>
      have h : ¬ n.val < f.rx_packets.val := h
      simp only [WP.spec_ok]; omega
  intro entries hent
  simp only [lift, bind_ok]
  have cu : (UScalar.cast .Usize entries).val = min c.packets c.rxPackets := by
    rw [← hent, UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : 4096 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    omega
  step with alloc.vec.from_elem_global_spec image.SwiftRxReservation.Insts.CoreCloneClone { finish_ns := 0#u64, bytes := 0#u64 }
    (UScalar.cast .Usize entries) (by rfl) as ⟨v, hv⟩
  simp only [alloc.vec.Vec.into_boxed_slice, bind_ok, WP.spec_ok]
  have ev : v.deref.val = List.replicate (UScalar.cast .Usize entries).val { finish_ns := 0#u64, bytes := 0#u64 } := by
    simpa [alloc.vec.Vec.deref] using hv
  have lv : v.deref.length = min c.packets c.rxPackets := by show v.deref.val.length = _; rw [ev, List.length_replicate, cu]
  have hz : (arrivals (Array.repeat 8#usize 0#u64)).val = List.replicate 8 0#u64 := by
    simp [arrivals, Array.repeat]
  have hr0 := ring_zeros hz (by omega) (by omega)
  have hl := arrivals_length (Array.repeat 8#usize 0#u64)
  refine ⟨?_, rfl⟩
  constructor
  case params => exact hf
  case mtu => exact e1
  case total => exact e2
  case packets => exact nv
  case ema => exact e3
  case base => rfl
  case arrived =>
    obtain ⟨h1, h2⟩ := ring_grow_to hr0 c.rxWindow (by omega)
    refine ⟨h1, fun j => ?_, Nat.zero_testBit 0⟩
    show (0 : Nat).testBit j = _
    rw [Nat.zero_testBit]
    by_cases hj : j < c.rxWindow
    · have := h2 (0 + j) (by omega) (by omega)
      rw [show (FalconSpec.Receiver.init).base = 0 from rfl, this]; simp
    · simp [hj]
  case baseLe => exact Nat.zero_le _
  case inside => intro j hj; exact absurd hj (by rw [show (FalconSpec.Receiver.init).bitmap = 0 from rfl, Nat.zero_testBit]; simp)
  case t1 => rfl
  case t2 => rfl
  case t2Le => exact Nat.zero_le _
  case label => rfl
  case own => rfl
  case ackDue => rfl
  case pool =>
    constructor
    case held => rfl
    case entries => exact lv
    case head => show 0 < v.deref.length; omega
    case at' => intro i x hx; simp [FalconSpec.Receiver.init, Pool.init] at hx
    case empty =>
      intro j hj _
      change j < v.deref.length at hj
      show v.deref.val[j]? = _
      rw [ev, List.getElem?_replicate, ite_eq_left (by omega)]
    case used => rfl
    case sum => rfl
    case usedLe => exact Nat.zero_le _
    case packetsEma => rfl
    case bytesEma => rfl
    case bytesEmaLe => exact Nat.zero_le _
    case last => rfl
    case first => intro x hx; simp [FalconSpec.Receiver.init, Pool.init] at hx
    case chain => intro i x y hx; simp [FalconSpec.Receiver.init, Pool.init] at hx
    case mono => intro i x y hx; simp [FalconSpec.Receiver.init, Pool.init] at hx
    case lastIs => exact .inl ⟨rfl, Nat.le_refl _⟩
  case heldLe => exact Nat.zero_le _
  case count => exact Nat.zero_le _

/-! ## Numbers for the rest of the simulator -/

/-- A reply has the size of the specification: with Ethernet, IPv6 and UDP below it. -/
theorem reply_bytes_spec {r : falcon.FalconReply} {t3 : Nat} {e : Reply} (h : ReplyIs r t3 e) :
    falcon.reply_bytes r.kind ⦃ n => n.val = e.wireBytes 62 ⦄ := by
  have hk := h.kind
  unfold falcon.reply_bytes Reply.wireBytes Reply.falconBytes
  revert hk
  cases r.kind <;> cases e.kind <;> intro hk <;> first | exact hk.elim | skip
  all_goals
    simp only [bind_ok, falcon.FALCON_ACK_BYTES, falcon.FALCON_EXTENDED_ACK_BYTES, falcon.FALCON_NACK_BYTES,
      falcon.FALCON_LOWER_LAYER_BYTES]
    step as ⟨n, hn⟩
    simpa using hn

/-- The bytes below the base. The last packet can be shorter. -/
theorem acknowledged_bytes_spec {T : Nat} {s : falcon.FalconSender} {c : Config} {k : Nat} {m : FalconSpec.Sender} (hc : TxConfig c)
    (h : Sends T s c k m) : falcon.acknowledged_bytes s ⦃ n => n.val = min (m.base * c.swift.mtuBytes) c.swift.totalBytes ⦄ := by
  have hs := h.control.config
  have e1 : s.control.mtu_bytes.val = c.swift.mtuBytes := congrArg (·.mtuBytes) hs
  have e2 : s.control.total_bytes.val = c.swift.totalBytes := congrArg (·.totalBytes) hs
  have hmtu := hc.mtu
  obtain ⟨n, hn, nv⟩ := SelectiveProof.frontier_bytes_refines s.control.mtu_bytes s.control.total_bytes s.window.base (by omega)
  unfold falcon.acknowledged_bytes
  rw [hn, WP.spec_ok, nv, e1, e2, h.window.baseEq]
  rfl

end FalconProof
