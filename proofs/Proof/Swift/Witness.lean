import Proof.Swift.Loss
import Proof.Swift.Validate
import Proof.Swift.LeanGuardBridge

/-!
# Live Scalar witness for Swift congestion control (R28)

Checks ten concrete transitions and tables captured from real validated Scalar runs
(`tests/swift_witness.rs`) against both the independent specification (`SwiftSpec`) and the
extracted shipped Rust steps (`Proof.Swift.Sender`, `Proof.Swift.Receiver`, `Proof.Swift.Scale`).
Every premise (`validSenderConfig`, `validSenderState`, `validReceiverConfig`, `validReceiverState`,
`SenderInv`, `RingInv`, `ackMetaValidNat`) is discharged inside Lean's kernel by pure proof terms.
-/

namespace SwiftProof.Witness

open Aeneas.Std Result
open RustSwift SwiftSpec SwiftProof

def u8 (n : Nat) : U8 := UScalar.ofNatCore (n % 2 ^ 8) (Nat.mod_lt _ (by decide))
def u32 (n : Nat) : U32 := UScalar.ofNatCore (n % 2 ^ 32) (Nat.mod_lt _ (by decide))
def u64 (n : Nat) : U64 := UScalar.ofNatCore (n % 2 ^ 64) (Nat.mod_lt _ (by decide))
def u128 (n : Nat) : U128 := UScalar.ofNatCore (n % 2 ^ 128) (Nat.mod_lt _ (by decide))

@[simp] theorem u8_val (n : Nat) : (u8 n).val = n % 2 ^ 8 := by simp [u8]
@[simp] theorem u32_val (n : Nat) : (u32 n).val = n % 2 ^ 32 := by simp [u32]
@[simp] theorem u64_val (n : Nat) : (u64 n).val = n % 2 ^ 64 := by simp [u64]
@[simp] theorem u128_val (n : Nat) : (u128 n).val = n % 2 ^ 128 := by simp [u128]
@[simp] theorem u8_zero_eq_inc : u8 0 = swift.SWIFT_NIC_INCREASE := by
  apply UScalar.eq_of_val_eq; simp [swift.SWIFT_NIC_INCREASE]

structure SenderRow where
  bytes_emitted : Nat
  packets_emitted : Nat
  next_departure_ns : Nat
  next_status : Nat
  mtu_bytes : Nat
  total_bytes : Nat
  next_psn : Nat
  snd_una : Nat
  rto_ns : Nat
  min_rto_ns : Nat
  rto_deadline_ns : Nat
  base_target_ns : Nat
  hop_ns : Nat
  flow_scale_ns : Nat
  smoothed_rtt_ns : Nat
  smoothed_delay_ns : Nat
  fcwnd_q16 : Nat
  ncwnd_q16 : Nat
  fabric_marker_ns : Nat
  nic_marker_ns : Nat
  inter_packet_gap_ns : Nat
  last_send_ns : Nat
  min_cwnd_q16 : Nat
  max_cwnd_packets : Nat
  ai_q16 : Nat
  beta_q16 : Nat
  max_cut_q16 : Nat
  ema_q16 : Nat
  retransmit_count : Nat
  forward_hops : Nat
  rx_target : Nat
  ncwnd_direction : Nat
  has_sample : Bool
  has_sent : Bool
  in_retransmit : Bool
  pacer_armed : Bool
  pause_parked : Bool
  deriving BEq, DecidableEq, Repr

structure RxResRow where
  finish_ns : Nat
  bytes : Nat
  deriving BEq, DecidableEq, Repr

structure ReceiverRow where
  total_bytes : Nat
  mtu_bytes : Nat
  expected_psn : Nat
  ack_every_packets : Nat
  packets_since_ack : Nat
  ack_size_bytes : Nat
  nack_interval_ns : Nat
  last_nack : Option (List Nat)
  duplicate_ack : Bool
  rx_packets : Nat
  rx_bytes : Nat
  rx_service_bps : Nat
  ema_q16 : Nat
  used_packets : Nat
  used_bytes : Nat
  ema_packets_q16 : Nat
  ema_bytes_q16 : Nat
  last_finish_ns : Nat
  drain_armed : Bool
  ring : List RxResRow
  deriving BEq, DecidableEq, Repr

structure AckHeaderRow where
  acknowledgment : Nat
  t1_ns : Nat
  meta_word : Nat
  deriving BEq, DecidableEq, Repr

structure DataHeaderRow where
  psn : Nat
  t1_ns : Nat
  retransmission : Bool
  departed : Bool
  deriving BEq, DecidableEq, Repr

structure AckStepRow where
  now_ns : Nat
  stop_ns : Nat
  kind : Nat
  pace_count : Nat
  rec_fcwnd_after_q16 : Nat
  rec_ncwnd_after_q16 : Nat
  rec_smoothed_rtt_ns : Nat
  rec_smoothed_delay_ns : Nat
  rec_inter_packet_gap_ns : Nat
  header : AckHeaderRow
  before : SenderRow
  after : SenderRow
  deriving BEq, DecidableEq, Repr

structure PaceStepRow where
  now_ns : Nat
  stop_ns : Nat
  before : SenderRow
  after : SenderRow
  emitted_psn : Nat
  emitted_size : Nat
  emitted_retx : Bool
  deriving BEq, DecidableEq, Repr

structure RxDataStepRow where
  now_ns : Nat
  stop_ns : Nat
  size_bytes : Nat
  header : DataHeaderRow
  before : ReceiverRow
  after : ReceiverRow
  feedback_header : AckHeaderRow
  deriving BEq, DecidableEq, Repr

structure DrainStepRow where
  now_ns : Nat
  stop_ns : Nat
  before : ReceiverRow
  after : ReceiverRow
  deriving BEq, DecidableEq, Repr

structure ScaleTableRow where
  w_min : Nat
  w_max : Nat
  flow_scale_ns : Nat
  entries : List Nat
  deriving BEq, DecidableEq, Repr

structure Capture where
  tie_ack : AckStepRow
  over_ack : AckStepRow
  rtt_guard_ack1 : AckStepRow
  rtt_guard_ack2 : AckStepRow
  rx_exhaust_data : RxDataStepRow
  rx_exhaust_rnack : AckStepRow
  rx_drain : DrainStepRow
  frac_ack : AckStepRow
  frac_pace : PaceStepRow
  scale_table : ScaleTableRow
  deriving BEq, DecidableEq, Repr

def statusFromNat : Nat → SwiftSpec.Status
  | 0 => .scheduled
  | 1 => .blocked
  | 2 => .finished
  | _ => .stopped

def rustStatusFromNat : Nat → image.GeneratorStatus
  | 0 => .Scheduled
  | 1 => .Blocked
  | 2 => .Finished
  | _ => .Stopped

def feedbackKindFromNat : Nat → SwiftSpec.FeedbackKind
  | 0 => .ack
  | 1 => .nack
  | _ => .resourceNack

def rustFeedbackKindFromNat : Nat → swift.SwiftFeedbackKind
  | 0 => .Ack
  | 1 => .Nack
  | _ => .ResourceNack

def nicDirFromNat : Nat → SwiftSpec.NicDirection
  | 0 => .increase
  | _ => .decrease

def toSenderConfig (r : SenderRow) : SwiftSpec.SenderConfig where
  mtuBytes := r.mtu_bytes
  totalBytes := r.total_bytes
  minRtoNs := r.min_rto_ns
  baseTargetNs := r.base_target_ns
  hopNs := r.hop_ns
  flowScaleNs := r.flow_scale_ns
  forwardHops := r.forward_hops
  minCwndQ16 := r.min_cwnd_q16
  maxCwndPackets := r.max_cwnd_packets
  aiQ16 := r.ai_q16
  betaQ16 := r.beta_q16
  maxCutQ16 := r.max_cut_q16
  emaQ16 := r.ema_q16
  rxTarget := r.rx_target

def toSenderState (r : SenderRow) : SwiftSpec.SenderState where
  nextPsn := r.next_psn
  sndUna := r.snd_una
  bytesEmitted := r.bytes_emitted
  packetsEmitted := r.packets_emitted
  rtoNs := r.rto_ns
  rtoDeadlineNs := r.rto_deadline_ns
  smoothedRttNs := r.smoothed_rtt_ns
  smoothedDelayNs := r.smoothed_delay_ns
  fcwndQ16 := r.fcwnd_q16
  ncwndQ16 := r.ncwnd_q16
  fabricMarkerNs := r.fabric_marker_ns
  nicMarkerNs := r.nic_marker_ns
  interPacketGapNs := r.inter_packet_gap_ns
  lastSendNs := r.last_send_ns
  retransmitCount := r.retransmit_count
  ncwndDirection := nicDirFromNat r.ncwnd_direction
  hasSample := r.has_sample
  hasSent := r.has_sent
  inRetransmit := r.in_retransmit
  pacerArmed := r.pacer_armed
  pauseParked := r.pause_parked
  nextTickNs := r.next_departure_ns
  status := statusFromNat r.next_status

def toReceiverConfig (r : ReceiverRow) : SwiftSpec.ReceiverConfig where
  totalBytes := r.total_bytes
  mtuBytes := r.mtu_bytes
  ackEveryPackets := r.ack_every_packets
  nackIntervalNs := r.nack_interval_ns
  duplicateAck := r.duplicate_ack
  ackSizeBytes := r.ack_size_bytes
  rxPackets := r.rx_packets
  rxBytes := r.rx_bytes
  rxServiceBps := r.rx_service_bps
  emaQ16 := r.ema_q16

def toReceiverState (r : ReceiverRow) : SwiftSpec.ReceiverState where
  expectedPsn := r.expected_psn
  packetsSinceAck := r.packets_since_ack
  lastNack := match r.last_nack with
    | some [e, t] => some ⟨e, t⟩
    | _ => none
  usedPackets := r.used_packets
  usedBytes := r.used_bytes
  emaPacketsQ16 := r.ema_packets_q16
  emaBytesQ16 := r.ema_bytes_q16
  lastFinishNs := r.last_finish_ns
  drainArmed := r.drain_armed
  reservations := r.ring.map fun x => ⟨x.finish_ns, x.bytes⟩

def toFeedbackHeader (kind : Nat) (h : AckHeaderRow) : SwiftSpec.FeedbackHeader where
  kind := feedbackKindFromNat kind
  acknowledgment := h.acknowledgment
  t1Ns := h.t1_ns
  turnaroundOrT2Ns := ackMetaTimeNat h.meta_word
  rxBufferLevel := ackMetaLevelNat h.meta_word
  departed := ackMetaDepartedNat h.meta_word

def toDataHeader (h : DataHeaderRow) : SwiftSpec.DataHeader where
  psn := h.psn
  t1Ns := h.t1_ns
  retransmission := h.retransmission
  departed := h.departed

/-- Run `n` consecutive unblocked `SwiftSpec.onPace` transitions at the same timestamp `now`. -/
def stepPaces (cfg : SwiftSpec.SenderConfig) (st : SwiftSpec.SenderState)
    (stop now : Nat) : Nat → Except SwiftSpec.Refusal SwiftSpec.SenderState
  | 0 => .ok st
  | n + 1 => do
      let res ← SwiftSpec.onPace cfg st stop now false
      stepPaces cfg res.state stop now n

/-- Specification check of one captured feedback step (optionally followed by same-timestamp
    phase-1 pacing sends). -/
def checkAckStep (step : AckStepRow) : Bool :=
  let cfg := toSenderConfig step.before
  let st0 := toSenderState step.before
  let st1 := toSenderState step.after
  let hdr := toFeedbackHeader step.kind step.header
  SwiftSpec.validSenderConfig cfg step.stop_ns &&
  SwiftSpec.validSenderState cfg st0 step.stop_ns &&
  SwiftSpec.validSenderState cfg st1 step.stop_ns &&
  ackMetaValidNat step.header.meta_word &&
  match SwiftSpec.onFeedback cfg st0 step.stop_ns step.now_ns hdr with
  | .error _ => false
  | .ok fb =>
      decide (fb.state.fcwndQ16 = step.rec_fcwnd_after_q16) &&
      decide (fb.state.ncwndQ16 = step.rec_ncwnd_after_q16) &&
      decide (fb.state.smoothedRttNs = step.rec_smoothed_rtt_ns) &&
      decide (fb.state.smoothedDelayNs = step.rec_smoothed_delay_ns) &&
      decide (fb.state.interPacketGapNs = step.rec_inter_packet_gap_ns) &&
      match stepPaces cfg fb.state step.stop_ns step.now_ns step.pace_count with
      | .error _ => false
      | .ok fin => decide (fin = st1)

/-- Concrete Rust `image.SwiftGenerator` corresponding to a captured `SenderRow`. -/
def toRustSender (r : SenderRow) : image.SwiftGenerator where
  mtu_bytes := u64 r.mtu_bytes
  total_bytes := u64 r.total_bytes
  pacing_timer_payload := 0#u64
  next_psn := u64 r.next_psn
  snd_una := u64 r.snd_una
  rto_ns := u64 r.rto_ns
  min_rto_ns := u64 r.min_rto_ns
  rto_deadline_ns := u64 r.rto_deadline_ns
  base_target_ns := u64 r.base_target_ns
  hop_ns := u64 r.hop_ns
  flow_scale_ns := u64 r.flow_scale_ns
  smoothed_rtt_ns := u64 r.smoothed_rtt_ns
  smoothed_delay_ns := u64 r.smoothed_delay_ns
  fcwnd_q16 := u64 r.fcwnd_q16
  ncwnd_q16 := u64 r.ncwnd_q16
  fabric_marker_ns := u64 r.fabric_marker_ns
  nic_marker_ns := u64 r.nic_marker_ns
  inter_packet_gap_ns := u64 r.inter_packet_gap_ns
  last_send_ns := u64 r.last_send_ns
  min_cwnd_q16 := u64 r.min_cwnd_q16
  max_cwnd_packets := u64 r.max_cwnd_packets
  ai_q16 := u32 r.ai_q16
  beta_q16 := u32 r.beta_q16
  max_cut_q16 := u32 r.max_cut_q16
  ema_q16 := u32 r.ema_q16
  retransmit_count := u32 r.retransmit_count
  forward_hops := u32 r.forward_hops
  rx_target := u8 r.rx_target
  ncwnd_direction := u8 r.ncwnd_direction
  has_sample := r.has_sample
  has_sent := r.has_sent
  in_retransmit := r.in_retransmit
  pacer_armed := r.pacer_armed
  pause_parked := r.pause_parked

def toRustAckHeader (h : AckHeaderRow) : image.SwiftAckHeader :=
  image.SwiftAckHeader.mk (u64 h.acknowledgment) (u64 h.t1_ns) (u64 h.meta_word)

def toRustDataHeader (h : DataHeaderRow) : image.SwiftDataHeader where
  psn := u64 h.psn
  t1_ns := u64 h.t1_ns
  retransmission := h.retransmission
  departed := h.departed

/-- Concrete Rust `image.SwiftReceiverState` with `ring_head = 0` and bounded ring capacity. -/
def toRustReceiver (r : ReceiverRow) : image.SwiftReceiverState where
  flow := 0#u64
  total_bytes := u64 r.total_bytes
  mtu_bytes := u64 r.mtu_bytes
  expected_psn := u64 r.expected_psn
  ack_every_packets := u64 r.ack_every_packets
  packets_since_ack := u64 r.packets_since_ack
  ack_size_bytes := u64 r.ack_size_bytes
  nack_interval_ns := u64 r.nack_interval_ns
  last_nack := match r.last_nack with
    | some [e, t] => some ⟨u64 e, u64 t⟩
    | _ => none
  duplicate_ack := r.duplicate_ack
  drain_timer_payload := 1#u64
  rx_packets := u64 r.rx_packets
  rx_bytes := u64 r.rx_bytes
  rx_service_bps := u64 r.rx_service_bps
  ema_q16 := u32 r.ema_q16
  used_packets := u64 r.used_packets
  used_bytes := u64 r.used_bytes
  ema_packets_q16 := u64 r.ema_packets_q16
  ema_bytes_q16 := u128 r.ema_bytes_q16
  last_finish_ns := u64 r.last_finish_ns
  drain_armed := r.drain_armed
  ring_head := 0#u32
  ring_len := u32 r.ring.length
  ring :=
    let active : List image.SwiftRxReservation :=
      r.ring.map fun x => ⟨u64 x.finish_ns, u64 x.bytes⟩
    let pad : List image.SwiftRxReservation :=
      List.replicate (r.rx_packets - r.ring.length) ⟨0#u64, 0#u64⟩
    ⟨Slice.from ((active ++ pad).take SwiftSpec.maxRxPacketsBound) (by
      have h1 : ((active ++ pad).take SwiftSpec.maxRxPacketsBound).length ≤
          SwiftSpec.maxRxPacketsBound := List.length_take_le _ _
      have h2 := usize_max_ge_u32
      simp only [SwiftSpec.maxRxPacketsBound] at h1 ⊢
      omega)⟩

private def interiorEntries : List Nat :=
  [879, 790, 721, 665, 579, 516, 468, 428, 368, 323, 289, 261, 218, 187, 162, 142, 112, 90, 73, 59, 37, 22, 9]

/-- Zero-scaling table (130 zeros) used when `flow_scale_ns = 0`. -/
def zeroScaleTable : swift.SwiftScaleTable :=
  ⟨Aeneas.Std.Array.repeat 130#usize 0#u64⟩

/-- Exact captured data from the live Scalar runs in `tests/swift_witness.rs`. -/
def captured : Capture where
  tie_ack := {
    now_ns := 3408
    stop_ns := 1000000
    kind := 0
    pace_count := 1
    rec_fcwnd_after_q16 := 163840
    rec_ncwnd_after_q16 := 196608
    rec_smoothed_rtt_ns := 3408
    rec_smoothed_delay_ns := 3408
    rec_inter_packet_gap_ns := 0
    header := { acknowledgment := 1000, t1_ns := 0, meta_word := 2305843009213693952 }
    before := {
      bytes_emitted := 2000, packets_emitted := 2, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 2000, snd_una := 0,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 50000,
      base_target_ns := 3008, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 0, smoothed_delay_ns := 0,
      fcwnd_q16 := 131072, ncwnd_q16 := 131072,
      fabric_marker_ns := 0, nic_marker_ns := 0, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := false, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
    after := {
      bytes_emitted := 3000, packets_emitted := 3, next_departure_ns := 3408, next_status := 1,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 3000, snd_una := 1000,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 53408,
      base_target_ns := 3008, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 163840, ncwnd_q16 := 196608,
      fabric_marker_ns := 0, nic_marker_ns := 3408, inter_packet_gap_ns := 0, last_send_ns := 3408,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
  }
  over_ack := {
    now_ns := 3408
    stop_ns := 1000000
    kind := 0
    pace_count := 0
    rec_fcwnd_after_q16 := 131042
    rec_ncwnd_after_q16 := 196608
    rec_smoothed_rtt_ns := 3408
    rec_smoothed_delay_ns := 3408
    rec_inter_packet_gap_ns := 0
    header := { acknowledgment := 1000, t1_ns := 0, meta_word := 2305843009213693952 }
    before := {
      bytes_emitted := 2000, packets_emitted := 2, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 2000, snd_una := 0,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 50000,
      base_target_ns := 3007, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 0, smoothed_delay_ns := 0,
      fcwnd_q16 := 131072, ncwnd_q16 := 131072,
      fabric_marker_ns := 0, nic_marker_ns := 0, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := false, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
    after := {
      bytes_emitted := 2000, packets_emitted := 2, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 2000, snd_una := 1000,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 53408,
      base_target_ns := 3007, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 131042, ncwnd_q16 := 196608,
      fabric_marker_ns := 3408, nic_marker_ns := 3408, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
  }
  rtt_guard_ack1 := {
    now_ns := 3408
    stop_ns := 1000000
    kind := 0
    pace_count := 0
    rec_fcwnd_after_q16 := 131072
    rec_ncwnd_after_q16 := 327680
    rec_smoothed_rtt_ns := 3408
    rec_smoothed_delay_ns := 3408
    rec_inter_packet_gap_ns := 0
    header := { acknowledgment := 1000, t1_ns := 0, meta_word := 2305843009213693952 }
    before := {
      bytes_emitted := 4000, packets_emitted := 4, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 8000, next_psn := 4000, snd_una := 0,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 50000,
      base_target_ns := 300, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 0, smoothed_delay_ns := 0,
      fcwnd_q16 := 262144, ncwnd_q16 := 262144,
      fabric_marker_ns := 0, nic_marker_ns := 0, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := false, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
    after := {
      bytes_emitted := 4000, packets_emitted := 4, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 8000, next_psn := 4000, snd_una := 1000,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 53408,
      base_target_ns := 300, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 131072, ncwnd_q16 := 327680,
      fabric_marker_ns := 3408, nic_marker_ns := 3408, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
  }
  rtt_guard_ack2 := {
    now_ns := 4208
    stop_ns := 1000000
    kind := 0
    pace_count := 0
    rec_fcwnd_after_q16 := 131072
    rec_ncwnd_after_q16 := 327680
    rec_smoothed_rtt_ns := 3408
    rec_smoothed_delay_ns := 3408
    rec_inter_packet_gap_ns := 0
    header := { acknowledgment := 2000, t1_ns := 800, meta_word := 2305843009213693952 }
    before := {
      bytes_emitted := 4000, packets_emitted := 4, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 8000, next_psn := 4000, snd_una := 1000,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 53408,
      base_target_ns := 300, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 131072, ncwnd_q16 := 327680,
      fabric_marker_ns := 3408, nic_marker_ns := 3408, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
    after := {
      bytes_emitted := 4000, packets_emitted := 4, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 8000, next_psn := 4000, snd_una := 2000,
      rto_ns := 50000, min_rto_ns := 50000, rto_deadline_ns := 54208,
      base_target_ns := 300, hop_ns := 100, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 131072, ncwnd_q16 := 327680,
      fabric_marker_ns := 3408, nic_marker_ns := 3408, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 6554, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
  }
  rx_exhaust_data := {
    now_ns := 8208
    stop_ns := 5000000
    size_bytes := 1000
    header := { psn := 2000, t1_ns := 5008, retransmission := true, departed := true }
    before := {
      total_bytes := 6000, mtu_bytes := 1000, expected_psn := 2000,
      ack_every_packets := 1, packets_since_ack := 0, ack_size_bytes := 64,
      nack_interval_ns := 500000, last_nack := none, duplicate_ack := true,
      rx_packets := 2, rx_bytes := 2000, rx_service_bps := 1000000000, ema_q16 := 65536,
      used_packets := 2, used_bytes := 2000, ema_packets_q16 := 131072,
      ema_bytes_q16 := 131072000, last_finish_ns := 19200, drain_armed := true,
      ring := [⟨11200, 1000⟩, ⟨19200, 1000⟩]
    }
    after := {
      total_bytes := 6000, mtu_bytes := 1000, expected_psn := 2000,
      ack_every_packets := 1, packets_since_ack := 0, ack_size_bytes := 64,
      nack_interval_ns := 500000, last_nack := none, duplicate_ack := true,
      rx_packets := 2, rx_bytes := 2000, rx_service_bps := 1000000000, ema_q16 := 65536,
      used_packets := 2, used_bytes := 2000, ema_packets_q16 := 131072,
      ema_bytes_q16 := 131072000, last_finish_ns := 19200, drain_armed := true,
      ring := [⟨11200, 1000⟩, ⟨19200, 1000⟩]
    }
    feedback_header := { acknowledgment := 2000, t1_ns := 5008, meta_word := 4539628424389459968 }
  }
  rx_exhaust_rnack := {
    now_ns := 8416
    stop_ns := 5000000
    kind := 2
    pace_count := 1
    rec_fcwnd_after_q16 := 293948
    rec_ncwnd_after_q16 := 65536
    rec_smoothed_rtt_ns := 3408
    rec_smoothed_delay_ns := 3408
    rec_inter_packet_gap_ns := 0
    header := { acknowledgment := 2000, t1_ns := 5008, meta_word := 4539628424389459968 }
    before := {
      bytes_emitted := 4000, packets_emitted := 4, next_departure_ns := 5808, next_status := 1,
      mtu_bytes := 1000, total_bytes := 6000, next_psn := 4000, snd_una := 2000,
      rto_ns := 100000, min_rto_ns := 100000, rto_deadline_ns := 105808,
      base_target_ns := 50000, hop_ns := 1000, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 293948, ncwnd_q16 := 131072,
      fabric_marker_ns := 2400, nic_marker_ns := 3408, inter_packet_gap_ns := 0, last_send_ns := 5808,
      min_cwnd_q16 := 32768, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 8, ncwnd_direction := 1,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
    after := {
      bytes_emitted := 4000, packets_emitted := 4, next_departure_ns := 8416, next_status := 1,
      mtu_bytes := 1000, total_bytes := 6000, next_psn := 3000, snd_una := 2000,
      rto_ns := 100000, min_rto_ns := 100000, rto_deadline_ns := 108416,
      base_target_ns := 50000, hop_ns := 1000, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 293948, ncwnd_q16 := 65536,
      fabric_marker_ns := 5008, nic_marker_ns := 8416, inter_packet_gap_ns := 0, last_send_ns := 8416,
      min_cwnd_q16 := 32768, max_cwnd_packets := 16,
      ai_q16 := 65536, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 8, ncwnd_direction := 1,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
  }
  rx_drain := {
    now_ns := 11200
    stop_ns := 5000000
    before := {
      total_bytes := 6000, mtu_bytes := 1000, expected_psn := 2000,
      ack_every_packets := 1, packets_since_ack := 0, ack_size_bytes := 64,
      nack_interval_ns := 500000, last_nack := none, duplicate_ack := true,
      rx_packets := 2, rx_bytes := 2000, rx_service_bps := 1000000000, ema_q16 := 65536,
      used_packets := 2, used_bytes := 2000, ema_packets_q16 := 131072,
      ema_bytes_q16 := 131072000, last_finish_ns := 19200, drain_armed := true,
      ring := [⟨11200, 1000⟩, ⟨19200, 1000⟩]
    }
    after := {
      total_bytes := 6000, mtu_bytes := 1000, expected_psn := 2000,
      ack_every_packets := 1, packets_since_ack := 0, ack_size_bytes := 64,
      nack_interval_ns := 500000, last_nack := none, duplicate_ack := true,
      rx_packets := 2, rx_bytes := 2000, rx_service_bps := 1000000000, ema_q16 := 65536,
      used_packets := 1, used_bytes := 1000, ema_packets_q16 := 65536,
      ema_bytes_q16 := 65536000, last_finish_ns := 19200, drain_armed := true,
      ring := [⟨19200, 1000⟩]
    }
  }
  frac_ack := {
    now_ns := 3408
    stop_ns := 5000000
    kind := 0
    pace_count := 0
    rec_fcwnd_after_q16 := 16384
    rec_ncwnd_after_q16 := 36045
    rec_smoothed_rtt_ns := 3408
    rec_smoothed_delay_ns := 3408
    rec_inter_packet_gap_ns := 13632
    header := { acknowledgment := 1000, t1_ns := 0, meta_word := 2449958197289549824 }
    before := {
      bytes_emitted := 1000, packets_emitted := 1, next_departure_ns := 0, next_status := 1,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 1000, snd_una := 0,
      rto_ns := 100000, min_rto_ns := 100000, rto_deadline_ns := 100000,
      base_target_ns := 100, hop_ns := 0, flow_scale_ns := 0,
      smoothed_rtt_ns := 0, smoothed_delay_ns := 0,
      fcwnd_q16 := 32768, ncwnd_q16 := 32768,
      fabric_marker_ns := 0, nic_marker_ns := 0, inter_packet_gap_ns := 0, last_send_ns := 0,
      min_cwnd_q16 := 16384, max_cwnd_packets := 4,
      ai_q16 := 3277, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := false, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
    after := {
      bytes_emitted := 1000, packets_emitted := 1, next_departure_ns := 13632, next_status := 0,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 1000, snd_una := 1000,
      rto_ns := 100000, min_rto_ns := 100000, rto_deadline_ns := 0,
      base_target_ns := 100, hop_ns := 0, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 16384, ncwnd_q16 := 36045,
      fabric_marker_ns := 3408, nic_marker_ns := 3408, inter_packet_gap_ns := 13632, last_send_ns := 0,
      min_cwnd_q16 := 16384, max_cwnd_packets := 4,
      ai_q16 := 3277, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := true, pause_parked := false
    }
  }
  frac_pace := {
    now_ns := 13632
    stop_ns := 5000000
    before := {
      bytes_emitted := 1000, packets_emitted := 1, next_departure_ns := 13632, next_status := 0,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 1000, snd_una := 1000,
      rto_ns := 100000, min_rto_ns := 100000, rto_deadline_ns := 0,
      base_target_ns := 100, hop_ns := 0, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 16384, ncwnd_q16 := 36045,
      fabric_marker_ns := 3408, nic_marker_ns := 3408, inter_packet_gap_ns := 13632, last_send_ns := 0,
      min_cwnd_q16 := 16384, max_cwnd_packets := 4,
      ai_q16 := 3277, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := true, pause_parked := false
    }
    after := {
      bytes_emitted := 2000, packets_emitted := 2, next_departure_ns := 13632, next_status := 1,
      mtu_bytes := 1000, total_bytes := 4000, next_psn := 2000, snd_una := 1000,
      rto_ns := 100000, min_rto_ns := 100000, rto_deadline_ns := 113632,
      base_target_ns := 100, hop_ns := 0, flow_scale_ns := 0,
      smoothed_rtt_ns := 3408, smoothed_delay_ns := 3408,
      fcwnd_q16 := 16384, ncwnd_q16 := 36045,
      fabric_marker_ns := 3408, nic_marker_ns := 3408, inter_packet_gap_ns := 13632, last_send_ns := 13632,
      min_cwnd_q16 := 16384, max_cwnd_packets := 4,
      ai_q16 := 3277, beta_q16 := 52429, max_cut_q16 := 32768, ema_q16 := 65536,
      retransmit_count := 0, forward_hops := 4, rx_target := 31, ncwnd_direction := 0,
      has_sample := true, has_sent := true, in_retransmit := false,
      pacer_armed := false, pause_parked := false
    }
    emitted_psn := 1000
    emitted_size := 1000
    emitted_retx := false
  }
  scale_table := {
    w_min := 16384
    w_max := 1048576
    flow_scale_ns := 1000
    entries := List.replicate 58 1000 ++ (interiorEntries ++ List.replicate 49 0)
  }

/-- Helper: `zeroScaleTable` matches any sender with `flow_scale_ns = 0`. -/
private theorem zeroScaleTable_matches (s : image.SwiftGenerator) (h0 : s.flow_scale_ns.val = 0) :
    ScaleTableMatches s zeroScaleTable := by
  intro b hb
  unfold zeroScaleTable SwiftSpec.scaleTableEntry SwiftSpec.flowScaleExact
  simp only [h0, true_or, ↓reduceIte]
  have hrep : (Aeneas.Std.Array.repeat 130#usize 0#u64).val = List.replicate 130 0#u64 := by
    simp [Aeneas.Std.Array.repeat]
  have hlt : b < 130 := hb
  rw [hrep, List.getElem?_eq_getElem (by simpa using hlt), Option.getD_some, List.getElem_replicate]
  rfl

/-- Exact integer square-root characterization avoiding kernel `Nat.sqrt` reduction. -/
private theorem sqrtScale_eq {w r : Nat}
    (h1 : r * r ≤ w * 2 ^ 32) (h2 : w * 2 ^ 32 < (r + 1) * (r + 1)) :
    SwiftSpec.sqrtScale w = r :=
  Nat.eq_of_le_of_lt_succ (Nat.le_sqrt.mpr h1) (Nat.sqrt_lt.mpr h2)

private theorem scaleTableEntry_interior (b w r val : Nat)
    (hbw : SwiftSpec.binWindow b 16384 1048576 = w)
    (hlo : ¬ w ≤ 16384) (hhi : ¬ 1048576 ≤ w)
    (h1 : r * r ≤ w * 2 ^ 32) (h2 : w * 2 ^ 32 < (r + 1) * (r + 1))
    (hv : (1000 * 8388608 * (67108864 - r)) / (r * (67108864 - 8388608)) = val) :
    SwiftSpec.scaleTableEntry b 16384 1048576 1000 = val := by
  have hsMin : SwiftSpec.sqrtScale 16384 = 8388608 := sqrtScale_eq (by decide) (by decide)
  have hsMax : SwiftSpec.sqrtScale 1048576 = 67108864 := sqrtScale_eq (by decide) (by decide)
  have hsW : SwiftSpec.sqrtScale w = r := sqrtScale_eq h1 h2
  unfold SwiftSpec.scaleTableEntry SwiftSpec.flowScaleExact
  rw [hbw]
  have hrpos : r ≠ 0 := by intro h; subst h; simp at h2; omega
  have hrlt : r < 67108864 := by
    by_contra hge
    have hsq : 67108864 * 67108864 ≤ r * r :=
      Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
    have hmax : 1048576 * 2 ^ 32 = 67108864 * 67108864 := by decide
    have hlt : w * 2 ^ 32 < 1048576 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
    omega
  have hc1 : ¬ (1000 = 0 ∨ 1048576 ≤ w) := by omega
  have hc2 : ¬ (67108864 ≤ 8388608 ∨ r = 0 ∨ 67108864 ≤ r) := by omega
  simp only [hc1, hlo, hsMin, hsMax, hsW, hc2, ↓reduceIte, hv]

private theorem scaleTableEntry_lo {b : Nat} (hle : SwiftSpec.binWindow b 16384 1048576 ≤ 16384) :
    SwiftSpec.scaleTableEntry b 16384 1048576 1000 = 1000 := by
  unfold SwiftSpec.scaleTableEntry SwiftSpec.flowScaleExact
  have hhi : ¬ (1000 = 0 ∨ 1048576 ≤ SwiftSpec.binWindow b 16384 1048576) := by omega
  simp only [hhi, hle, ↓reduceIte]

private theorem scaleTableEntry_hi {b : Nat} (hge : 1048576 ≤ SwiftSpec.binWindow b 16384 1048576) :
    SwiftSpec.scaleTableEntry b 16384 1048576 1000 = 0 := by
  unfold SwiftSpec.scaleTableEntry SwiftSpec.flowScaleExact
  simp only [hge, or_true, ↓reduceIte]

private theorem captured_entries_decomp :
    captured.scale_table.entries =
      List.replicate 58 1000 ++ (interiorEntries ++ List.replicate 49 0) := rfl

private theorem captured_scale_table_entry (b : Nat) (hb : b < 130) :
    SwiftSpec.scaleTableEntry b 16384 1048576 1000 = captured.scale_table.entries[b]?.getD 0 := by
  by_cases hlt58 : b < 58
  · have hbw : SwiftSpec.binWindow b 16384 1048576 ≤ 16384 := by
      unfold SwiftSpec.binWindow
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hnot : ¬ (b + 1 ≥ SwiftSpec.scaleTableLen) := by simp [SwiftSpec.scaleTableLen]; omega
        simp only [hb0, hnot, ↓reduceIte, SwiftSpec.clampNat]
        unfold SwiftSpec.interiorRep
        have he_le : (b - 1) / 4 ≤ 14 := by omega
        by_cases he0 : (b - 1) / 4 = 0
        · simp [he0]
        · by_cases he1 : (b - 1) / 4 = 1
          · simp [he1]; omega
          · simp only [he0, he1, ↓reduceIte]
            by_cases he14 : (b - 1) / 4 = 14
            · have hq0 : (b - 1) % 4 = 0 := by omega
              simp [he14, hq0]
            · have he_lt : (b - 1) / 4 - 2 ≤ 11 := by omega
              have hpow : 2 ^ ((b - 1) / 4 - 2) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) he_lt
              have hq_le : (b - 1) % 4 ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
              have hprod : (4 + (b - 1) % 4) * 2 ^ ((b - 1) / 4 - 2) ≤ 7 * 2 ^ 11 :=
                Nat.mul_le_mul (by omega) hpow
              omega
    have hval : captured.scale_table.entries[b]?.getD 0 = 1000 := by
      rw [captured_entries_decomp, List.getElem?_append_left (by simp only [List.length_replicate]; omega),
        List.getElem?_replicate]
      simp [hlt58]
    rw [scaleTableEntry_lo hbw, hval]
  · by_cases hge81 : 81 ≤ b
    · have hbw : 1048576 ≤ SwiftSpec.binWindow b 16384 1048576 := by
        unfold SwiftSpec.binWindow
        have hb0 : b ≠ 0 := by omega
        by_cases h129 : b + 1 ≥ SwiftSpec.scaleTableLen
        · simp [hb0, h129]
        · simp only [hb0, h129, ↓reduceIte, SwiftSpec.clampNat]
          unfold SwiftSpec.interiorRep
          have he_ge : 20 ≤ (b - 1) / 4 := by omega
          have he0 : (b - 1) / 4 ≠ 0 := by omega
          have he1 : (b - 1) / 4 ≠ 1 := by omega
          simp only [he0, he1, ↓reduceIte]
          have hpow : 2 ^ 18 ≤ 2 ^ ((b - 1) / 4 - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have hprod : 4 * 2 ^ 18 ≤ (4 + (b - 1) % 4) * 2 ^ ((b - 1) / 4 - 2) :=
            Nat.mul_le_mul (by omega) hpow
          omega
      have hval : captured.scale_table.entries[b]?.getD 0 = 0 := by
        rw [captured_entries_decomp, List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
        simp only [List.length_replicate]
        rw [List.getElem?_append_right (by simp only [interiorEntries, List.length_cons, List.length_nil]; omega)]
        simp only [interiorEntries, List.length_cons, List.length_nil, List.getElem?_replicate]
        simp [show b - 58 - 23 < 49 by omega]
      rw [scaleTableEntry_hi hbw, hval]
    · have hint : captured.scale_table.entries[b]?.getD 0 = interiorEntries[b - 58]?.getD 0 := by
        rw [captured_entries_decomp, List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
        simp only [List.length_replicate]
        rw [List.getElem?_append_left (by simp only [interiorEntries, List.length_cons, List.length_nil]; omega)]
      rw [hint]
      have hb_cases :
          b = 58 ∨ b = 59 ∨ b = 60 ∨ b = 61 ∨ b = 62 ∨ b = 63 ∨ b = 64 ∨ b = 65 ∨
          b = 66 ∨ b = 67 ∨ b = 68 ∨ b = 69 ∨ b = 70 ∨ b = 71 ∨ b = 72 ∨ b = 73 ∨
          b = 74 ∨ b = 75 ∨ b = 76 ∨ b = 77 ∨ b = 78 ∨ b = 79 ∨ b = 80 := by omega
      rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact scaleTableEntry_interior 58 20480 9378748 879 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 59 24576 10273904 790 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 60 28672 11097085 721 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 61 32768 11863283 665 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 62 40960 13263553 579 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 63 49152 14529495 516 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 64 57344 15693648 468 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 65 65536 16777216 428 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 66 81920 18757497 368 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 67 98304 20547809 323 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 68 114688 22194170 289 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 69 131072 23726566 261 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 70 163840 26527107 218 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 71 196608 29058990 187 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 72 229376 31387297 162 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 73 262144 33554432 142 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 74 327680 37514995 112 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 75 393216 41095618 90 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 76 458752 44388341 73 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 77 524288 47453132 59 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 78 655360 53054215 37 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 79 786432 58117981 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact scaleTableEntry_interior 80 917504 62774594 9 rfl (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem captured_scale_table_len : captured.scale_table.entries.length = 130 := by
  simp [captured_entries_decomp, interiorEntries]

private theorem captured_scale_table_eq :
    captured.scale_table.entries =
      SwiftSpec.buildScaleTable captured.scale_table.w_min captured.scale_table.w_max
        captured.scale_table.flow_scale_ns := by
  apply List.ext_getElem
  · simp [captured_scale_table_len, SwiftSpec.buildScaleTable, SwiftSpec.scaleTableLen]
  · intro i h1 h2
    have hi : i < 130 := by rw [← captured_scale_table_len]; exact h1
    have h := captured_scale_table_entry i hi
    rw [List.getElem?_eq_getElem h1, Option.getD_some] at h
    simpa [captured, SwiftSpec.buildScaleTable, hi] using h.symm

/-- Predicate that a captured live run realizes all ten Swift witness checks under both
    `SwiftSpec` and the extracted Rust functions. -/
structure Realized (c : Capture) : Prop where
  run : c = captured
  -- 1. Exact target tie (`smoothed_delay == target` increases `fcwnd`).
  tie_spec : checkAckStep c.tie_ack = true
  tie_increases : c.tie_ack.rec_fcwnd_after_q16 > c.tie_ack.before.fcwnd_q16
  tie_rust :
    let s := toRustSender c.tie_ack.before
    ∃ out s' nt' st',
      swift.on_feedback s (u64 c.tie_ack.before.bytes_emitted)
        (u64 c.tie_ack.before.next_departure_ns)
        (rustStatusFromNat c.tie_ack.before.next_status)
        zeroScaleTable (rustFeedbackKindFromNat c.tie_ack.kind)
        (toRustAckHeader c.tie_ack.header)
        (u64 c.tie_ack.stop_ns) (u64 c.tie_ack.now_ns) =
      ok (.Ok out, s', nt', st') ∧
      s'.fcwnd_q16.val = c.tie_ack.rec_fcwnd_after_q16
  -- 2. Target + 1 ns (`smoothed_delay == target + 1` decreases `fcwnd`).
  over_spec : checkAckStep c.over_ack = true
  over_decreases : c.over_ack.rec_fcwnd_after_q16 < c.over_ack.before.fcwnd_q16
  over_rust :
    let s := toRustSender c.over_ack.before
    ∃ out s' nt' st',
      swift.on_feedback s (u64 c.over_ack.before.bytes_emitted)
        (u64 c.over_ack.before.next_departure_ns)
        (rustStatusFromNat c.over_ack.before.next_status)
        zeroScaleTable (rustFeedbackKindFromNat c.over_ack.kind)
        (toRustAckHeader c.over_ack.header)
        (u64 c.over_ack.stop_ns) (u64 c.over_ack.now_ns) =
      ok (.Ok out, s', nt', st') ∧
      s'.fcwnd_q16.val = c.over_ack.rec_fcwnd_after_q16
  -- 3 & 4. Two high-delay ACKs within one RTT: first cuts `fcwnd`, second is blocked by RTT guard.
  guard1_spec : checkAckStep c.rtt_guard_ack1 = true
  guard1_cuts : c.rtt_guard_ack1.rec_fcwnd_after_q16 < c.rtt_guard_ack1.before.fcwnd_q16
  guard2_spec : checkAckStep c.rtt_guard_ack2 = true
  guard2_within_rtt :
    SwiftSpec.hasRttElapsed c.rtt_guard_ack2.before.fabric_marker_ns c.rtt_guard_ack2.now_ns
      c.rtt_guard_ack2.rec_smoothed_rtt_ns = false
  guard2_holds : c.rtt_guard_ack2.rec_fcwnd_after_q16 = c.rtt_guard_ack2.before.fcwnd_q16
  guard2_rust :
    let s := toRustSender c.rtt_guard_ack2.before
    ∃ out s' nt' st',
      swift.on_feedback s (u64 c.rtt_guard_ack2.before.bytes_emitted)
        (u64 c.rtt_guard_ack2.before.next_departure_ns)
        (rustStatusFromNat c.rtt_guard_ack2.before.next_status)
        zeroScaleTable (rustFeedbackKindFromNat c.rtt_guard_ack2.kind)
        (toRustAckHeader c.rtt_guard_ack2.header)
        (u64 c.rtt_guard_ack2.stop_ns) (u64 c.rtt_guard_ack2.now_ns) =
      ok (.Ok out, s', nt', st') ∧
      s'.fcwnd_q16.val = c.rtt_guard_ack2.before.fcwnd_q16
  -- 5. Receiver pool exhaustion emits `SwiftResourceNack` without advancing `expected_psn`.
  rx_exhaust_spec :
    let cfg := toReceiverConfig c.rx_exhaust_data.before
    let st0 := toReceiverState c.rx_exhaust_data.before
    let st1 := toReceiverState c.rx_exhaust_data.after
    SwiftSpec.validReceiverConfig cfg = true ∧
    SwiftSpec.validReceiverState cfg st0 c.rx_exhaust_data.stop_ns = true ∧
    SwiftSpec.validReceiverState cfg st1 c.rx_exhaust_data.stop_ns = true ∧
    ∃ sr fb,
      SwiftSpec.onData cfg st0 c.rx_exhaust_data.stop_ns c.rx_exhaust_data.now_ns
        c.rx_exhaust_data.size_bytes (toDataHeader c.rx_exhaust_data.header) = .ok sr ∧
      sr.state = st1 ∧ sr.action = .resourceNack ∧ sr.advanceBytes = 0 ∧
      sr.feedback = some fb ∧
      SwiftSpec.stampFeedbackDeparture fb c.rx_exhaust_data.now_ns =
        .ok (toFeedbackHeader 2 c.rx_exhaust_data.feedback_header)
  rx_exhaust_rust :
    let r := toRustReceiver c.rx_exhaust_data.before
    ∃ out r',
      swift.on_data r (u64 c.rx_exhaust_data.stop_ns)
        (u64 c.rx_exhaust_data.now_ns)
        (u64 c.rx_exhaust_data.size_bytes)
        (toRustDataHeader c.rx_exhaust_data.header) = ok (.Ok out, r') ∧
      out.action = .ResourceNack ∧ out.advance_bytes = 0#u64
  -- 6. Sender receiving `SwiftResourceNack` cuts `ncwnd`.
  rx_rnack_spec : checkAckStep c.rx_exhaust_rnack = true
  rx_rnack_cuts_ncwnd : c.rx_exhaust_rnack.rec_ncwnd_after_q16 < c.rx_exhaust_rnack.before.ncwnd_q16
  -- 7. Receiver `on_drain` releases head reservation and updates pool counters.
  rx_drain_spec :
    let cfg := toReceiverConfig c.rx_drain.before
    let st0 := toReceiverState c.rx_drain.before
    let st1 := toReceiverState c.rx_drain.after
    SwiftSpec.validReceiverConfig cfg = true ∧
    SwiftSpec.validReceiverState cfg st0 c.rx_drain.stop_ns = true ∧
    SwiftSpec.validReceiverState cfg st1 c.rx_drain.stop_ns = true ∧
    ∃ sr, SwiftSpec.onDrain cfg st0 c.rx_drain.stop_ns c.rx_drain.now_ns = .ok sr ∧
      sr.state = st1 ∧ sr.nextDrainTimerNs = some 19200
  rx_drain_rust :
    let r := toRustReceiver c.rx_drain.before
    ∃ timer r',
      swift.on_drain r (u64 c.rx_drain.stop_ns)
        (u64 c.rx_drain.now_ns) = ok (.Ok timer, r') ∧
      r'.used_packets.val = c.rx_drain.after.used_packets ∧
      timer.map (·.val) = some 19200
  -- 8 & 9. Sub-unity window computes `inter_packet_gap_ns > rtt` and `on_pace` enforces spacing.
  frac_ack_spec : checkAckStep c.frac_ack = true
  frac_ack_sub_unity : c.frac_ack.rec_fcwnd_after_q16 < SwiftSpec.Q16 ∧
    c.frac_ack.rec_inter_packet_gap_ns > c.frac_ack.rec_smoothed_rtt_ns
  frac_pace_spec :
    let cfg := toSenderConfig c.frac_pace.before
    let st0 := toSenderState c.frac_pace.before
    let st1 := toSenderState c.frac_pace.after
    SwiftSpec.validSenderConfig cfg c.frac_pace.stop_ns = true ∧
    SwiftSpec.validSenderState cfg st0 c.frac_pace.stop_ns = true ∧
    SwiftSpec.validSenderState cfg st1 c.frac_pace.stop_ns = true ∧
    ∃ sr, SwiftSpec.onPace cfg st0 c.frac_pace.stop_ns c.frac_pace.now_ns false = .ok sr ∧
      sr.state = st1 ∧
      sr.emitted = some ⟨c.frac_pace.emitted_psn, c.frac_pace.emitted_size, c.frac_pace.emitted_retx⟩
  frac_pace_rust :
    let s := toRustSender c.frac_pace.before
    ∃ out s' be' pe' nt' st',
      swift.on_pace s (u64 c.frac_pace.before.bytes_emitted)
        (u64 c.frac_pace.before.packets_emitted)
        (u64 c.frac_pace.before.next_departure_ns)
        (rustStatusFromNat c.frac_pace.before.next_status)
        (u64 c.frac_pace.stop_ns) (u64 c.frac_pace.now_ns) false =
      ok (.Ok out, s', be', pe', nt', st') ∧
      be'.val = c.frac_pace.after.bytes_emitted ∧
      s'.last_send_ns.val = c.frac_pace.now_ns
  -- 10. 130-entry config-time `build_scale_table` matches both `SwiftSpec` and extracted Rust.
  scale_table_spec :
    c.scale_table.entries.length = SwiftSpec.scaleTableLen ∧
    c.scale_table.entries =
      SwiftSpec.buildScaleTable c.scale_table.w_min c.scale_table.w_max c.scale_table.flow_scale_ns ∧
    c.scale_table.entries[0]? = some c.scale_table.flow_scale_ns ∧
    c.scale_table.entries[129]? = some 0
  scale_table_rust :
    ∃ tbl, swift.build_scale_table (u64 c.scale_table.w_min)
        (u64 c.scale_table.w_max)
        (u64 c.scale_table.flow_scale_ns) = ok tbl ∧
      ∀ b < SwiftSpec.scaleTableLen,
        (tbl.entries.val[b]?.getD 0#u64).val = c.scale_table.entries[b]?.getD 0

private theorem rust_feedback_check (step : AckStepRow)
    (hinv : SenderInv (toRustSender step.before))
    (hfs0 : (toRustSender step.before).flow_scale_ns.val = 0)
    (hbe : (u64 step.before.bytes_emitted).val ≤ (toRustSender step.before).total_bytes.val)
    (hmeta : ackMetaValidNat (toRustAckHeader step.header).meta.val = true)
    (hspec : ∃ sr,
      SwiftSpec.onFeedback (senderConfigOf (toRustSender step.before))
        (senderStateOf (toRustSender step.before)
          (u64 step.before.bytes_emitted)
          (u64 step.before.packets_emitted)
          (u64 step.before.next_departure_ns)
          (rustStatusFromNat step.before.next_status))
        (u64 step.stop_ns).val
        (u64 step.now_ns).val
        (feedbackHeaderOf (rustFeedbackKindFromNat step.kind) (toRustAckHeader step.header)) = .ok sr ∧
      sr.state.fcwndQ16 = step.rec_fcwnd_after_q16) :
    let s := toRustSender step.before
    ∃ out s' nt' st',
      swift.on_feedback s (u64 step.before.bytes_emitted)
        (u64 step.before.next_departure_ns)
        (rustStatusFromNat step.before.next_status)
        zeroScaleTable (rustFeedbackKindFromNat step.kind)
        (toRustAckHeader step.header)
        (u64 step.stop_ns) (u64 step.now_ns) =
      ok (.Ok out, s', nt', st') ∧
      s'.fcwnd_q16.val = step.rec_fcwnd_after_q16 := by
  dsimp only
  have href := on_feedback_refines (toRustSender step.before)
    (u64 step.before.bytes_emitted)
    (u64 step.before.packets_emitted)
    (u64 step.before.next_departure_ns)
    (rustStatusFromNat step.before.next_status)
    zeroScaleTable (rustFeedbackKindFromNat step.kind) (toRustAckHeader step.header)
    (u64 step.stop_ns) (u64 step.now_ns)
    hinv (zeroScaleTable_matches _ hfs0) hbe
  simp only [hmeta, ↓reduceIte] at href
  obtain ⟨res, s', nt', st', hrun, hmatch⟩ := href
  obtain ⟨sr, hsr, hfc⟩ := hspec
  rw [hsr] at hmatch
  cases res with
  | Err e => cases hmatch
  | Ok out =>
    refine ⟨out, s', nt', st', hrun, ?_⟩
    have := congrArg SwiftSpec.SenderState.fcwndQ16 hmatch.2.1
    simpa [senderStateOf, hfc] using this

private theorem listN_fromList_toList {α : Type} : ∀ l : List α,
    (Aeneas.Data.ListN.ListN.fromList l).toList = l
  | [] => rfl
  | a :: rest => by simp [Aeneas.Data.ListN.ListN.fromList, Aeneas.Data.ListN.ListN.toList,
      listN_fromList_toList rest]

private theorem slice_from_val {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l := by
  simp [Slice.from, Slice.val, listN_fromList_toList]

private theorem vec_mk_val {α : Type} (s : Slice α) : (alloc.vec.Vec.mk s).val = s.val := rfl

private theorem senderInv_of_row (r : SenderRow)
    (h1 : 0 < r.mtu_bytes % 2 ^ 64)
    (h2 : 1 ≤ r.max_cwnd_packets % 2 ^ 64)
    (h3 : r.max_cwnd_packets % 2 ^ 64 ≤ SwiftSpec.maxCwndPacketsBound)
    (h4 : 1 ≤ r.min_cwnd_q16 % 2 ^ 64)
    (h5 : r.min_cwnd_q16 % 2 ^ 64 ≤ (r.max_cwnd_packets % 2 ^ 64) * SwiftSpec.Q16)
    (h6 : r.min_cwnd_q16 % 2 ^ 64 ≤ r.fcwnd_q16 % 2 ^ 64)
    (h7 : r.fcwnd_q16 % 2 ^ 64 ≤ (r.max_cwnd_packets % 2 ^ 64) * SwiftSpec.Q16)
    (h8 : r.min_cwnd_q16 % 2 ^ 64 ≤ r.ncwnd_q16 % 2 ^ 64)
    (h9 : r.ncwnd_q16 % 2 ^ 64 ≤ (r.max_cwnd_packets % 2 ^ 64) * SwiftSpec.Q16)
    (h10 : r.beta_q16 % 2 ^ 32 ≤ SwiftSpec.Q16)
    (h11 : r.max_cut_q16 % 2 ^ 32 < SwiftSpec.Q16)
    (h12 : r.ema_q16 % 2 ^ 32 ≤ SwiftSpec.Q16)
    (h13 : 1 ≤ r.rx_target % 2 ^ 8)
    (h14 : r.base_target_ns % 2 ^ 64 + (r.hop_ns % 2 ^ 64) * (r.forward_hops % 2 ^ 32) +
           r.flow_scale_ns % 2 ^ 64 ≤ SwiftSpec.maxU64)
    (h15 : r.ncwnd_direction % 2 ^ 8 ≤ 1)
    (h16 : r.snd_una % 2 ^ 64 ≤ r.next_psn % 2 ^ 64)
    (h17 : r.next_psn % 2 ^ 64 ≤ r.total_bytes % 2 ^ 64) :
    SenderInv (toRustSender r) :=
  { mtu_pos := by simpa [toRustSender] using h1
    max_cwnd_pos := by simpa [toRustSender] using h2
    max_cwnd_bound := by simpa [toRustSender] using h3
    min_cwnd_pos := by simpa [toRustSender] using h4
    min_le_max := by simpa [toRustSender] using h5
    fcwnd_lo := by simpa [toRustSender] using h6
    fcwnd_hi := by simpa [toRustSender] using h7
    ncwnd_lo := by simpa [toRustSender] using h8
    ncwnd_hi := by simpa [toRustSender] using h9
    beta_le := by simpa [toRustSender] using h10
    max_cut_lt := by simpa [toRustSender] using h11
    ema_le := by simpa [toRustSender] using h12
    rx_target_pos := by simpa [toRustSender] using h13
    target_sum := by simpa [toRustSender] using h14
    dir_valid := by simpa [toRustSender] using h15
    una_le_next := by simpa [toRustSender] using h16
    next_le_total := by simpa [toRustSender] using h17 }

private theorem ringInv_of_row (r : ReceiverRow)
    (hrx_bound : r.rx_packets ≤ SwiftSpec.maxRxPacketsBound)
    (hlen_le : r.ring.length ≤ r.rx_packets)
    (hpos : 0 < r.rx_packets)
    (hused_eq : r.ring.length % 2 ^ 32 = r.used_packets % 2 ^ 64)
    (hbytes : r.used_bytes % 2 ^ 64 ≤ r.rx_bytes % 2 ^ 64)
    (hema : r.ema_q16 % 2 ^ 32 ≤ SwiftSpec.Q16)
    (hemap : r.ema_packets_q16 % 2 ^ 64 ≤ (r.rx_packets % 2 ^ 64) * SwiftSpec.Q16)
    (hemab : r.ema_bytes_q16 % 2 ^ 128 ≤ (r.rx_bytes % 2 ^ 64) * SwiftSpec.Q16)
    (haep : 0 < r.ack_every_packets % 2 ^ 64)
    (hpsa : r.packets_since_ack % 2 ^ 64 < r.ack_every_packets % 2 ^ 64)
    (hsrv : 0 < r.rx_service_bps % 2 ^ 64) :
    RingInv (toRustReceiver r) := by
  have hcap_len : (toRustReceiver r).ring.val.length = r.rx_packets := by
    simp only [toRustReceiver, vec_mk_val, slice_from_val, List.length_take, List.length_append,
      List.length_map, List.length_replicate]
    omega
  have hrx_mod : r.rx_packets % 2 ^ 64 = r.rx_packets :=
    Nat.mod_eq_of_lt (by simp only [SwiftSpec.maxRxPacketsBound] at hrx_bound; omega)
  have hlen_mod : r.ring.length % 2 ^ 32 = r.ring.length :=
    Nat.mod_eq_of_lt (by simp only [SwiftSpec.maxRxPacketsBound] at hrx_bound; omega)
  exact
    { cap_eq := by rw [hcap_len]; simp only [toRustReceiver, u64_val]; exact hrx_mod.symm
      cap_pos := by rw [hcap_len]; exact hpos
      cap_bound := by simp only [toRustReceiver, u64_val]; rw [hrx_mod]; exact hrx_bound
      head_lt := by rw [hcap_len]; simp [toRustReceiver]; exact hpos
      len_le := by rw [hcap_len]; simp only [toRustReceiver, u32_val]; rw [hlen_mod]; exact hlen_le
      len_eq_used := by simpa [toRustReceiver] using hused_eq
      used_bytes_le := by simpa [toRustReceiver] using hbytes
      ema_le := by simpa [toRustReceiver] using hema
      ema_pkts_le := by simpa [toRustReceiver] using hemap
      ema_bytes_le := by simpa [toRustReceiver] using hemab
      ack_every_pos := by simpa [toRustReceiver] using haep
      packets_since_ack_lt := by simpa [toRustReceiver] using hpsa
      rx_service_pos := by simpa [toRustReceiver] using hsrv }

private theorem fabricDelayTarget_zero (b h f w wMin wMax : Nat) :
    SwiftSpec.fabricDelayTarget b h f 0 w wMin wMax = b + h * f := by
  simp [SwiftSpec.fabricDelayTarget, SwiftSpec.flowScaleDelay_zero]

private theorem onFeedback_of_checkAckStep (step : AckStepRow) (hc : checkAckStep step = true) :
    ∃ sr, SwiftSpec.onFeedback (toSenderConfig step.before) (toSenderState step.before)
      step.stop_ns step.now_ns (toFeedbackHeader step.kind step.header) = .ok sr ∧
      sr.state.fcwndQ16 = step.rec_fcwnd_after_q16 := by
  unfold checkAckStep at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hmatch⟩ := hc
  cases hfb : SwiftSpec.onFeedback (toSenderConfig step.before) (toSenderState step.before)
      step.stop_ns step.now_ns (toFeedbackHeader step.kind step.header) with
  | error e => rw [hfb] at hmatch; cases hmatch
  | ok sr =>
    rw [hfb] at hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    exact ⟨sr, rfl, hmatch.1.1.1.1.1⟩

private theorem tie_ack_ok : checkAckStep captured.tie_ack = true := by
  unfold checkAckStep SwiftSpec.onFeedback SwiftSpec.computeFabricWindow
  simp only [toSenderConfig, toSenderState, toFeedbackHeader, captured, fabricDelayTarget_zero]
  decide

/-- The premises of `nack_cuts_window` hold together: the sender of the first row receives a NACK in place of its ACK. The
rule for each ACK alone gives 163840, the window after the cut is 81920. -/
theorem nack_applies :
    let c := toSenderConfig captured.tie_ack.before
    let s := toSenderState captured.tie_ack.before
    let h := toFeedbackHeader 1 captured.tie_ack.header
    c.minCwndQ16 ≤ c.maxCwndQ16 ∧ h.kind = .nack ∧ s.sndUna ≤ h.acknowledgment ∧ h.acknowledgment < c.totalBytes ∧
      SwiftSpec.hasRttElapsed s.fabricMarkerNs 3408 (3408 - h.t1Ns) = true ∧ s.fcwndQ16 = 131072 ∧
      ∃ r, SwiftSpec.onFeedback c s 1000000 3408 h = .ok r ∧ r.state.fcwndQ16 = 81920 ∧ r.state.fabricMarkerNs = 3408 := by
  unfold SwiftSpec.onFeedback SwiftSpec.computeFabricWindow
  simp only [toSenderConfig, toSenderState, toFeedbackHeader, captured, fabricDelayTarget_zero]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, _, rfl, by decide, by decide⟩

private theorem over_ack_ok : checkAckStep captured.over_ack = true := by
  unfold checkAckStep SwiftSpec.onFeedback SwiftSpec.computeFabricWindow
  simp only [toSenderConfig, toSenderState, toFeedbackHeader, captured, fabricDelayTarget_zero]
  decide

private theorem guard2_ack_ok : checkAckStep captured.rtt_guard_ack2 = true := by
  unfold checkAckStep SwiftSpec.onFeedback SwiftSpec.computeFabricWindow
  simp only [toSenderConfig, toSenderState, toFeedbackHeader, captured, fabricDelayTarget_zero]
  decide

theorem applies : Realized captured where
  run := rfl
  tie_spec := tie_ack_ok
  tie_increases := by decide
  tie_rust := by
    apply rust_feedback_check captured.tie_ack
    · exact senderInv_of_row _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · simp [toRustSender, captured]
    · simp [toRustSender, captured]
    · simp only [toRustAckHeader, captured]; decide
    · have h := onFeedback_of_checkAckStep captured.tie_ack tie_ack_ok
      simpa [senderConfigOf, senderStateOf, toRustSender, toRustAckHeader,
        feedbackHeaderOf, feedbackKindOf, nicDirOf, statusOf, rustStatusFromNat,
        rustFeedbackKindFromNat, toSenderConfig, toSenderState, toFeedbackHeader,
        statusFromNat, feedbackKindFromNat, nicDirFromNat, captured, u8_val, u32_val, u64_val]
        using h
  over_spec := over_ack_ok
  over_decreases := by decide
  over_rust := by
    apply rust_feedback_check captured.over_ack
    · exact senderInv_of_row _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · simp [toRustSender, captured]
    · simp [toRustSender, captured]
    · simp only [toRustAckHeader, captured]; decide
    · have h := onFeedback_of_checkAckStep captured.over_ack over_ack_ok
      simpa [senderConfigOf, senderStateOf, toRustSender, toRustAckHeader,
        feedbackHeaderOf, feedbackKindOf, nicDirOf, statusOf, rustStatusFromNat,
        rustFeedbackKindFromNat, toSenderConfig, toSenderState, toFeedbackHeader,
        statusFromNat, feedbackKindFromNat, nicDirFromNat, captured, u8_val, u32_val, u64_val]
        using h
  guard1_spec := by
    unfold checkAckStep SwiftSpec.onFeedback SwiftSpec.computeFabricWindow
    simp only [toSenderConfig, toSenderState, toFeedbackHeader, captured,
      fabricDelayTarget_zero]
    decide
  guard1_cuts := by decide
  guard2_spec := guard2_ack_ok
  guard2_within_rtt := by decide
  guard2_holds := by decide
  guard2_rust := by
    apply rust_feedback_check captured.rtt_guard_ack2
    · exact senderInv_of_row _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · simp [toRustSender, captured]
    · simp [toRustSender, captured]
    · simp only [toRustAckHeader, captured]; decide
    · have h := onFeedback_of_checkAckStep captured.rtt_guard_ack2 guard2_ack_ok
      simpa [senderConfigOf, senderStateOf, toRustSender, toRustAckHeader,
        feedbackHeaderOf, feedbackKindOf, nicDirOf, statusOf, rustStatusFromNat,
        rustFeedbackKindFromNat, toSenderConfig, toSenderState, toFeedbackHeader,
        statusFromNat, feedbackKindFromNat, nicDirFromNat, captured, u8_val, u32_val, u64_val]
        using h
  rx_exhaust_spec := ⟨by decide, by decide, by decide, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rx_exhaust_rust := by
    have hinv : RingInv (toRustReceiver captured.rx_exhaust_data.before) :=
      ringInv_of_row _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨res, r', hrun, hmatch⟩ := on_data_refines
      (toRustReceiver captured.rx_exhaust_data.before)
      (u64 captured.rx_exhaust_data.stop_ns)
      (u64 captured.rx_exhaust_data.now_ns)
      (u64 captured.rx_exhaust_data.size_bytes)
      (toRustDataHeader captured.rx_exhaust_data.header) hinv
    have hspec : ∃ sr,
        SwiftSpec.onData (receiverConfigOf (toRustReceiver captured.rx_exhaust_data.before))
          (receiverStateOf (toRustReceiver captured.rx_exhaust_data.before))
          (u64 captured.rx_exhaust_data.stop_ns).val
          (u64 captured.rx_exhaust_data.now_ns).val
          (u64 captured.rx_exhaust_data.size_bytes).val
          (dataHeaderOf (toRustDataHeader captured.rx_exhaust_data.header)) = .ok sr ∧
        sr.action = .resourceNack ∧ sr.advanceBytes = 0 := by
      simp only [receiverConfigOf, receiverStateOf, ringEntries, rxResOf, toRustReceiver,
        toRustDataHeader, dataHeaderOf, captured, u32_val, u64_val, u128_val, vec_mk_val,
        slice_from_val]
      exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨sr, hsr, hact, hadv⟩ := hspec
    rw [hsr] at hmatch
    cases res with
    | Err e => cases hmatch
    | Ok out =>
      refine ⟨out, r', hrun, ?_, ?_⟩
      · cases ha : out.action <;> simp [ha, receiverActionOf, hact] at hmatch
        rfl
      · exact UScalar.eq_of_val_eq (by rw [hmatch.2.2.1, hadv]; rfl)
  rx_rnack_spec := by
    unfold checkAckStep SwiftSpec.onFeedback SwiftSpec.computeFabricWindow
    simp only [toSenderConfig, toSenderState, toFeedbackHeader, captured,
      fabricDelayTarget_zero]
    decide
  rx_rnack_cuts_ncwnd := by decide
  rx_drain_spec := ⟨by decide, by decide, by decide, _, rfl, rfl, rfl⟩
  rx_drain_rust := by
    have hinv : RingInv (toRustReceiver captured.rx_drain.before) :=
      ringInv_of_row _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨res, r', hrun, hmatch⟩ := on_drain_refines
      (toRustReceiver captured.rx_drain.before)
      (u64 captured.rx_drain.stop_ns)
      (u64 captured.rx_drain.now_ns) hinv
    have hspec : ∃ sr,
        SwiftSpec.onDrain (receiverConfigOf (toRustReceiver captured.rx_drain.before))
          (receiverStateOf (toRustReceiver captured.rx_drain.before))
          (u64 captured.rx_drain.stop_ns).val
          (u64 captured.rx_drain.now_ns).val = .ok sr ∧
        sr.state.usedPackets = captured.rx_drain.after.used_packets ∧
        sr.nextDrainTimerNs = some 19200 := by
      simp only [receiverConfigOf, receiverStateOf, ringEntries, rxResOf, toRustReceiver,
        captured, u32_val, u64_val, u128_val, vec_mk_val, slice_from_val]
      exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨sr, hsr, hup, htm⟩ := hspec
    rw [hsr] at hmatch
    cases res with
    | Err e => cases hmatch
    | Ok timer =>
      refine ⟨timer, r', hrun, ?_, ?_⟩
      · have := congrArg SwiftSpec.ReceiverState.usedPackets hmatch.1
        simpa [receiverStateOf, hup] using this
      · rw [hmatch.2.1, htm]
  frac_ack_spec := by
    unfold checkAckStep SwiftSpec.onFeedback SwiftSpec.computeFabricWindow
    simp only [toSenderConfig, toSenderState, toFeedbackHeader, captured,
      fabricDelayTarget_zero]
    decide
  frac_ack_sub_unity := ⟨by decide, by decide⟩
  frac_pace_spec := ⟨by decide, by decide, by decide, _, rfl, rfl, rfl⟩
  frac_pace_rust := by
    have hinv : SenderInv (toRustSender captured.frac_pace.before) :=
      senderInv_of_row _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨res, s', be', pe', nt', st', hrun, hmatch⟩ := on_pace_refines
      (toRustSender captured.frac_pace.before)
      (u64 captured.frac_pace.before.bytes_emitted)
      (u64 captured.frac_pace.before.packets_emitted)
      (u64 captured.frac_pace.before.next_departure_ns)
      (rustStatusFromNat captured.frac_pace.before.next_status)
      (u64 captured.frac_pace.stop_ns)
      (u64 captured.frac_pace.now_ns) false hinv
    have hspec : ∃ sr,
        SwiftSpec.onPace (senderConfigOf (toRustSender captured.frac_pace.before))
          (senderStateOf (toRustSender captured.frac_pace.before)
            (u64 captured.frac_pace.before.bytes_emitted)
            (u64 captured.frac_pace.before.packets_emitted)
            (u64 captured.frac_pace.before.next_departure_ns)
            (rustStatusFromNat captured.frac_pace.before.next_status))
          (u64 captured.frac_pace.stop_ns).val
          (u64 captured.frac_pace.now_ns).val false = .ok sr ∧
        sr.state.bytesEmitted = captured.frac_pace.after.bytes_emitted ∧
        sr.state.lastSendNs = captured.frac_pace.now_ns := by
      simp only [senderConfigOf, senderStateOf, toRustSender, nicDirOf, statusOf,
        rustStatusFromNat, captured, u8_val, u32_val, u64_val]
      exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨sr, hsr, hbe, hls⟩ := hspec
    rw [hsr] at hmatch
    cases res with
    | Err e => cases hmatch
    | Ok out =>
      refine ⟨out, s', be', pe', nt', st', hrun, ?_, ?_⟩
      · have := congrArg SwiftSpec.SenderState.bytesEmitted hmatch.2.1
        simpa [senderStateOf, hbe] using this
      · have := congrArg SwiftSpec.SenderState.lastSendNs hmatch.2.1
        simpa [senderStateOf, hls] using this
  scale_table_spec :=
    ⟨captured_scale_table_len, captured_scale_table_eq,
      by rw [captured_entries_decomp, List.getElem?_append_left (by simp only [List.length_replicate]; omega),
          List.getElem?_replicate]; rfl,
      by rw [captured_entries_decomp, List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
         simp only [List.length_replicate]
         rw [List.getElem?_append_right (by simp only [interiorEntries, List.length_cons, List.length_nil]; omega)]
         simp only [interiorEntries, List.length_cons, List.length_nil, List.getElem?_replicate]; rfl⟩
  scale_table_rust := by
    obtain ⟨tbl, htbl, hentries⟩ := build_scale_table_refines
      (u64 captured.scale_table.w_min)
      (u64 captured.scale_table.w_max)
      (u64 captured.scale_table.flow_scale_ns) (by simp [captured]) (by simp [captured])
    refine ⟨tbl, htbl, ?_⟩
    intro b hb
    rw [hentries b hb]
    simpa [captured, u64_val] using captured_scale_table_entry b hb

end SwiftProof.Witness
