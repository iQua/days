import Proof.Local.PairCase
import Proof.Local.SwiftCall

/-! # Six calls of a run with Swift

The network of [Network.lean](Network.lean). Host 0 sends flow 0 and receives flow 1 with Swift. Host 1 has a constant source and no
Swift, so its worker has a store without tables of Swift and uses the common dispatcher. All six calls start from the same state, at
13,000 ns. At host 0: the pacing timer (packet 7 is the token of the sender), the retransmission timeout, the start of packet 9, which
waits, the arrival of data (packet 8) and the arrival of an acknowledgment (packet 10). At host 1: the arrival of packet 11, which has
no transport. All calls return, in `Full`. -/

namespace LocalCase.Swift

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-! ## The states -/

def sender : image.SwiftGenerator :=
  { mtu_bytes := 1000#u64, total_bytes := 4000#u64, pacing_timer_payload := 7#u64, next_psn := 2000#u64, snd_una := 0#u64, rto_ns := 8000#u64, min_rto_ns := 8000#u64
    rto_deadline_ns := 13000#u64, base_target_ns := 2500#u64, hop_ns := 1000#u64, flow_scale_ns := 0#u64, smoothed_rtt_ns := 0#u64, smoothed_delay_ns := 0#u64
    fcwnd_q16 := 262144#u64, ncwnd_q16 := 262144#u64, fabric_marker_ns := 0#u64, nic_marker_ns := 0#u64, inter_packet_gap_ns := 0#u64, last_send_ns := 5000#u64
    min_cwnd_q16 := 66#u64, max_cwnd_packets := 1000#u64, ai_q16 := 65536#u32, beta_q16 := 52429#u32, max_cut_q16 := 32768#u32, ema_q16 := 16384#u32
    retransmit_count := 0#u32, forward_hops := 3#u32, rx_target := 16#u8, ncwnd_direction := 0#u8, has_sample := false, has_sent := true, in_retransmit := false
    pacer_armed := true, pause_parked := false }
def receiver : image.SwiftReceiverState :=
  { flow := 1#u64, total_bytes := 4000#u64, mtu_bytes := 1000#u64, expected_psn := 0#u64, ack_every_packets := 1#u64, packets_since_ack := 0#u64, ack_size_bytes := 64#u64
    nack_interval_ns := 500000#u64, last_nack := none, duplicate_ack := true, drain_timer_payload := 11#u64, rx_packets := 2#u64, rx_bytes := 4000#u64
    rx_service_bps := 8000000000#u64, ema_q16 := 16384#u32, used_packets := 0#u64, used_bytes := 0#u64, ema_packets_q16 := 0#u64, ema_bytes_q16 := 0#u128
    last_finish_ns := 0#u64, drain_armed := false, ring_head := 0#u32, ring_len := 0#u32, ring := vec [⟨0#u64, 0#u64⟩, ⟨0#u64, 0#u64⟩] }

def w₀ : image.HostState := { host 0#u64 [9#u64] none 3#u64 with
  generators := vec [source' 0#u64 7#u64 (.Swift sender) 2#u64 2000#u64], tx_ready_pending := true, swift_receivers := some ⟨slice [receiver]⟩ }
def w₁ : image.HostState := { host 9#u64 [] none 3#u64 with
  generators := vec [source' 1#u64 12#u64 (.Constant ⟨13000#u64, 8000#u64, 1000#u64, .Bytes 3000#u64⟩) 0#u64 0#u64] }

def swift : image.SimulationImage := { net with stop_time_ns := 1000000#u64, host_states := vec [w₀, w₁] }

/-- The table of the sender. Its scale is zero. -/
def scales : swift.SwiftScaleTable := ⟨Array.repeat 130#usize 0#u64⟩

def token' : scalar.ResidentPacket := ⟨⟨7#u64, 0#u64, 0#u64, false, .SwiftPacingTimer⟩, none, 0#u64, false⟩
def data (time : Option U64) : scalar.ResidentPacket := ⟨⟨8#u64, 1#u64, 1000#u64, false, .SwiftData ⟨0#u64, 5000#u64, false, true⟩⟩, time, 0#u64, false⟩
def waits : scalar.ResidentPacket := ⟨⟨9#u64, 0#u64, 1000#u64, false, .SwiftData ⟨1000#u64, 0#u64, false, false⟩⟩, some 5000#u64, 0#u64, false⟩
/-- It acknowledges 1,000 bytes. The receiver kept the packet for 1,000 ns. -/
def answer (time : Option U64) : scalar.ResidentPacket := ⟨⟨10#u64, 0#u64, 64#u64, false, .SwiftAck ⟨1000#u64, 5000#u64, 2305843009213694952#u64⟩⟩, time, 0#u64, false⟩
def comes (time : Option U64) : scalar.ResidentPacket := ⟨⟨11#u64, 0#u64, 1000#u64, false, .Data⟩, time, 0#u64, false⟩

def z : scalar.TransitionState := { state .Full none (.TableSwift ⟨⟨vec [w₀, w₁], vec [listed 0#u64, listed 1#u64]⟩, vec [vec [some scales], vec [none]], vec [vec [0#usize], vec []]⟩)
  [switch 1#u64 none, switch 2#u64 none] [vec [0#u64], vec [0#u64]] [token', data (some 4000#u64), waits, answer (some 4000#u64), comes (some 4000#u64)]
  (by decide) (by decide) (by decide) with image := swift }
def z₀ : scalar.TransitionState := { state .Full (some n₀) (.LocalSwift ⟨⟨w₀, listed 0#u64⟩, vec [some scales], vec [0#usize]⟩) [] [] [token', data none, waits, answer none]
  (by decide) (by decide) (by decide) with image := swift }
def z₁ : scalar.TransitionState := { state .Full (some n₁) (.Local ⟨w₁, listed 1#u64⟩) [] [] [comes none] (by decide) (by decide) (by decide) with image := swift }

def paces : event.Event := ⟨⟨13000#u64, 1#u16, 0#u64, 2#u64⟩, 0#u64, .PacingTimer, 7#u64⟩
def expires : event.Event := ⟨⟨13000#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .RetransmissionTimeout, 7#u64⟩
def serves : event.Event := ⟨⟨13000#u64, 2#u16, 0#u64, 0#u64⟩, 0#u64, .TxReady, 0#u64⟩
def brings : event.Event := ⟨⟨13000#u64, 0#u16, 2#u64, 6#u64⟩, 0#u64, .RemoteArrival, 8#u64⟩
def replies : event.Event := ⟨⟨13000#u64, 0#u16, 2#u64, 7#u64⟩, 0#u64, .RemoteArrival, 10#u64⟩
def reaches : event.Event := ⟨⟨13000#u64, 0#u16, 3#u64, 6#u64⟩, 1#u64, .RemoteArrival, 11#u64⟩

/-! ## The runs -/

/-! The masks of the header of an acknowledgment. -/

theorem raised (s : I32) (pos : 0 ≤ s.val) (small : s.val.toNat < 64) : (1#u64 <<< s : Result U64) = ok (UScalar.ofNat (2 ^ s.val.toNat) (Nat.le_of_lt_succ (Nat.pow_lt_pow_right (by decide) small))) := by
  change (if s.val ≥ 0 then if s.val.toNat < 64 then ok (⟨(1#u64).bv <<< s.val.toNat⟩ : U64) else fail .integerOverflow else fail .integerOverflow) = _
  rw [ite_eq_left pos, ite_eq_left small]
  refine congrArg ok (UScalar.eq_of_val_eq (BitVec.toNat_shiftLeft.trans ?_))
  have := Nat.pow_lt_pow_right (a := 2) (by decide) small
  change (1 <<< s.val.toNat) % 2 ^ 64 = (UScalar.ofNat (2 ^ _) _).val
  simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt this]
theorem low1 : (1#u64 <<< 1#i32 : Result U64) = ok 2#u64 := raised _ (by decide) (by decide)
theorem low2 : (1#u64 <<< 2#i32 : Result U64) = ok 4#u64 := raised _ (by decide) (by decide)
theorem low4 : (1#u64 <<< 4#i32 : Result U64) = ok 16#u64 := raised _ (by decide) (by decide)
theorem low8 : (1#u64 <<< 8#i32 : Result U64) = ok 256#u64 := raised _ (by decide) (by decide)
theorem low16 : (1#u64 <<< 16#i32 : Result U64) = ok 65536#u64 := raised _ (by decide) (by decide)
theorem low56 : (1#u64 <<< 56#i32 : Result U64) = ok 72057594037927936#u64 := raised _ (by decide) (by decide)
theorem low61 : (1#u64 <<< 61#i32 : Result U64) = ok 2305843009213693952#u64 := raised _ (by decide) (by decide)
theorem low62 : (1#u64 <<< 62#i32 : Result U64) = ok 4611686018427387904#u64 := raised _ (by decide) (by decide)
theorem reserved : ~~~4611686018427387903#u64 = 13835058055282163712#u64 := by apply UScalar.eq_of_val_eq; rfl

scoped macro "swift_runs" : tactic => `(tactic| runs [alloc.vec.Vec.new, low1, low2, low4, low8, low16, low56, low61, low62, reserved])

scoped notation "swiftly" => scalar.TransitionState.dispatch_swift_selected
scoped notation "commonly" => scalar.TransitionState.dispatch_selected false false

theorem tick_local : ∃ l' c, swiftly z₀ n₀ .HostPacingTimer paces (alloc.vec.Vec.new _) = ok (.Ok (), l', c) ∧ told c = [(.PacingTimer, 13000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem timeout_local : ∃ l' c, swiftly z₀ n₀ .HostRetransmissionTimeout expires (alloc.vec.Vec.new _) = ok (.Ok (), l', c) ∧ told c = [(.RetransmissionTimeout, 21000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem start_local : ∃ l' c, swiftly z₀ n₀ .HostTxReady serves (alloc.vec.Vec.new _) = ok (.Ok (), l', c) ∧ told c = [(.TxComplete, 14000, 9), (.RemoteArrival, 14000, 9)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem data_local : ∃ l' c, swiftly z₀ n₀ .HostRemoteArrival brings (alloc.vec.Vec.new _) = ok (.Ok (), l', c) ∧ told c = [(.PacingTimer, 14000, 11)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem ack_local : ∃ l' c, swiftly z₀ n₀ .HostRemoteArrival replies (alloc.vec.Vec.new _) = ok (.Ok (), l', c) ∧ told c = [(.RetransmissionTimeout, 21000, 7)] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩
theorem plain_local : ∃ l' c, commonly z₁ n₁ .HostRemoteArrival reaches (alloc.vec.Vec.new _) none = ok (.Ok (), l', c, none) ∧ told c = [] :=
  ⟨_, _, by swift_runs, by simp [told, vlit]⟩

end LocalCase.Swift
