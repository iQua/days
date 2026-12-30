import Proof.Nscc.Spec

/-!
# Worked cases of NSCC

The numbers are computed by hand from UE 1.1 §3.6.13. They can be used as test vectors: each case gives the state before, the
event, and what must come out. Bytes and ns throughout.

**Network A** has the link rate and the round trip of the reference network of UE (100 Gbit/s, 12 us), so `scaling_a = 1`. A full
packet has 4000 bytes, and switches trim, so the target is 9 us. Then `BDP = 150000`, `MaxWnd = 225000`, `fi = 20000`,
`alpha = 4 * 0.75 * 4000 / 9000 = 4/3` bytes per ns, `eta = 600`, `fi_scale = 1/4`.

**Network B** has 400 Gbit/s, 8 us, packets of 4096 bytes and no trimming, so `scaling_a = 8/3`.
-/

namespace NsccSpec.Examples

open NsccSpec

set_option maxRecDepth 4000

def A : Config := .default 100_000_000_000 4000 12_000 true
def B : Config := .default 400_000_000_000 4096 8_000 false

/-! ## 1. Parameters -/

example : A.valid = true ∧ B.valid = true := by decide

example : A.bdp = 150_000 ∧ A.targetNs = 9_000 ∧ A.qaThresholdNs = none ∧ A.maxWndAt 12_000 = 225_000 ∧
    A.fi = 20_000 ∧ A.eta = 600 ∧ A.adjustBytes = 32_000 := by decide

/-- `4/3 * 65536 = 87381.33`. -/
example : A.alphaQ16 = 87_381 := by decide

/-- `fi = 5 * 4096 * 8/3 = 54613.3`, `eta = 0.15 * 4096 * 8/3 = 1638.4`,
`alpha = 4 * 8/3 * (8/12) * 4096 / 8000 = 3.640889` bytes per ns, times 65536. -/
example : B.bdp = 400_000 ∧ B.targetNs = 8_000 ∧ B.qaThresholdNs = some 32_000 ∧ B.maxWndAt 8_000 = 600_000 ∧
    B.fi = 54_613 ∧ B.eta = 1_638 ∧ B.alphaQ16 = 238_609 := by decide

/-- The largest window is never less than a packet: 1.5 * 12.5 bytes per ns * 200 ns is 3750, less than 4000. -/
example : A.maxWndAt 200 = 4_000 := by decide

/-! ## 2. Start of a flow and the window -/

/-- A flow that starts at 1000 has the largest window at once. -/
example : (init A 1_000).cwnd = 225_000 ∧ (init A 1_000).lastAdjustNs = 1_000 ∧ (init A 1_000).lastDecNs = 1_000 := by decide

/-- Boundary: `inflight + MTU` may be equal to the window. -/
example : canSend A { init A 0 with inflight := 221_000 } = true ∧
    canSend A { init A 0 with inflight := 221_001 } = false := by decide

/-- With a window of one packet, a sender sends when nothing is on its way. -/
example : canSend A { init A 0 with cwnd := 4_000 } = true ∧
    canSend A { init A 0 with cwnd := 4_000, inflight := 1 } = false := by decide

example : (onSend 4_000 (init A 0)).inflight = 4_000 := by decide

/-! ## 3. What the receiver counts -/

/-- Units of 256 bytes, rounded up. -/
example : rcvdUnits 0 = 0 ∧ rcvdUnits 1 = 1 ∧ rcvdUnits 256 = 1 ∧ rcvdUnits 257 = 2 ∧ rcvdUnits 4_000 = 16 := by decide

/-- A second copy does not count. -/
example : countRcvd 4_000 4_000 .outOfOrderAck = 8_000 ∧ countRcvd 4_000 4_000 .duplicateAck = 4_000 := by decide

/-! ## 4. The round trip -/

/-- It left at 1000, the ACK arrives at 16500, and the receiver held it for 500. -/
example : calculateRtt ⟨1_000, 0⟩ 16_500 500 false = some 15_000 := by decide

/-- Sent again once: only the ACK of the second copy counts. Sent again more than once: none does. -/
example : calculateRtt ⟨1_000, 1⟩ 16_500 500 false = none ∧ calculateRtt ⟨1_000, 1⟩ 16_500 500 true = some 15_000 ∧
    calculateRtt ⟨1_000, 2⟩ 16_500 500 true = none ∧ calculateRtt ⟨1_000, 0⟩ 16_500 500 true = none := by decide

/-- A shorter round trip lowers `base_rtt` and `max_wnd = 1.5 * 12.5 * 8000`, and leaves the window. -/
example : updateBaseRtt A 8_000 (init A 0) = { init A 0 with baseRttNs := 8_000, maxWnd := 150_000 } := by decide

example : updateBaseRtt A 12_000 (init A 0) = init A 0 := by decide

/-! ## 5. The four cases

A sender in the middle of its flow: the window is 100000, 50000 bytes are on their way, and quick adapt looks again at 60000. The
last adjustment and the last decrease were at 40000. -/

def mid : State :=
  { init A 0 with cwnd := 100_000, inflight := 50_000, qaEndNs := 60_000, lastAdjustNs := 40_000, lastDecNs := 40_000 }

/-- An ACK of a packet of 4000 bytes, sent at `sent`; 16 units are 4096 bytes. -/
def ackOf (sent : Nat) (marked : Bool) : Ack := ⟨16, marked, false, 0, some ⟨sent, 0⟩⟩

/-- What each of these ACKs changes besides the reaction. `d` is the delay. -/
def counted (d : Nat) (s : State) : State :=
  { s with inflight := 45_904, achievedBytes := 4_096, receivedBytes := 4_096, bytesIgnored := 4_096, prevRcvdUnits := 16
           avgDelayQ16 := 65_536 * d / 80 }

/-- **No mark, delay 3000 < 9000: proportional increase.** `4/3 * 4096 * 6000 = 32768000`; with `alpha` rounded down,
32767875. Neither threshold is reached, so the window stays. -/
example : onAck A 50_000 (ackOf 35_000 false) mid = { counted 3_000 mid with incBytes := 32_767_875 } := by decide

/-- **No mark, delay 9000, the tie: fair increase.** `20000 * 4096`. -/
example : onAck A 50_000 (ackOf 29_000 false) mid = { counted 9_000 mid with incBytes := 81_920_000 } := by decide

/-- **No mark, delay 8999:** still proportional, `4/3 * 4096 * 1`. -/
example : (onAck A 50_000 (ackOf 29_001 false) mid).incBytes = 5_461 := by decide

/-- **Mark, delay 8999: nothing** but the counters. -/
example : onAck A 50_000 (ackOf 29_001 true) mid = counted 8_999 mid := by decide

/-- **Mark, delay 18000: multiplicative decrease.** The average is 18000, so the factor is `1 - 0.8 * 9000 / 18000 = 0.6`. More than
one base round trip has passed: 52001 - 40000 = 12001. The last adjustment is long ago too, which adds `eta`: 60000 + 600. -/
example : (onAck A 52_001 (ackOf 22_001 true) { mid with avgDelayQ16 := 65_536 * 18_000 }).cwnd = 60_600 ∧
    (onAck A 52_001 (ackOf 22_001 true) { mid with avgDelayQ16 := 65_536 * 18_000 }).lastDecNs = 52_001 := by decide

/-- Exactly one base round trip is not more than one: no decrease, only `eta`. -/
example : (onAck A 52_000 (ackOf 22_000 true) { mid with avgDelayQ16 := 65_536 * 18_000 }).cwnd = 100_600 := by decide

/-- The delay of this packet is above the target, but the average is not (18000 / 80 = 225): no decrease. -/
example : (onAck A 52_001 (ackOf 22_001 true) mid).cwnd = 100_600 := by decide

/-- The factor: 0.6 at an average of 18000; 0.5 at 24000, where both limits meet; 0.4 at 36000, which `max_md_jump` makes 0.5. -/
example : decreased 100_000 18_000 9_000 = 60_000 ∧ decreased 100_000 24_000 9_000 = 50_000 ∧
    decreased 100_000 36_000 9_000 = 50_000 := by decide

/-- At least one packet stays: 5000 * 0.6 = 3000. -/
example : (multiplicativeDecrease A 52_001 { mid with cwnd := 5_000, avgDelayQ16 := 65_536 * 18_000 }).cwnd = 4_000 := by decide

/-! ## 6. Fast increase -/

/-- Without delay for more than a window of bytes: `98000 + 4096 > 100000`, so the window grows by a quarter of the new bytes. -/
example : fastIncrease A 4_096 999 { mid with fiCount := 98_000 } =
    { mid with fiCount := 102_096, cwnd := 101_024, increaseMode := true } := by decide

/-- Boundary: exactly a window is not more than a window. -/
example : fastIncrease A 4_096 0 { mid with fiCount := 95_904 } = { mid with fiCount := 100_000 } := by decide

/-- A delay of 1000 ends it, and this ACK counts as proportional increase: `4/3 * 4096 * 8000`. -/
example : proportionalIncrease A 4_096 1_000 { mid with fiCount := 98_000, increaseMode := true } =
    { mid with incBytes := 43_690_500 } := by decide

/-- It stops at the largest window. -/
example : (fastIncrease A 4_096 0 { mid with cwnd := 224_500, increaseMode := true }).cwnd = 225_000 := by decide

/-! ## 7. When the increase is applied -/

/-- By bytes: 28160 + 4096 = 32256 > 32000. The proportional increase of 32767875 gives 327 bytes, without `eta`. -/
example : onAck A 50_000 (ackOf 35_000 false) { mid with receivedBytes := 28_160 } =
    { counted 3_000 mid with cwnd := 100_327, receivedBytes := 0 } := by decide

/-- Boundary: 27904 + 4096 = 32000 is not more than 32000. -/
example : (onAck A 50_000 (ackOf 35_000 false) { mid with receivedBytes := 27_904 }).cwnd = 100_000 := by decide

/-- By time: exactly one base round trip after the last adjustment. The fair increase gives 819 and `eta` 600. -/
example : onAck A 52_000 (ackOf 31_000 false) mid =
    { counted 9_000 mid with cwnd := 101_419, receivedBytes := 0, lastAdjustNs := 52_000 } := by decide

/-! ## 8. Quick adapt -/

/-- The first look only starts an interval of one base round trip and one target. -/
example : quickAdapt A 13_000 true true 0 { init A 0 with achievedBytes := 4_096 } =
    (false, { init A 0 with qaEndNs := 34_000 }) := by decide

/-- A sender that got 8192 bytes through since the last look. Its packet, sent at 45000, was trimmed. -/
def cut : State := { mid with achievedBytes := 8_192, incBytes := 7, receivedBytes := 8_192 }
def trim : Nack := ⟨.trimmed, 4_000, false, ⟨45_000, 0⟩⟩

/-- The NACK comes at 60000, when the interval ends (15000 later, so `base_rtt` stays). The window becomes what got through. The
46000 bytes that are still on their way are ignored from now on. The delay sample is `config_base_rtt`. -/
example : onNack A 60_000 trim cut =
    { cut with cwnd := 8_192, inflight := 46_000, bytesToIgnore := 46_000, bytesIgnored := 0, achievedBytes := 0,
               qaEndNs := 81_000, incBytes := 0, receivedBytes := 0, avgDelayQ16 := 65_536 * 12_000 / 80 } := by decide

/-- One ns earlier it is too early: the window falls by the packet, and the trigger waits. -/
example : onNack A 59_999 trim cut =
    { cut with cwnd := 96_000, inflight := 46_000, bytesIgnored := 4_000, triggerQa := true,
               avgDelayQ16 := 65_536 * 12_000 / 80 } := by decide

/-- The next ACK without a mark, at 60000, finds the trigger. By then 12288 bytes got through. -/
example : (onAck A 60_000 (ackOf 45_000 false) (onNack A 59_999 trim cut)).cwnd = 12_288 := by decide

/-- The gate: 28125 is an eighth of 225000, so 28124 is little enough and 28125 is not. -/
example : (quickAdapt A 60_000 true true 0 { mid with achievedBytes := 28_124 }).2.cwnd = 28_124 ∧
    (quickAdapt A 60_000 true true 0 { mid with achievedBytes := 28_125 }).2.cwnd = 100_000 := by decide

/-- After quick adapt, marked packets that were on their way do nothing, although their delay is 18000. A packet without a
mark counts. -/
example : quickAdapt A 62_000 false true 18_000 { cut with bytesToIgnore := 46_000, bytesIgnored := 45_999 } =
      (true, { cut with bytesToIgnore := 46_000, bytesIgnored := 45_999, incBytes := 0, receivedBytes := 0 }) ∧
    (quickAdapt A 59_999 false false 18_000 { cut with bytesToIgnore := 46_000, bytesIgnored := 45_999 }).1 = false ∧
    (quickAdapt A 59_999 false true 18_000 { cut with bytesToIgnore := 46_000, bytesIgnored := 46_000 }).1 = false := by decide

/-- Without trimming a delay above 32000 is enough, here in network B; 32000 is not. Less than a packet got through. -/
example : (quickAdapt B 60_000 false true 32_001 { init B 0 with qaEndNs := 60_000, achievedBytes := 2_560 }).2.cwnd = 4_096 ∧
    (quickAdapt B 60_000 false true 32_000 { init B 0 with qaEndNs := 60_000, achievedBytes := 2_560 }).2.cwnd = 600_000 := by
  decide

/-! ## 9. Losses -/

/-- The last hop is treated like the others, because there is no receiver-credit controller. -/
example : onNack A 60_000 { trim with reason := .trimmedLastHop } cut = onNack A 60_000 trim cut := by decide

/-- A NACK that comes back after 8000 lowers `base_rtt`. -/
example : (onNack A 53_000 trim cut).baseRttNs = 8_000 ∧ (onNack A 53_000 trim cut).maxWnd = 150_000 := by decide

/-- An inferred loss takes one packet from the window and does not start quick adapt. -/
example : onInferredLoss A 4_000 cut = { cut with cwnd := 96_000, inflight := 46_000, bytesIgnored := 4_000 } := by decide +kernel

/-- One packet always stays. -/
example : (onInferredLoss A 4_000 { cut with cwnd := 6_000 }).cwnd = 4_000 := by decide

/-! ## 10. ACKs that say little -/

/-- No valid round trip: only the counters move. -/
example : onAck A 60_000 { ackOf 45_000 true with record := some ⟨45_000, 1⟩ } mid =
    { mid with inflight := 45_904, achievedBytes := 4_096, receivedBytes := 4_096, bytesIgnored := 4_096,
               prevRcvdUnits := 16 } := by decide

def older : State := { mid with avgDelayQ16 := 65_536 * 18_000, prevRcvdUnits := 20 }

/-- An older ACK that comes late takes nothing from `inflight`, and its mark and delay still count. -/
example : (onAck A 52_001 (ackOf 22_001 true) older).inflight = 50_000 ∧ (onAck A 52_001 (ackOf 22_001 true) older).cwnd = 60_600 := by
  decide

/-! ## 11. A flow of three packets, 9000 bytes, with a timeout and an ACK that comes after it

The packets have 4000, 4000 and 1000 bytes and left at 0, 320 and 640. A recovery state is given by the packets that wait to be sent
again. -/

def flow : SelectiveSpec.Config :=
  { sender :=
      { mtuBytes := 4_000, totalBytes := 9_000, rtoNs := 20_000, windowBytes := 0, variableWindow := false,
        maximumRateBps := 100_000_000_000, initialRateBps := 100_000_000_000, congestionControl := .none },
    ackSizeBytes := 64, reorderPackets := 128, retryLimit := 7 }

def waiting (repairs : List Nat) : SelectiveSpec.SelectiveSenderState :=
  { SelectiveSpec.initialSender 0 false with highOrd := 3, pendingRepairs := repairs, pacer := .resting }

def sent : Sender :=
  { recovery := waiting [], control := { init A 0 with inflight := 9_000 },
    records := [(2, ⟨640, 0⟩), (1, ⟨320, 0⟩), (0, ⟨0, 0⟩)] }

/-- **The timeout** at 20000 takes all three for lost: the window falls to 225000 - 9000 and `inflight` to 0. -/
example : controlTimeout flow A (waiting [0, 1, 2]) sent =
    { init A 0 with cwnd := 216_000, inflight := 0, bytesIgnored := 9_000 } := by decide

def lost : Sender := { sent with recovery := waiting [0, 1, 2], control := controlTimeout flow A (waiting [0, 1, 2]) sent }

/-- If packet 0 already waited, because of a NACK, the timeout takes only the other two. -/
example : (controlTimeout flow A (waiting [0, 1, 2])
      { sent with recovery := waiting [0], control := { init A 0 with inflight := 5_000 } }).inflight = 0 := by decide

/-- The ACK of packet 1: nothing below it has arrived, 16 units in all, no mark. -/
def late : AckPacket := ⟨⟨0, 0, 1, 0, 2, false⟩, 16, 0, false⟩

/-- **It arrives at 20500, after the timeout.** The 4000 bytes had already left `inflight`, so they are added back first. What is
left is the rounding of 4000 to 4096. The round trip was 20180 and the delay is 8180. The last adjustment was more than a base round
trip ago: `4/3 * 4096 * 820 = 4478208` over 216000 is 20, and `eta` is 600. -/
example : (controlAck flow A 20_500 late (waiting [0, 2]) lost).inflight = -96 ∧
    (controlAck flow A 20_500 late (waiting [0, 2]) lost).cwnd = 216_620 := by decide

/-- Without the timeout before it, the same ACK leaves 9000 - 4096. -/
example : (controlAck flow A 20_500 late (waiting []) sent).inflight = 4_904 := by decide

/-- **A NACK** for packet 0 takes it for lost. If it already waits to be sent again, nothing changes. -/
example : (controlNack flow A 21_000 .trimmed false 0 (waiting [0]) sent).inflight = 5_000 ∧
    controlNack flow A 21_000 .trimmed false 0 (waiting [0, 1, 2]) lost = lost.control := by decide

/-- A packet that is sent again has a new time and a count. Two and more are the same. -/
example : SendRecord.sentAgain none 5 = ⟨5, 0⟩ ∧ SendRecord.sentAgain (some ⟨5, 0⟩) 9 = ⟨9, 1⟩ ∧
    SendRecord.sentAgain (some ⟨9, 1⟩) 12 = ⟨12, 2⟩ ∧ SendRecord.sentAgain (some ⟨12, 2⟩) 15 = ⟨15, 2⟩ := by
  decide

/-- **Retransmissions wait for the window too:** 216000 - 4000 = 212000 may be on their way, and not one byte more. -/
example : need flow A lost = .send ∧ need flow A { lost with control := { lost.control with inflight := 212_000 } } = .send ∧
    need flow A { lost with control := { lost.control with inflight := 212_001 } } = .rest := by decide

end NsccSpec.Examples
