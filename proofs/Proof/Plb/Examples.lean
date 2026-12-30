import Proof.Plb.Spec

/-!
# Worked cases of PLB

Computed by hand from Falcon 1.2.0 §10.4 (p. 97). They are test vectors for each implementation. The labels and paths of the
last part were computed by a separate program from the definition of the hash.

`step` is one ACK event for `computePlb`. Windows are Q16.16: `65536` is one packet.
-/

namespace PlbSpec.Examples

open PlbSpec

/-- 1.5, 0.5 and 3 rounds. -/
def cfg : Config := { targetMultiplierQ16 := 98304, congestionThresholdQ16 := 32768, attemptThreshold := 3 }

/-- An ACK of `n` packets. The target is 1000 ns, so with `cfg` a delay above 1500 ns is congested. -/
def ack (n delay windowQ16 : Nat) : AckEvent :=
  { numAcked := n, smoothedDelayNs := delay, delayTargetNs := 1000, oldWindowQ16 := windowQ16 }

/-- `(acked, congested, congestedRounds, moves)` after one ACK, and whether the flow moves. -/
def step (c : Config) (s : Nat × Nat × Nat × Nat) (e : AckEvent) : (Nat × Nat × Nat × Nat) × Bool :=
  let r := computePlb c ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩ e
  ((r.1.acked, r.1.congested, r.1.congestedRounds, r.1.moves), r.2)

/-! ## 1. Is the ACK congested? -/

/-- Tie: a delay of exactly 1.5 times the target is not congested. The window is 8 packets, so the round goes on. -/
example : step cfg (0, 0, 0, 0) (ack 2 1500 524288) = ((2, 0, 0, 0), false) := by decide

/-- One nanosecond more is congested, and all packets of the ACK count. -/
example : step cfg (0, 0, 0, 0) (ack 2 1501 524288) = ((2, 2, 0, 0), false) := by decide

/-- The multiplier 1.01 is 66191/65536. With a target of 25000 ns the bound is 25249.86: 25249 ns is not congested, 25250 ns
is. -/
example :
    (congestedAck Config.default ⟨1, 25249, 25000, 65536⟩, congestedAck Config.default ⟨1, 25250, 25000, 65536⟩) =
      (false, true) := by decide

/-! ## 2. Does the round end? -/

/-- Boundary: window 4, so 3 + 1 packets end the round. No packet was congested: the count of rounds goes from 2 to 0. -/
example : step cfg (3, 0, 2, 0) (ack 1 100 262144) = ((0, 0, 0, 0), false) := by decide

/-- A window of 4.5 packets: 4 do not end the round, 5 do. -/
example : step cfg (3, 0, 2, 0) (ack 1 100 294912) = ((4, 0, 2, 0), false) := by decide
example : step cfg (4, 0, 2, 0) (ack 1 100 294912) = ((0, 0, 0, 0), false) := by decide

/-- A window below one packet (0.25): each new packet is a round. -/
example : step cfg (0, 0, 0, 0) (ack 1 2000 16384) = ((0, 0, 1, 0), false) := by decide

/-- A repeated ACK has no new packet. It ends no empty round, whatever the delay. -/
example : step cfg (0, 0, 1, 0) (ack 0 9000 16384) = ((0, 0, 1, 0), false) := by decide

/-- It can end a round in which the window has shrunk: 4 packets, all congested, and the window is now 3. -/
example : step cfg (4, 4, 1, 0) (ack 0 100 196608) = ((0, 0, 2, 0), false) := by decide

/-! ## 3. Is the round congested? -/

/-- Tie: 2 of 4 packets with the threshold 0.5 is congested ("no less than"). -/
example : step cfg (2, 2, 0, 0) (ack 2 100 262144) = ((0, 0, 1, 0), false) := by decide

/-- 2 of 5 is not, and it breaks the row of congested rounds. -/
example : step cfg (2, 2, 2, 0) (ack 3 100 262144) = ((0, 0, 0, 0), false) := by decide

/-! ## 4. Does the flow move? -/

/-- The third congested round in a row moves the flow and sets the three counters to zero. -/
example : step cfg (0, 0, 2, 7) (ack 4 2000 262144) = ((0, 0, 0, 8), true) := by decide

/-- The second does not. -/
example : step cfg (0, 0, 1, 7) (ack 4 2000 262144) = ((0, 0, 2, 7), false) := by decide

/-- With a threshold of one round, each congested round moves the flow. -/
example : step { cfg with attemptThreshold := 1 } (0, 0, 0, 0) (ack 4 2000 262144) = ((0, 0, 0, 1), true) := by decide

/-- One clean round between congested rounds: rounds C C G C C C with 4 packets each. Only the last one moves the flow. -/
def rounds (c : Config) (s : State) : List AckEvent → List Bool
  | [] => []
  | e :: rest => (computePlb c s e).2 :: rounds c (computePlb c s e).1 rest

example :
    rounds cfg State.init
      [ack 4 2000 262144, ack 4 2000 262144, ack 4 100 262144, ack 4 2000 262144, ack 4 2000 262144, ack 4 2000 262144] =
      [false, false, false, false, false, true] := by decide

/-! ## 5. The case that the authors of Falcon test

Isekai, `swift_test.cc`, `PlbTest`: window 64, multiplier 1.2, threshold 0.5, 5 rounds. 40 packets with a long delay, 25 with a
short one, 70 short, five times 70 long, 33 long, 34 short. -/

def isekai : Config := { targetMultiplierQ16 := 78643, congestionThresholdQ16 := 32768, attemptThreshold := 5 }

/-- The state after each ACK. -/
def states (c : Config) (s : State) : List AckEvent → List (Nat × Nat × Nat × Nat)
  | [] => []
  | e :: rest =>
    let s' := (computePlb c s e).1
    (s'.acked, s'.congested, s'.congestedRounds, s'.moves) :: states c s' rest

example :
    states isekai State.init
      [ack 40 1300 4194304, ack 25 100 4194304, ack 70 100 4194304, ack 70 1300 4194304, ack 70 1300 4194304,
        ack 70 1300 4194304, ack 70 1300 4194304, ack 70 1300 4194304, ack 33 1300 4194304, ack 34 100 4194304] =
      [(40, 40, 0, 0), (0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 2, 0),
        (0, 0, 3, 0), (0, 0, 4, 0), (0, 0, 0, 1), (33, 33, 0, 1), (0, 0, 0, 1)] := by decide

/-! ## 6. PLB beside Swift: which event runs it

10 packets of 1000 bytes. 4 have left at 1000 ns and before, none is acknowledged, and both windows are 2 packets. The delay
target is 1000 ns. The feedback comes at 5000 ns for a packet that left at 1000 ns and that the receiver held for 500 ns: the
round trip is 4000 ns and the delay 3500 ns, so it is congested. One congested round stands before it, and two move the flow. -/

def swiftCfg : SwiftSpec.SenderConfig :=
  { mtuBytes := 1000, totalBytes := 10000, minRtoNs := 100000, baseTargetNs := 1000, hopNs := 0, forwardHops := 4
    flowScaleNs := 0, minCwndQ16 := 66, maxCwndPackets := 1000, aiQ16 := 65536, betaQ16 := 52429, maxCutQ16 := 32768
    emaQ16 := 65536, rxTarget := 16 }

def two : Config := { Config.default with attemptThreshold := 2 }

def sender : Sender :=
  { swift :=
      { SwiftSpec.initialSender swiftCfg 0 1000000 false with
        nextPsn := 4000, bytesEmitted := 4000, packetsEmitted := 4, rtoDeadlineNs := 101000, fcwndQ16 := 131072
        ncwndQ16 := 131072, lastSendNs := 1000, hasSent := true, pacer := .resting }
    plb := { acked := 0, congested := 0, congestedRounds := 1, moves := 0 } }

def reply (kind : SwiftSpec.FeedbackKind) (acknowledgment : Nat) : SwiftSpec.FeedbackHeader :=
  { kind := kind, acknowledgment := acknowledgment, t1Ns := 1000, turnaroundOrT2Ns := 500, rxBufferLevel := 0, departed := true }

/-- First unacknowledged byte and network window of Swift, then `(acked, congested, congestedRounds, moves)`, then the move. -/
def after (s : Sender) (h : SwiftSpec.FeedbackHeader) : Option (Nat × Nat × State × Bool) :=
  (onFeedback swiftCfg two s 1000000 5000 h).toOption.map fun r =>
    (r.sender.swift.sndUna, r.sender.swift.fcwndQ16, r.sender.plb, r.moved)

/-- An ACK of 2 packets fills the window of 2. The flow moves. Swift halves its window at the same ACK. -/
example : after sender (reply .ack 2000) = some (2000, 65536, ⟨0, 0, 0, 1⟩, true) := by decide

/-- An ACK of 1 packet does not fill it. The window after the ACK is 1 packet, but the one before it counts. -/
example : after sender (reply .ack 1000) = some (1000, 65536, ⟨1, 1, 1, 0⟩, false) := by decide

/-- A NACK for a lost packet acknowledges what came before the gap, and runs the rule in the same way (point 3). -/
example : after sender (reply .nack 2000) = some (2000, 65536, ⟨0, 0, 0, 1⟩, true) := by decide

/-- A NACK without a new packet, as after a move that reorders packets, adds nothing to the round. -/
example : after sender (reply .nack 0) = some (0, 65536, ⟨0, 0, 1, 0⟩, false) := by decide

/-- A NACK for the receive buffer does not run it. Its 2 packets are in no round. -/
example : after sender (reply .resourceNack 2000) = some (2000, 65536, ⟨0, 0, 1, 0⟩, false) := by decide

/-- An ACK behind the first unacknowledged byte changes nothing. -/
example :
    after { sender with swift := { sender.swift with sndUna := 2000 } } (reply .ack 1000) =
      some (2000, 131072, ⟨0, 0, 1, 0⟩, false) := by decide

/-- The ACK that ends the flow does not run it. -/
example :
    after { sender with swift := { sender.swift with nextPsn := 10000, bytesEmitted := 10000, packetsEmitted := 10 } }
      (reply .ack 10000) = some (10000, 131072, ⟨0, 0, 1, 0⟩, false) := by decide

/-- A timeout sends the packets again from byte 0 and leaves PLB as it is (point 6). -/
example :
    (onTimeout swiftCfg sender 1000000 101000).toOption.map (fun s => (s.swift.nextPsn, s.plb)) =
      some (0, { acked := 0, congested := 0, congestedRounds := 1, moves := 0 }) := by decide

/-- The target is that of the window before the ACK (point 4). Flow scaling adds 1000 ns at a window of 1 packet, which is the
smallest one here, and nothing at 4 packets, the largest. -/
example :
    let c := { swiftCfg with flowScaleNs := 1000, minCwndQ16 := 65536, maxCwndPackets := 4 }
    (delayTarget c { sender.swift with fcwndQ16 := 65536 }, delayTarget c { sender.swift with fcwndQ16 := 262144 }) =
      (2000, 1000) := by decide

/-! ## 7. Labels and paths

Seed 42, flow seed 7, host 0 to host 5. The fat tree has `k = 4`: edge switches 0 to 7, aggregation 8 to 15, core 16 to 19.
The rail fabric has 8 access switches (0 to 7) and 4 spine switches (8 to 11). -/

def pair : Pair := { seed := 42, semanticSeed := 7, srcHost := 0, dstHost := 5, srcSw := 0, dstSw := 5 }

def tree : SpraySpec.Fabric := .fatTree { k := 4 }
def rail : SpraySpec.Fabric := .rail 8 4

def moved (n : Nat) : State := { State.init with moves := n }

/-- The first label and those after one, two and three moves. -/
example : [0, 1, 2, 3].map (fun n => pair.label (moved n)) = [643263, 884988, 783371, 356510] := by decide +kernel

/-- Data on the fat tree. The second move draws another label with the same path (point 9). -/
example : [643263, 884988, 783371, 356510].map (pair.dataRank tree) = [some 0, some 2, some 2, some 3] := by decide +kernel

example : tree.switchPath 0 5 2 = some [0, 9, 18, 13, 5] := by decide

/-- Feedback with the same labels, from switch 5 to switch 0. -/
example : [643263, 884988, 783371, 356510].map (pair.feedbackRank tree) = [some 1, some 3, some 0, some 1] := by decide +kernel

/-- Data and feedback on the rail fabric. -/
example : [643263, 884988, 783371, 356510].map (pair.dataRank rail) = [some 2, some 3, some 1, some 3] := by decide +kernel
example : [643263, 884988, 783371, 356510].map (pair.feedbackRank rail) = [some 0, some 3, some 0, some 2] := by decide +kernel

example : pair.dataLinks rail 884988 =
    some [(.host 0, .switch 0), (.switch 0, .switch 11), (.switch 11, .switch 5), (.switch 5, .host 5)] := by decide +kernel

/-- A packet that is sent again takes the present label: the flow has moved once since byte 0 left with the label 643263. The
result is the first byte, whether it is sent again, and the label. -/
example :
    (onFrame swiftCfg pair { swift := { sender.swift with nextPsn := 0, rtoDeadlineNs := 0 }, plb := moved 1 }
      1000000 6000 6080).toOption.map (fun r => (r.2.1.psn, r.2.1.retransmission, r.2.2.2)) =
      some (0, true, 884988) := by decide +kernel

/-! ## 8. Admission -/

example : accept Config.default .swift (some rail) pair = .ok () := by rfl
example : accept Config.default .other (some rail) pair = .error .notSwift := by rfl
example : accept Config.default .swift none pair = .error .unsupportedFabric := by rfl
example : accept { Config.default with congestionThresholdQ16 := 65537 } .swift (some rail) pair = .error .invalidConfig := by rfl
example : accept { Config.default with attemptThreshold := 0 } .swift (some rail) pair = .error .invalidConfig := by rfl

end PlbSpec.Examples
