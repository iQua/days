import Proof.Falcon.Spec

/-!
# Worked cases of Falcon

Computed by hand from Falcon 1.2.0. They are test vectors for each implementation. The page of the rule stands with each case.

Windows are Q16.16: `65536` is one packet. A packet of the sender is written as `(place, left at, RACK timer, timeouts, early)`,
with place 0 in flight, 1 waiting to leave again, 2 waiting as a probe, 3 acknowledged, and timer 0 for none.
-/

namespace FalconSpec.Examples

open FalconSpec

/-! ## Parameters and helpers -/

/-- 20 packets of 1000 bytes. Delay target 10000 ns, first timeout 100000 ns, increase 1, largest cut one half, no smoothing.
Windows of the sender and the receiver 512 and 8 packets. The buffer serves 100 Gbit/s: 80 ns for each packet. -/
def cfg : Config :=
  { swift :=
      { mtuBytes := 1000, totalBytes := 20000, minRtoNs := 100000, baseTargetNs := 10000, hopNs := 0, forwardHops := 4
        flowScaleNs := 0, minCwndQ16 := 655, maxCwndPackets := 64, aiQ16 := 65536, betaQ16 := 52429, maxCutQ16 := 32768
        emaQ16 := 65536, rxTarget := 16 }
    firstFcwndQ16 := 524288, firstNcwndQ16 := 1048576, plb := none, recovery := .distance, oooThreshold := 2
    rackFactorQ16 := 16384, tlpFactorQ16 := 131072, minTlpPtoNs := 5000, txWindow := 512, rxWindow := 8
    arThresholdQ16 := 131072, arRate := 2, ackTimeoutNs := 1000, maxTimeouts := 3, maxEarly := 7
    rxPackets := 64, rxBytes := 64000, rxServiceBps := 100000000000 }

def rack : Config := { cfg with recovery := .rackTlp }

/-- With smoothing: a new measurement counts for 1/8. -/
def cfg8 : Config := { cfg with swift := { cfg.swift with emaQ16 := 8192 } }

def stop : Nat := 1000000000

example : cfg.valid stop = true := by decide
example : rack.valid stop = true := by decide
example : cfg8.valid stop = true := by decide
example : (Config.default { cfg.swift with maxCwndPackets := 1000 }).valid stop = true := by decide

def pair : PlbSpec.Pair := { seed := 42, semanticSeed := 7, srcHost := 0, dstHost := 5, srcSw := 0, dstSw := 5 }

/-- In flight since `t`, never repeated. -/
def fly (t : Nat) : Packet := { place := .inFlight, sentNs := t, rackDueNs := none, timeouts := 0, early := 0 }

/-- In flight since `t`, repeated `n` times by early retransmission. -/
def again (t n : Nat) : Packet := { fly t with early := n }

def lost (t : Nat) : Packet := { fly t with place := .waiting false, early := 1 }

/-- A sender with these packets from PSN 0 on. Both windows as in `cfg` (8 and 16 packets), smoothed RTT 10000 ns. -/
def sender (packets : List Packet) : Sender :=
  { Sender.init cfg 0 stop false with
    packets := packets, departures := packets.length, pacer := .resting
    control := { Control.init cfg with hasSample := true, smoothedRttNs := 10000, smoothedDelayNs := 5000 } }

def windows (s : Sender) (fcwnd ncwnd : Nat) : Sender :=
  { s with control := { s.control with fcwndQ16 := fcwnd, ncwndQ16 := ncwnd } }

structure P where
  place : Nat
  sentNs : Nat
  rackNs : Nat
  timeouts : Nat
  early : Nat
  deriving DecidableEq, Repr

def code (p : Packet) : P :=
  ⟨match p.place with | .inFlight => 0 | .waiting false => 1 | .waiting true => 2 | .acked => 3,
    p.sentNs, p.rackDueNs.getD 0, p.timeouts, p.early⟩

/-- Base, packets, `fcwnd`. -/
structure V where
  base : Nat
  packets : List P
  fcwndQ16 : Nat
  deriving DecidableEq, Repr

def view (s : Sender) : V := ⟨s.base, s.packets.map code, s.control.fcwndQ16⟩

/-- A reply to a packet that left at `t1`, arrived 5000 ns later and was answered at once. -/
def reply (kind : ReplyKind) (base t1 : Nat) : Reply :=
  { kind := kind, base := base, t1Ns := t1, t2Ns := t1 + 5000, rxLevel := 0, label := 0 }

/-- The reply reaches the sender 5000 ns after it left: the RTT is 10000 ns, and the delay too. -/
def after (c : Config) (s : Sender) (r : Reply) : Option Sender := (onReply c s stop r.t2Ns (r.t2Ns + 5000) r).toOption

/-- A data packet with 1000 bytes. -/
def data (psn t1 : Nat) (ar er : Bool) : DataPacket :=
  { psn := psn, bytes := 1000, t1Ns := t1, ackRequest := ar, eackRequest := er, label := 0 }

/-- Several arrivals `(time, packet)`, each 5000 ns after its departure. The replies in their order, with their times. -/
def arrivals (c : Config) (r : Receiver) : List (Nat × DataPacket) → Option (Receiver × List (Nat × Reply))
  | [] => some (r, [])
  | (t, p) :: rest =>
    match onData c r t p with
    | .error _ => none
    | .ok d => (arrivals c d.receiver rest).map fun (r, out) => (r, (d.reply.toList.map fun x => (t, x)) ++ out)

/-- Base, bitmap, OWN, time of the coalescing timer (0 for none). -/
structure R where
  base : Nat
  bitmap : Nat
  own : Bool
  timerNs : Nat
  deriving DecidableEq, Repr

def rx (r : Receiver) : R := ⟨r.base, r.bitmap, r.own, r.ackDueNs.getD 0⟩

/-! ## 1. The receiver: when an ACK leaves (pp. 76-77)

No packet leaves the receive buffer of 64 packets in these cases. Two or three packets in it are level 1 of 32. -/

/-- With AR the ACK leaves at once. Nothing is missing, so it is plain. -/
example :
    (arrivals cfg Receiver.init [(5000, data 0 0 true false)]).map (fun (r, out) => (rx r, out)) =
      some (⟨1, 0, false, 0⟩, [(5000, reply .back 1 0)]) := by decide

/-- Without AR the timer starts. The second packet does not start it again. -/
example :
    (arrivals cfg Receiver.init [(5000, data 0 0 false false), (5080, data 1 80 false false)]).map
        (fun (r, out) => (rx r, out)) =
      some (⟨2, 0, false, 6000⟩, []) := by decide

/-- At 6000 ns one ACK leaves for both, with the times of the second. One nanosecond earlier nothing does. -/
example :
    (arrivals cfg Receiver.init [(5000, data 0 0 false false), (5080, data 1 80 false false)]).map
        (fun (r, _) => ((onAckTimer cfg r 5999).2, (onAckTimer cfg r 6000).2, rx (onAckTimer cfg r 6000).1)) =
      some (none, some { reply .back 2 80 with rxLevel := 1 }, ⟨2, 0, false, 0⟩) := by decide

/-- An AR packet stops a timer that runs. -/
example :
    (arrivals cfg Receiver.init [(5000, data 0 0 false false), (5080, data 1 80 true false)]).map
        (fun (r, out) => (rx r, out)) =
      some (⟨2, 0, false, 0⟩, [(5080, { reply .back 2 80 with rxLevel := 1 })]) := by decide

/-- The example of §6.9.6 (pp. 28-29), with PSN 0 for 300: packet 0 is lost, 1 to 3 arrive. The bitmap is 1110b. -/
example :
    (arrivals cfg Receiver.init
        [(5080, data 1 80 false false), (5160, data 2 160 false false), (5240, data 3 240 true false)]).map
        (fun (r, out) => (rx r, out)) =
      some (⟨0, 14, false, 0⟩, [(5240, { reply (.eack 14 false) 0 240 with rxLevel := 1 })]) := by decide

/-- The missing packet closes the gap: the base moves over all four, and the ACK is plain again. -/
example :
    (arrivals cfg { Receiver.init with bitmap := 14 } [(15000, data 0 10000 true false)]).map (fun (r, out) => (rx r, out)) =
      some (⟨4, 0, false, 0⟩, [(15000, reply .back 4 10000)]) := by decide

/-- It closes only the first gap: of 1, 2 and 4, the base stops at 3, and bit 1 stands for packet 4. -/
example :
    (arrivals cfg { Receiver.init with bitmap := 22 } [(15000, data 0 10000 true false)]).map (fun (r, out) => (rx r, out)) =
      some (⟨3, 2, false, 0⟩, [(15000, reply (.eack 2 false) 3 10000)]) := by decide

/-! ## 2. The receiver: packets that it drops (pp. 83-84) -/

/-- A duplicate below the window. Its AR is ignored; the timer sends the ACK. So a sender whose ACK was lost gets another. -/
example :
    (arrivals cfg { Receiver.init with base := 1 } [(105000, data 0 100000 true false)]).map
        (fun (r, out) => (rx r, out, (onAckTimer cfg r 106000).2)) =
      some (⟨1, 0, false, 106000⟩, [], some (reply .back 1 100000)) := by decide

/-- The same for a probe: ER asks for an EACK at once (p. 31), here with an empty bitmap. -/
example :
    (arrivals cfg { Receiver.init with base := 1 } [(105000, data 0 100000 true true)]).map (fun (r, out) => (rx r, out)) =
      some (⟨1, 0, false, 0⟩, [(105000, reply (.eack 0 false) 1 100000)]) := by decide

/-- A probe that arrives for the first time gets an EACK too, although nothing is missing. -/
example :
    (arrivals cfg Receiver.init [(5000, data 0 0 true true)]).map (fun (r, out) => (rx r, out)) =
      some (⟨1, 0, false, 0⟩, [(5000, reply (.eack 0 false) 1 0)]) := by decide

/-- A duplicate inside the window. -/
example :
    (onData cfg { Receiver.init with bitmap := 14 } 5000 (data 2 0 true false)).toOption.map
        (fun d => (d.verdict, rx d.receiver, d.reply)) =
      some (.duplicate, ⟨0, 14, false, 6000⟩, none) := by decide

/-- Boundary of a window of 8 packets: 7 is inside, 8 is outside. -/
example :
    [7, 8].map (fun psn => (onData cfg Receiver.init 5000 (data psn 0 true false)).toOption.map
        (fun d => (d.verdict, rx d.receiver, d.reply))) =
      [some (.accept, ⟨0, 128, false, 0⟩, some (reply (.eack 128 false) 0 0)),
        some (.outside, ⟨0, 0, true, 6000⟩, none)] := by decide

/-- OWN makes the next ACK an EACK, and this ACK clears it. -/
example :
    (onAckTimer cfg { Receiver.init with own := true, ackDueNs := some 6000, t2Ns := 5000 } 6000).2 =
        some (reply (.eack 0 true) 0 0) ∧
      rx (onAckTimer cfg { Receiver.init with own := true, ackDueNs := some 6000 } 6000).1 = ⟨0, 0, false, 0⟩ := by decide

/-- A buffer for 2 packets. Packet 2 finds it full, although it lies in the window: a NACK leaves at once, with the level 31.
Packet 2 is not marked, and the timer of packet 0 runs on. -/
example :
    (arrivals { cfg with rxPackets := 2 } Receiver.init
        [(5000, data 0 0 false false), (5010, data 1 10 false false), (5020, data 2 20 true false)]).map
        (fun (r, out) => (rx r, r.pool.dueNs, out)) =
      some (⟨2, 0, false, 6000⟩, some 5080, [(5020, { reply (.nack 2) 2 20 with rxLevel := 31 })]) := by decide

/-- After packet 0 has left the buffer there is room again. Packet 1 leaves it 80 ns later. -/
example :
    ((arrivals { cfg with rxPackets := 2 } Receiver.init [(5000, data 0 0 false false), (5010, data 1 10 false false)]).bind
        fun (r, _) => arrivals { cfg with rxPackets := 2 } (onDrain cfg r) [(5090, data 2 90 false false)]).map
        (fun (r, out) => (rx r, r.pool.held.map (·.finishNs), out)) =
      some (⟨3, 0, false, 6000⟩, [5160, 5240], []) := by decide

/-- Sizes in Falcon (Figures 22 to 24), and on the wire of Ethernet, IPv6 and UDP. -/
example :
    [ReplyKind.back, .eack 14 false, .nack 2].map
        (fun k => ((reply k 0 0).falconBytes, (reply k 0 0).wireBytes 62)) = [(32, 94), (72, 134), (40, 102)] := by decide

/-! ## 3. What may leave (pp. 70-71, 93-94) -/

/-- "The integer portion of fcwnd": with 2.75 the second packet may leave, the third may not. -/
example :
    [[fly 0], [fly 0, fly 80]].map (fun p => choice cfg (windows (sender p) 180224 1048576)) = [.first, .nothing] := by decide

/-- Below one packet, one may be on its way. The gap is 10000 ns / 0.25. -/
example :
    ([[], [fly 0]].map (fun p => choice cfg (windows (sender p) 16384 1048576)), paceNs 16384 10000) =
      ([.first, .nothing], 40000) := by decide

/-- `ncwnd` counts packets that are not acknowledged. Packets 1 and 2 of four are, so 2 are left: a window of 3 is open, one of
2 is closed. `fcwnd` counts from the base: a window of 4 is closed although 2 packets have arrived. -/
example :
    let p := [fly 0, { fly 80 with place := .acked }, { fly 160 with place := .acked }, fly 240]
    [(524288, 196608), (524288, 131072), (262144, 1048576)].map (fun w => choice cfg (windows (sender p) w.1 w.2)) =
      [.first, .nothing, .nothing] := by decide

/-- A repetition counts against the repeated packets only. 3 packets are not acknowledged and `ncwnd` is 2, so no new packet may
leave, but packet 0 may leave again. -/
example : choice cfg (windows (sender [lost 0, fly 80, fly 160]) 524288 131072) = .again 0 false := by decide

/-- Two repeated packets are on their way: with an `ncwnd` of 2 a third must wait. -/
example :
    [131072, 196608].map (fun ncwnd => choice cfg (windows (sender [again 0 1, again 80 1, lost 160]) 524288 ncwnd)) =
      [.nothing, .again 2 false] := by decide

/-- A repetition must also lie below the base plus `fcwnd`: packet 2 with a window of 2, then of 3. -/
example :
    [131072, 196608].map (fun fcwnd => choice cfg (windows (sender [fly 0, fly 80, lost 160]) fcwnd 1048576)) =
      [.nothing, .again 2 false] := by decide

/-- Repetitions in the order of the PSNs, before any new packet. -/
example : choice cfg (sender [fly 0, lost 80, lost 160]) = .again 1 false := by decide

/-- AR (p. 71, p. 108). `2^2`: the fourth packet asks for an ACK. With a window of at most 2 packets each one does, and so do the
last packet of the flow and a probe. -/
example :
    ((List.range 5).map (fun n => ackRequest cfg { sender [] with departures := n } n false),
        ackRequest cfg (windows (sender []) 131072 1048576) 0 false, ackRequest cfg (windows (sender []) 131073 1048576) 0 false,
        ackRequest cfg (sender []) 19 false, ackRequest cfg (sender []) 0 true) =
      ([false, false, false, true, false], true, false, true, true) := by decide

/-! ## 4. Lost by distance (pp. 73-74) -/

/-- Packets 0 to 4 leave at 1000, 1080, ... Packet 3 arrives. With the threshold 2, packet 0 is lost (distance 3) and packet 1 is
not (distance 2, a tie). First the ACK event: `fcwnd = 8 + 1/8`. Then the event of the retransmission: half of it. -/
example :
    (after cfg (sender [fly 1000, fly 1080, fly 1160, fly 1240, fly 1320]) (reply (.eack 8 false) 0 1240)).map view =
      some ⟨0, [⟨1, 1000, 0, 0, 1⟩, ⟨0, 1080, 0, 0, 0⟩, ⟨0, 1160, 0, 0, 0⟩, ⟨3, 1240, 0, 0, 0⟩, ⟨0, 1320, 0, 0, 0⟩],
        266240⟩ := by decide +kernel

/-- The check of recency. Packet 0 has left a second time at 1240, together with the packet that is answered: an RTT has passed.
At 1241 it has not, and the packet is not lost. -/
example :
    [1240, 1241].map (fun t => (after cfg (sender [again t 1, fly 1080, fly 1160, fly 1240]) (reply (.eack 8 false) 0 1240)).map
        (fun s => (s.packets.head?.map code, s.control.fcwndQ16))) =
      [some (some ⟨1, 1240, 0, 0, 2⟩, 532480), some (some ⟨0, 1241, 0, 0, 1⟩, 532480)] := by decide +kernel

/-- A plain ACK starts no search. -/
example :
    (after cfg (sender [fly 1000, fly 1080]) (reply .back 1 1000)).map view =
      some ⟨1, [⟨0, 1080, 0, 0, 0⟩], 532480⟩ := by decide +kernel

/-- Five packets of one burst are lost. Each is an event with count 1. The first cuts the window from 8.125 to 4.0625, and the
others come within one RTT of it (point 11). -/
example :
    (after cfg (sender ((List.range 8).map fun n => fly (1000 + 80 * n))) (reply (.eack 128 false) 0 1560)).map
        (fun s => (s.packets.map (fun p => (code p).1), s.control.fcwndQ16, s.control.fabricMarkerNs)) =
      some ([1, 1, 1, 1, 1, 0, 0, 3], 266240, 11560) := by decide +kernel

/-- The guard of a retransmission takes the smoothed RTT (point 19), here with a gain of 1/8. The EACK moves the marker to 1240 and
then reveals the loss of packet 0. With an RTT of 8000 ns the average falls to 9750: only 8000 ns have passed since the marker, and
the window is not cut. With 12000 ns it rises to 10250: 12000 ns have passed, and the window is halved. -/
example :
    [4000, 6000].map (fun half =>
        (onReply cfg8 (sender [fly 1000, fly 1080, fly 1160, fly 1240]) stop (1240 + half) (1240 + 2 * half)
            { reply (.eack 8 false) 0 1240 with t2Ns := 1240 + half }).toOption.map
          (fun s => (s.packets.head?.map code, s.control.smoothedRttNs, s.control.fcwndQ16, s.control.fabricMarkerNs))) =
      [some (some ⟨1, 1000, 0, 0, 1⟩, 9750, 532480, 1240), some (some ⟨1, 1000, 0, 0, 1⟩, 10250, 266240, 13240)] := by
  decide +kernel

/-- The fifth repetition of one packet sets the window to its minimum of 0.01, and the gap to 10000 ns / 0.01. -/
example :
    (after cfg (sender [again 1000 4, fly 1080, fly 1160, fly 1240]) (reply (.eack 8 false) 0 1240)).map
        (fun s => (s.packets.head?.map code, s.control.fcwndQ16, s.control.gapNs)) =
      some (some ⟨1, 1000, 0, 0, 5⟩, 655, 1000550) := by decide +kernel

/-- OWN (p. 74): packets 0, 2 and 3 are lost whatever the distance, also beyond the bitmap. Packet 3 is the one that was dropped:
its RTT has just passed. Packet 4 left later. -/
example :
    (after cfg (sender [fly 1000, fly 1080, fly 1160, fly 1240, fly 1320]) (reply (.eack 2 true) 0 1240)).map view =
      some ⟨0, [⟨1, 1000, 0, 0, 1⟩, ⟨3, 1080, 0, 0, 0⟩, ⟨1, 1160, 0, 0, 1⟩, ⟨1, 1240, 0, 0, 1⟩, ⟨0, 1320, 0, 0, 0⟩],
        266240⟩ := by decide +kernel

/-! ## 5. RACK (pp. 74-75) -/

/-- `rack_rto` is 10000 + 0.25 * 10000. A fraction is rounded up: 10000 + 0.25 * 10001. -/
example : (rackRto rack 10000 10000, rackRto rack 10000 10001) = (12500, 12501) := by decide +kernel

/-- Packet 3 arrives. Packets 0 to 2 left before it, 10240 ns ago at most: too early. They get timers. Packet 4 is too fresh. -/
example :
    (after rack (sender [fly 1000, fly 1080, fly 1160, fly 1240, fly 1320]) (reply (.eack 8 false) 0 1240)).map
        (fun s => (view s, dueNs rack s)) =
      some (⟨0, [⟨0, 1000, 13500, 0, 0⟩, ⟨0, 1080, 13580, 0, 0⟩, ⟨0, 1160, 13660, 0, 0⟩, ⟨3, 1240, 0, 0, 0⟩, ⟨0, 1320, 0, 0, 0⟩],
        532480⟩, some 13500) := by decide +kernel

/-- At 13500 ns the timer of packet 0 expires: an early retransmission, not a timeout. -/
example :
    ((after rack (sender [fly 1000, fly 1080, fly 1240]) (reply (.eack 4 false) 0 1240)).map fun s =>
        [13499, 13500].map (fun t => view (onTimer rack s stop t))) =
      some [⟨0, [⟨0, 1000, 13500, 0, 0⟩, ⟨0, 1080, 13580, 0, 0⟩, ⟨3, 1240, 0, 0, 0⟩], 532480⟩,
        ⟨0, [⟨1, 1000, 0, 0, 1⟩, ⟨0, 1080, 13580, 0, 0⟩, ⟨3, 1240, 0, 0, 0⟩], 266240⟩] := by decide +kernel

/-- A tie: packet 0 left 12500 ns ago, so it is lost at once. Packet 1 left 12499 ns ago and gets a timer. No distance counts. -/
example :
    (after rack (sender [fly 1000, fly 1001, fly 3500]) (reply (.eack 4 false) 0 3500)).map view =
      some ⟨0, [⟨1, 1000, 0, 0, 1⟩, ⟨0, 1001, 13501, 0, 0⟩, ⟨3, 3500, 0, 0, 0⟩], 266240⟩ := by decide +kernel

/-- The bitmap covers 128 packets. Packet 128 is not covered. -/
example :
    [127, 128].map (fun psn => rackSees { sender [] with rackXmitNs := 1000 } psn (fly 1000)) = [true, false] := by decide +kernel

/-- With RACK, OWN finds nothing lost. -/
example :
    (after rack (sender [fly 1000, fly 1240]) (reply (.eack 0 true) 0 1240)).map view =
      some ⟨0, [⟨0, 1000, 13500, 0, 0⟩, ⟨0, 1240, 13740, 0, 0⟩], 524288⟩ := by decide +kernel

/-! ## 6. The tail loss probe (p. 75) -/

/-- `tlp_pto` is twice the smoothed RTT, and at least 5000 ns. -/
example : (tlpPto rack 10000, tlpPto rack 2000) = (20000, 5000) := by decide +kernel

/-- Two packets are on their way, and nothing happens for 20000 ns after 1080. -/
def quiet : Sender := { sender [fly 1000, fly 1080] with lastActivityNs := 1080, tlpPtoNs := 20000 }

/-- The oldest packet is the probe. It is an early retransmission, so it cuts the window. There is one probe until it leaves; the
next time is then the timeout of packet 1. -/
example :
    (dueNs rack quiet, view (onTimer rack quiet stop 21080), dueNs rack (onTimer rack quiet stop 21080)) =
      (some 21080, ⟨0, [⟨2, 1000, 0, 0, 1⟩, ⟨0, 1080, 0, 0, 0⟩], 262144⟩, some 101080) := by decide +kernel

/-- The probe leaves at 21100 with AR and ER. Then the time runs again. -/
example :
    (onFrame rack pair (onTimer rack quiet stop 21080) stop 21100 21180).toOption.map
        (fun (s, p) => (view s, dueNs rack s, p.psn, p.ackRequest, p.eackRequest)) =
      some (⟨0, [⟨0, 21100, 0, 0, 1⟩, ⟨0, 1080, 0, 0, 0⟩], 262144⟩, some 41100, 0, true, true) := by decide +kernel

/-- No probe before the first measurement, and none with the distance rule: only the timeout remains. -/
example :
    (dueNs rack { quiet with control := Control.init cfg }, dueNs cfg quiet) = (some 101000, some 101000) := by decide +kernel

/-! ## 7. The timeout (p. 76, p. 92) -/

/-- One timer for each packet. At 101000 ns packet 0 is lost and the window is halved. At 101080 ns packet 1 is lost, within one
RTT of the cut: the window stays. -/
example :
    let s := sender [fly 1000, fly 1080]
    let s1 := onTimer cfg s stop 101000
    (dueNs cfg s, view (onTimer cfg s stop 100999), view s1, dueNs cfg s1, view (onTimer cfg s1 stop 101080)) =
      (some 101000, ⟨0, [⟨0, 1000, 0, 0, 0⟩, ⟨0, 1080, 0, 0, 0⟩], 524288⟩,
        ⟨0, [⟨1, 1000, 0, 1, 0⟩, ⟨0, 1080, 0, 0, 0⟩], 262144⟩, some 101080,
        ⟨0, [⟨1, 1000, 0, 1, 0⟩, ⟨1, 1080, 0, 1, 0⟩], 262144⟩) := by decide +kernel

/-- The new timeout is twice the smoothed RTT, if that is longer than the smallest one. It holds for packet 1 as well, which left
at 1080. -/
example :
    let s := sender [fly 1000, fly 1080]
    let s1 := onTimer cfg { s with control := { s.control with smoothedRttNs := 60000 } } stop 101000
    (s1.control.rtoNs, dueNs cfg s1) = (120000, some 121080) := by decide +kernel

/-- A packet that waits to leave again has no timer. -/
example : dueNs cfg (sender [lost 1000]) = none := by decide +kernel

/-- A maximum of 3: the third timeout repeats the packet, the fourth is fatal. -/
example :
    [2, 3].map (fun n =>
        let s := onTimer cfg (sender [{ fly 1000 with timeouts := n }]) stop 101000
        (s.packets.map code, s.failed, need cfg s)) =
      [([⟨1, 1000, 0, 3, 0⟩], false, .send), ([⟨0, 1000, 0, 3, 0⟩], true, .exhausted)] := by decide +kernel

/-! ## 8. Windows and PLB at a reply (pp. 84-86, 90-97) -/

/-- A packet counts once: by its bit in the first EACK, and not when the base passes it. `8 + 1/8`, then `+ 1/8.125`. -/
example :
    ((after cfg (sender [fly 1000, fly 1080, fly 1160]) (reply (.eack 2 false) 0 1080)).bind fun s =>
        (after cfg s (reply .back 2 1160)).map fun t => (view s, view t)) =
      some (⟨0, [⟨0, 1000, 0, 0, 0⟩, ⟨3, 1080, 0, 0, 0⟩, ⟨0, 1160, 0, 0, 0⟩], 532480⟩, ⟨2, [⟨0, 1160, 0, 0, 0⟩], 540545⟩) := by
  decide +kernel

/-- A reply behind the base is dropped whole, with its bitmap. -/
example :
    (after cfg { sender [fly 1000, fly 1080] with base := 5 } (reply (.eack 2 false) 4 1080)).map view =
      some ⟨5, [⟨0, 1000, 0, 0, 0⟩, ⟨0, 1080, 0, 0, 0⟩], 524288⟩ := by decide +kernel

/-- The NACK for a full buffer: `ncwnd` falls from 16 to 8, at most once per RTT. `fcwnd` grows as at any ACK. Packet 1 stays in
flight: "Transmitter will retransmit the packet as normal". -/
example :
    ((after cfg (sender [fly 1000, fly 1080, fly 1160]) (reply (.nack 1) 1 1080)).bind fun s =>
        (after cfg s (reply (.nack 2) 1 1160)).map fun t => (view s, s.control.ncwndQ16, t.control.ncwndQ16)) =
      some (⟨1, [⟨0, 1080, 0, 0, 0⟩, ⟨0, 1160, 0, 0, 0⟩], 532480⟩, 524288, 524288) := by decide +kernel

/-- PLB with one congested round. The window is 2 packets, the delay 20000 ns against a target of 10000. An ACK of 2 packets moves
the flow. The NACK with the same numbers does not. -/
example :
    let c := { cfg with plb := some { PlbSpec.Config.default with attemptThreshold := 1 } }
    let s := windows (sender [fly 1000, fly 1080, fly 1160]) 131072 1048576
    [ReplyKind.back, .nack 2].map (fun k =>
        (onReply c s stop 6080 21080 (reply k 2 1080)).toOption.map fun s => (s.control.plb.moves, s.control.fcwndQ16)) =
      [some (1, 78644), some (0, 78644)] := by decide +kernel

/-- The next packet has the new label. -/
example :
    let s := sender []
    [0, 1].map (fun n => (onFrame cfg pair { s with control := { s.control with plb := { PlbSpec.State.init with moves := n } } }
        stop 0 80).toOption.map (fun (_, p) => p.label)) = [some 643263, some 884988] := by decide +kernel

/-! ## 9. A whole flow with one loss

4 packets, threshold 1. They leave at 0, 80, 160 and 240, and each way takes 5000 ns. Packet 1 is lost. -/

def four : Config := { cfg with swift := { cfg.swift with totalBytes := 4000 }, oooThreshold := 1 }

/-- Packets leave at these times. -/
def frames (s : Sender) : List Nat → Option (Sender × List DataPacket)
  | [] => some (s, [])
  | t :: rest =>
    (onFrame four pair s stop t (t + 80)).toOption.bind fun (s, p) => (frames s rest).map fun (s, out) => (s, p :: out)

/-- The sender after the first four packets, and the packets without their label. The fourth has AR. -/
def sent : Option (Sender × List DataPacket) := frames (onTick four (Sender.init four 0 stop false) stop 0) [0, 80, 160, 240]

example :
    sent.map (fun (s, out) => (view s, s.pacer, out.map fun p => (p.psn, p.t1Ns, p.ackRequest))) =
      some (⟨0, [⟨0, 0, 0, 0, 0⟩, ⟨0, 80, 0, 0, 0⟩, ⟨0, 160, 0, 0, 0⟩, ⟨0, 240, 0, 0, 0⟩], 524288⟩, .resting,
        [(0, 0, false), (1, 80, false), (2, 160, false), (3, 240, true)]) := by decide +kernel

/-- The receiver gets 0, 2 and 3 and answers at 5240 with base 1 and bitmap 110b. -/
example :
    (arrivals four Receiver.init
        [(5000, data 0 0 false false), (5160, data 2 160 false false), (5240, data 3 240 true false)]).map
        (fun (r, out) => (rx r, out)) =
      some (⟨1, 6, false, 0⟩, [(5240, { reply (.eack 6 false) 1 240 with rxLevel := 1 })]) := by decide +kernel

/-- At 10240 the sender finds packet 1 lost: `fcwnd = 8 + 3/8`, then half. It waits for the card. -/
def found : Option Sender := sent.bind fun (s, _) => after four s (reply (.eack 6 false) 1 240)

example :
    found.map (fun s => (view s, s.pacer)) =
      some (⟨1, [⟨1, 80, 0, 0, 1⟩, ⟨3, 160, 0, 0, 0⟩, ⟨3, 240, 0, 0, 0⟩], 274432⟩, .waiting) := by decide +kernel

/-- It leaves again at 10240, without AR. -/
def repaired : Option (Sender × List DataPacket) := found.bind fun s => frames s [10240]

example :
    repaired.map (fun (s, out) => (view s, out.map fun p => (p.psn, p.ackRequest))) =
      some (⟨1, [⟨0, 10240, 0, 0, 1⟩, ⟨3, 160, 0, 0, 0⟩, ⟨3, 240, 0, 0, 0⟩], 274432⟩, [(1, false)]) := by decide +kernel

/-- The copy arrives at 15240, and the timer sends the last ACK at 16240. -/
example :
    (arrivals four { Receiver.init with base := 1, bitmap := 6 } [(15240, data 1 10240 false false)]).map
        (fun (r, out) => (rx r, out, (onAckTimer four r 16240).2)) =
      some (⟨4, 0, false, 16240⟩, [], some (reply .back 4 10240)) := by decide +kernel

/-- At 21240 the flow is complete. -/
example :
    (repaired.bind fun (s, _) => (onReply four s stop 16240 21240 (reply .back 4 10240)).toOption).map
        (fun s => (view s, need four s)) = some (⟨4, [], 274432⟩, .finished) := by decide +kernel

/-! ## 10. What is refused -/

/-- A packet beyond the flow, a packet of another size, a reply for packets that never left, a frame without a packet. -/
example :
    ([data 20 0 false false, { data 0 0 false false with bytes := 999 }].map (fun p => (onData cfg Receiver.init 5000 p).toOption),
        after cfg (sender [fly 1000]) (reply .back 2 1000),
        (onFrame cfg pair (windows (sender [fly 0]) 65536 65536) stop 80 160).toOption) = ([none, none], none, none) := by
  decide

def railFabric : SpraySpec.Fabric := .rail 8 4

/-- PLB needs a fabric. Without PLB any topology will do. -/
example :
    let c := { cfg with plb := some PlbSpec.Config.default }
    [accept cfg stop none pair, accept c stop none pair, accept c stop (some railFabric) pair,
        accept { cfg with rxWindow := 513 } stop none pair] =
      [.ok (), .error .unsupportedFabric, .ok (), .error .invalidConfig] := by rfl

end FalconSpec.Examples
