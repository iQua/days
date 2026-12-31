import Proof.Plb.Spec

/-!
# Falcon: reliable delivery with selective repair, Swift and PLB (R45)

One Falcon connection carries the bytes of one flow. The sender cuts them into packets with consecutive sequence numbers (PSN)
and keeps each packet until the receiver has acknowledged it. The receiver keeps packets that arrive out of order and reports
them in a bitmap. The sender sends again only what it takes for lost. Two windows of Swift limit it, one for the network and
one for the receiving NIC, and PLB may move it to another path. This file is written from the sources below. No Rust of Days
exists for it yet.

## Normative source

Open Compute Project, *Falcon Networking Transport Protocol Specification*, version 1.2.0 (8 November 2026). Page numbers are
those printed at the foot of the page.

* **§9 (pp. 64-66):** the two ends of the data sliding window, the size of the receiver's window, early retransmission by
  distance or by RACK-TLP, one retransmission timer for each packet.
* **§9.1.1 (pp. 66-70):** the state of the transmitter. `Packet`, `Sender`, `Receiver.ackDueNs`.
* **§9.1.2 (pp. 70-71):** what a packet needs before it may leave. `mayLeaveFirst`, `mayLeaveAgain`, `dorc`, `dorrc`.
* **§9.1.3, §9.1.3.1 (p. 71), §6.6 (p. 18), Table 25 `ar_rate` (p. 108):** the order of packets and the AR bit. `choice`,
  `ackRequest`.
* **§9.1.4, §9.1.4.1 (pp. 73-74):** the distance rule, the check of recency, the notice of a drop outside the window (OWN).
  `lostByBitmap`.
* **§9.1.4.2, §9.1.4.3 (pp. 74-75):** RACK and the tail loss probe. `afterEack`, `rackRto`, `tlpPto`, `tlpDueNs`.
* **§9.1.5 (p. 76):** the timeout. `onTimer`.
* **§9.1.6, §9.1.7 (pp. 76-78):** when an ACK leaves, plain (BACK) or extended (EACK), and what a NACK contains.
  `Receiver.ack`, `onData`, `onAckTimer`. The bits AR and ER (§7.2, pp. 31-32): `onData`.
* **§9.2.2.4 (pp. 83-84):** which packets the receiver accepts. `onData`.
* **§9.2.3, §9.2.4 (pp. 84-86):** what the sender does with an ACK and a NACK. `onReply`.
* **§10.1, §10.2 (pp. 88-90):** the four timestamps, the fill level of the receive buffer. `onReply`, `Pool`.
* **§10.3.1-§10.3.6 (pp. 90-96), Tables 17-23 (pp. 97-101):** Swift. The arithmetic of the windows is that of
  `Proof/Swift/Spec.lean`. `Control`.
* **§10.4 (pp. 96-97):** PLB, from `Proof/Plb/Spec.lean`.
* **§10.6.2.1 and Table 24 (pp. 104-107):** which events reach the congestion control. `Control.onReply`, `Control.onRepeat`.
* **§7.5, §7.7, §7.8, Figures 20 and 22-24 (pp. 35-45):** sizes of the headers. `Reply.falconBytes`.
* **§11, Tables 26, 27 (pp. 110-111):** what follows a timeout, a duplicate and a full receive buffer.

## Other sources

* **Isekai**, the simulator of the authors of Falcon, https://github.com/falcon-transport/isekai at commit
  `ab3a0282dbfba6edcdf80786efdcef006ddaa6c8`, `isekai/host/falcon/`. It settles what the text leaves open.
* **The paper on Falcon:** A. Singhvi et al., ACM SIGCOMM 2025, §4.1 (pp. 251-252) and §6.1. It confirms point 9, and that the
  distance must exceed the threshold.

## Differences from the source

### Left out

1. **One path.** A connection has one flow label, one network window and one PLB state. Several paths (§9.1.3.2, pp. 71-72)
   would need for each path a window, a count of unacknowledged packets, a gap, times T1 and T2, a coalescing timer, a RACK and
   a PLB state, and for the scheduler `tie_breaking_threshold` and the position of its round robin.
2. **No transaction sublayer:** no Pull Request, no request window, no order of transactions, no RNR and no credits.
3. **A packet is acknowledged when it is received.** Falcon waits for the upper layer (p. 65). So the two data bitmaps of an EACK
   are equal here, and one stands for both.
4. **No encryption**, no check of replay or of a security index.
5. **No Resync packet.** Falcon sends one when the timeouts of a packet are used up, and gives up when those of the Resync packet
   are used up too (Table 26). Here the connection stops at once (point 13).
6. **No CSIG and no ECN count.** The pseudocode of Swift does not read them, nor `eack_drop` and `eack_own` (Table 24).
7. **No ACK on a data packet of the other direction.** A flow has data in one direction. So Falcon's rule that such a packet
   stops the coalescing timer has no case.
8. **No limit on the rate of ACKs** (§6.6) and **no skipped event** (§10.6.1). The text calls both a matter of the capacity of the
   NIC. Each event reaches the congestion control, and its result holds at once.

### Where the text contradicts itself

9. **The range of RACK.** The pseudocode has `packet.psn <= rack_psn_limit` with the limit one above the last bit of the bitmap
   (p. 75). The text (p. 74) and the paper say "within the range" of the bitmap. We take the text, as Isekai does.
10. **At least one RTT.** "At least an RTT has passed" (p. 73), but `last transmission time + rtt < now` in the pseudocode. We take
   the text. `rttPassed_iff`: a packet passes if it left no later than the packet that the ACK answers. At equality that packet
   itself passes, if it was dropped outside the window.
11. **The count of retransmissions** in `ProcessRetransmit` (p. 92). There and in Table 22 it is the number of retransmissions of
   the connection in a row. In Table 24 (p. 105), which defines what the congestion control gets, it is the "cumulative
   retx_count" of the packet, and §9.1.1 has counters only for each packet. We take the count of the packet, early ones and
   timeouts together. With the count of the connection, five packets lost in one burst would set the network window to its
   minimum, and the guard of one RTT beside `retransmit_count == 1` would never matter for them. With the count of the packet
   they cut the window once. The other way round, a packet whose repetition is lost too does not cut the window again (counts 2
   to 4), where the count of the connection, back at 1 after an ACK, would cut it again after one RTT. With 100 packets, a first
   window of 16 and packet 10 lost twice, a flow ends at 129240 ns here and at 160160 ns with the count of the connection.
   Isekai counts for each packet too, but only the timeouts.
12. **AR on a packet that is dropped.** §9.2.2.4 ignores it and lets the coalescing timer send the ACK; Table 27 has "send ACK". We
   take §9.2.2.4, which has the rule in detail. ER is not ignored: it asks for "an immediate Extended ACK" (p. 31), and only AR is
   named on page 84. So a probe is answered at once, also if the packet had arrived before and only its ACK was lost.
13. **The end of the repetitions.** "Matches" the maximum (p. 69), "exceeds" it (p. 76), "at" it (Table 26). In all three the packet
   can be repeated as often as the maximum says, and the next attempt is fatal. So it is here, for timeouts and for early
   retransmissions. Isekai skips an early retransmission above its maximum and goes on.
14. **The edge of the receiver's window.** "Less than or equal to BSN + Rx Window Size" (p. 64), but dropped if "greater or equal
   to" it (p. 84). We take p. 84; a window of 512 has 512 packets. The paper also accepts packets beyond the window while the NIC
   has room; the text does not.
15. **A drop outside the window** is reported by OWN (p. 84), although pages 42 and 110 also speak of a NACK. No NACK code exists
   for it.
16. **ncwnd "is always integer"** (p. 94), but the events carry its fraction (Table 24). We keep the fraction, and only the integer
   part limits the sender, as for fcwnd. The smallest ncwnd is 1, so only fcwnd can make a gap between packets.
17. **Swift.** Of the points in `Proof/Swift/Spec.lean`, 1 to 4 and 7 hold here too: flow scaling, smoothing and gap, fixed point,
   receive buffer, order of events. Of 6, the first windows and the smallest `ncwnd` are others here. Points 5, 8 and 9 exist only
   for Go-back-N: here the bitmap reports losses, a NACK is one event, and each packet has its timer.
   The NACK for a full receive buffer also updates the smoothed values and sets the direction of `ncwnd` to decrease, as there.
   The pseudocode on page 92 prints neither. Without the direction, each NACK would cut `ncwnd` again within one RTT, which
   §10.3.6 (pp. 94-96) excludes.
   A retransmission computes the gap as well, from the cut window and the smoothed RTT. Page 92 returns the old gap; then a window
   cut below one packet would not be paced before the next ACK, although page 94 wants a gap there. Isekai computes it too. At the
   default first windows this changed none of 60 runs with 1% or 5% loss; with a window near one packet, a run with losses ends at
   another time.

### What the text leaves open

18. **When a retransmission is an event:** when the packet is found lost, before it leaves, so the cut window already holds for it.
   One packet is one event, in the order of the PSNs. Isekai raises the event when the packet leaves, and none for an early
   retransmission; §10.6.2.1 (p. 104) wants one for both. A probe is an early retransmission (§9.1.4.3), so it is an event too.
19. **The RTT in the guard of a retransmission** is the smoothed one: `t1` to `t4` are "Valid for ACK and NACK triggered events", and
   `rtt_state` is for "when RTT information is not available" (Table 24). Isekai does the same (`swift.h:948`, `event.rtt_state`,
   while the marker moves with `timing.rtt` at an ACK). *Effect:* an ACK moves the marker to now minus its own RTT. If that ACK was
   faster than the average and its bitmap reveals the loss, less than a smoothed RTT has passed since the marker, and this first
   loss does not cut the window. In runs of one flow of 4 MB with 0.2 to 1% random loss the flow ends 12 to 40% earlier than with
   the RTT of the ACK in the guard. Before the first measurement it is the retransmission timeout. (Swift over Go-back-N takes the RTT of the NACK.)
20. **The order at an ACK:** window and bitmap, then the congestion control with PLB, then the RACK and TLP times with the new
   smoothed RTT, then the search for lost packets and their events. A NACK has no bitmap and starts no search, as in Isekai: the
   packet that it names leaves again when a later EACK, the probe or the timeout finds it lost. An ACK that is behind the window
   changes nothing, but it ends a period of inactivity (point 23). The reply that completes the flow is no event:
   nothing is left to send.
21. **The timer that RACK sets** (p. 75) never delays the timeout of a packet: the earlier of the two comes first. When it expires,
   the packet is retransmitted early, not by timeout. If both expire at once, RACK is first. Isekai has the same order.
   A move by PLB leaves the state of RACK as it is, so after a move to a faster path, packets still on the old one can be repeated.
22. **A packet that is found lost has no timer** until it leaves again (§9.1.5: "start the retransmit timer after the packet is
   retransmitted"), and no rule finds it lost a second time. If it is acknowledged meanwhile, it is not sent.
23. **The probe.** The time runs from the last data packet that left or the last ACK or NACK that arrived. There is no probe before
   the first measurement, and none if the oldest packet already waits to be sent again. A probe waits for the windows and for
   its turn like any retransmission. Isekai adds the coalescing timeout to the time; the text does not.
24. **Repeated packets go before new ones.** `blocked_again_blocks_first`: if the windows stop the first of them, they stop a new
   packet as well.
25. **T1, T2 and the label of a reply** are those of the last packet that arrived, also if it was dropped, as in Isekai (§10.1:
   "the most recently received packet").
26. **The NACK for a full receive buffer** changes neither the coalescing timer nor OWN, and it is the only answer, also to ER. The
   packet is not marked as received. The window is checked before the buffer, because a duplicate needs no buffer.
27. **AR** is set on the last packet of the flow (one flow is one operation), on each packet if `fcwnd` is at most the threshold, on
   a probe, and on each `2^N`-th packet that leaves, first or repeated. The text also has a percentage in place of `2^N`.
   Isekai compares the smaller of `fcwnd` and `ncwnd` with the threshold; the text (p. 71) has only `fcwnd`.
28. **The retransmission timeout** changes only at a retransmission, as in §10.3.2. It starts with its smallest value, so one key
   gives both. It holds for the packets on their way too (Table 25, p. 109). Isekai computes it at each ACK as well.
29. **OWN and first transmissions.** The text protects a packet "retransmitted recently". We protect one that was sent for the
   first time within the RTT as well, by the general rule on page 73.
30. **OWN belongs to the distance rule** (p. 65 names it with the first of the two methods). With RACK the bit is sent and ignored.
   It cannot be set if the window of the sender is no larger than that of the receiver (`no_drop_outside_window`).

### Values and units

31. **Default values** are ours, since Falcon has none. From Isekai: first windows 32 and 64, `2^4` for AR, AR threshold 2,
   coalescing 8000 ns, RACK factor 0.25, TLP factor 2, shortest probe time 50000 ns. The distance threshold is 2: Isekai has 3, but
   counts it as enough, and with 2 the example of §6.9.6 (300 lost, 301 to 303 received) repeats packet 300 as described.
   The maxima of the repetitions are the largest 32-bit number, so a connection stops only if a scenario asks for it. The method
   is RACK-TLP, because the paper reports more goodput with it under losses (Figure 11b).
32. **`retransmit_limit` 5 and the factor 2** of the timeout are those of `SwiftSpec`. Isekai has 3 and 2.
33. **The receive buffer** is a buffer for each flow with a fixed service rate, as in `SwiftSpec` (point 4 there). A packet
   leaves it in the order of arrival, also if packets before it are missing.
34. **Rounding.** RACK and TLP times are rounded up, so that no packet is repeated before the time of the text has passed. The
   windows are rounded as in `SwiftSpec`. A timer acts when its time is reached.
35. **Sizes.** A data packet takes its payload on the wire, as for all queue pairs of Days; Falcon's own header of 28 bytes is not
   counted (2.8% of a payload of 1000 bytes, 0.7% of one of 4096). A reply takes 32, 72 or 40 bytes and what the layers below add.
36. **Times** are exact nanoseconds with no wrap; Falcon counts in units of 131.072 ns. PSNs start at 0 and do not wrap.
37. **When a packet leaves:** the sender waits for the card of its host (`LeanGuard.Days.Turn`), as Swift does (point 7 there).
   Arrivals come before timers at the same time.

## Units and ranges

Times are in nanoseconds, below `2^56`. Windows and factors are Q16.16. A PSN counts packets. A bitmap is a number whose bit `n`
stands for the PSN `base + n`, as in §9.1.1. The state of a sender has one entry for each packet of its window, at most 1024. That
of a receiver has 512 bits.
-/

namespace FalconSpec

open LeanGuard.Days
open SwiftSpec (Q16 divCeil emaUpdate maxU32 maxU64)

/-! ## Constants -/

/-- "The size of the receiver request and data sliding windows is 512" (p. 65). -/
def rxWindowMax : Nat := 512

/-- PSNs in a bitmap of an EACK (§7.7, p. 41). -/
def bitmapBits : Nat := 128

/-- The largest window of a sender (the bitmap of the transmitter in Isekai). -/
def txWindowMax : Nat := 1024

/-! ## Parameters -/

/-- How the sender finds lost packets, "for the entire system" (p. 65). -/
inductive Recovery where
  /-- By the distance in the bitmap and by OWN. -/
  | distance
  /-- By time (RACK), with a tail loss probe (TLP). -/
  | rackTlp
  deriving DecidableEq, Repr

structure Config where
  /-- Size of the flow and of a packet, and the parameters of Swift (Tables 17, 18, 20). `minRtoNs` is also the first
  timeout. -/
  swift : SwiftSpec.SenderConfig
  /-- The first `fcwnd` and `ncwnd`, Q16.16. -/
  firstFcwndQ16 : Nat
  firstNcwndQ16 : Nat
  /-- PLB, or none. -/
  plb : Option PlbSpec.Config
  recovery : Recovery
  /-- Out-of-order Distance Threshold (p. 69). -/
  oooThreshold : Nat
  /-- `reordering_window_rtt_factor` (p. 75), Q16.16. -/
  rackFactorQ16 : Nat
  /-- `tlp_pto_rtt_factor` (p. 75), Q16.16. -/
  tlpFactorQ16 : Nat
  /-- `min_tlp_pto` (p. 75). -/
  minTlpPtoNs : Nat
  /-- Packets in the window of the sender (p. 65: "configurable"). -/
  txWindow : Nat
  /-- Packets in the window of the receiver. -/
  rxWindow : Nat
  /-- ACK Request Fcwnd Threshold (p. 71), Q16.16. -/
  arThresholdQ16 : Nat
  /-- `ar_rate`: with `N`, each `2^N`-th packet asks for an ACK (p. 108). -/
  arRate : Nat
  /-- ACK Coalescing Timeout (p. 69). -/
  ackTimeoutNs : Nat
  /-- Max Timeout-Based Retransmit Attempts (p. 69). -/
  maxTimeouts : Nat
  /-- Max Early Retransmit Attempts (p. 69). -/
  maxEarly : Nat
  /-- The receive buffer (point 33). Its average has the weight of `swift.emaQ16`. -/
  rxPackets : Nat
  rxBytes : Nat
  rxServiceBps : Nat
  deriving DecidableEq, Repr

/-- Packets of the flow. -/
def Config.packets (c : Config) : Nat := SwiftSpec.packetsForBytes c.swift.totalBytes c.swift.mtuBytes

/-- Bytes of packet `psn`. -/
def Config.bytesOf (c : Config) (psn : Nat) : Nat :=
  SwiftSpec.packetSize c.swift.mtuBytes c.swift.totalBytes (psn * c.swift.mtuBytes)

/-- The parameters for `ncwnd`: its smallest value is one packet (point 16). -/
def Config.nic (c : Config) : SwiftSpec.SenderConfig := { c.swift with minCwndQ16 := Q16 }

def Config.valid (c : Config) (stopNs : Nat) : Bool :=
  SwiftSpec.validSenderConfig c.swift stopNs && 1 ≤ c.swift.minRtoNs && c.packets ≤ maxU32 &&
    c.swift.minCwndQ16 ≤ c.firstFcwndQ16 && c.firstFcwndQ16 ≤ c.swift.maxCwndQ16 &&
    Q16 ≤ c.firstNcwndQ16 && c.firstNcwndQ16 ≤ c.swift.maxCwndQ16 &&
    c.plb.all PlbSpec.Config.valid &&
    c.oooThreshold < bitmapBits &&
    1 ≤ c.rackFactorQ16 && c.rackFactorQ16 ≤ maxU32 && 1 ≤ c.tlpFactorQ16 && c.tlpFactorQ16 ≤ maxU32 &&
    1 ≤ c.minTlpPtoNs && c.minTlpPtoNs ≤ maxU64 &&
    1 ≤ c.txWindow && c.txWindow ≤ txWindowMax && 1 ≤ c.rxWindow && c.rxWindow ≤ rxWindowMax &&
    c.arThresholdQ16 ≤ c.swift.maxCwndQ16 && c.arRate ≤ 15 &&
    1 ≤ c.ackTimeoutNs && c.ackTimeoutNs ≤ maxU64 &&
    1 ≤ c.maxTimeouts && c.maxTimeouts ≤ maxU32 && 1 ≤ c.maxEarly && c.maxEarly ≤ maxU32 &&
    1 ≤ c.rxPackets && c.rxPackets ≤ SwiftSpec.maxRxPacketsBound &&
    c.swift.mtuBytes ≤ c.rxBytes && c.rxBytes ≤ maxU64 && 1 ≤ c.rxServiceBps && c.rxServiceBps ≤ maxU64

/-- The default values (points 31 and 33) beside the parameters of Swift. The receive buffer has the values of the Swift queue pairs
of Days: 64 packets and 100 Gbit/s. -/
def Config.default (swift : SwiftSpec.SenderConfig) : Config :=
  { swift := swift, firstFcwndQ16 := 32 * Q16, firstNcwndQ16 := 64 * Q16, plb := none, recovery := .rackTlp, oooThreshold := 2
    rackFactorQ16 := Q16 / 4, tlpFactorQ16 := 2 * Q16, minTlpPtoNs := 50000, txWindow := 512, rxWindow := 512
    arThresholdQ16 := 2 * Q16, arRate := 4, ackTimeoutNs := 8000, maxTimeouts := maxU32, maxEarly := maxU32
    rxPackets := 64, rxBytes := 64 * swift.mtuBytes, rxServiceBps := 100000000000 }

/-- An input that no run makes: a packet or reply that does not fit the flow, or a packet without its turn. -/
inductive Refusal where
  | invalid
  deriving DecidableEq, Repr

/-! ## Packets on the wire -/

/-- A Push Data packet. The card builds it when it takes the sender, so `t1Ns` is the time of its departure. -/
structure DataPacket where
  psn : Nat
  bytes : Nat
  t1Ns : Nat
  /-- The bit AR. -/
  ackRequest : Bool
  /-- The bit ER. -/
  eackRequest : Bool
  /-- IPv6 flow label. -/
  label : Nat
  deriving DecidableEq, Repr

inductive ReplyKind where
  | back
  /-- Bit `n` of the bitmap: the packet `base + n` has arrived. `own`: a packet was dropped beyond the window. -/
  | eack (bitmap : Nat) (own : Bool)
  /-- NACK code 1: this packet found no place in the receive buffer (Table 8, p. 43). -/
  | nack (psn : Nat)
  deriving DecidableEq, Repr

/-- An ACK or NACK. The card of the receiver adds the time `T3` when it leaves. -/
structure Reply where
  kind : ReplyKind
  /-- DBPSN: every packet below it has arrived. -/
  base : Nat
  t1Ns : Nat
  t2Ns : Nat
  /-- Fill level of the receive buffer, 0 to 31. -/
  rxLevel : Nat
  /-- The label of the last data packet that arrived (§9.1.6, p. 77). -/
  label : Nat
  deriving DecidableEq, Repr

/-- Bytes of a reply in Falcon: 8, 18 and 10 words of 32 bits (Figures 22, 23 and 24). -/
def Reply.falconBytes (r : Reply) : Nat :=
  match r.kind with
  | .back => 32
  | .eack .. => 72
  | .nack _ => 40

/-- Bytes on the wire. `overhead` is what the layers below add: 62 for Ethernet, IPv6 and UDP. -/
def Reply.wireBytes (r : Reply) (overhead : Nat) : Nat := r.falconBytes + overhead

/-! ## The receive buffer (§10.2) -/

structure Pool where
  usedBytes : Nat
  /-- Moving averages of the used packets and bytes, Q16.16. -/
  packetsEmaQ16 : Nat
  bytesEmaQ16 : Nat
  /-- When the last packet leaves the buffer. -/
  lastFinishNs : Nat
  /-- The packets in the buffer, oldest first. -/
  held : List SwiftSpec.RxReservation
  deriving DecidableEq, Repr

def Pool.init : Pool := { usedBytes := 0, packetsEmaQ16 := 0, bytesEmaQ16 := 0, lastFinishNs := 0, held := [] }

def Pool.hasRoom (c : Config) (p : Pool) (bytes : Nat) : Bool :=
  p.held.length + 1 ≤ c.rxPackets && p.usedBytes + bytes ≤ c.rxBytes

/-- New content, and the averages after it: "updated each time the occupancy changes". -/
def Pool.change (c : Config) (p : Pool) (held : List SwiftSpec.RxReservation) (usedBytes : Nat) : Pool :=
  { p with
    held := held
    usedBytes := usedBytes
    packetsEmaQ16 := emaUpdate p.packetsEmaQ16 (held.length * Q16) c.swift.emaQ16
    bytesEmaQ16 := emaUpdate p.bytesEmaQ16 (usedBytes * Q16) c.swift.emaQ16 }

/-- A packet enters the buffer. The service of a packet starts when the one before it has left. -/
def Pool.add (c : Config) (p : Pool) (nowNs bytes : Nat) : Pool :=
  let finish := max nowNs p.lastFinishNs + SwiftSpec.rxServiceNs bytes c.rxServiceBps
  { p.change c (p.held ++ [{ finishNs := finish, bytes := bytes }]) (p.usedBytes + bytes) with lastFinishNs := finish }

/-- When the next packet leaves the buffer. -/
def Pool.dueNs (p : Pool) : Option Nat := p.held.head?.map (·.finishNs)

/-- The oldest packet leaves the buffer. -/
def Pool.drain (c : Config) (p : Pool) : Pool :=
  match p.held with
  | [] => p
  | first :: rest => p.change c rest (p.usedBytes - first.bytes)

/-- "The maximum quantized buffer level across the 2 pools" (p. 90). -/
def Pool.level (c : Config) (p : Pool) : Nat :=
  max (SwiftSpec.quantizePool p.packetsEmaQ16 c.rxPackets) (SwiftSpec.quantizePool p.bytesEmaQ16 c.rxBytes)

/-! ## The receiver (§9.1.6, §9.1.7, §9.2.2.4) -/

structure Receiver where
  /-- DBPSN: the first packet that has not arrived. -/
  base : Nat
  /-- Bit `n`: the packet `base + n` has arrived. -/
  bitmap : Nat
  /-- `T1`, `T2` and the label of the last packet that arrived (point 25). -/
  t1Ns : Nat
  t2Ns : Nat
  label : Nat
  /-- D-OWN: a packet was dropped beyond the window since the last ACK. -/
  own : Bool
  /-- When the coalescing timer expires, if it runs. -/
  ackDueNs : Option Nat
  pool : Pool
  deriving DecidableEq, Repr

def Receiver.init : Receiver :=
  { base := 0, bitmap := 0, t1Ns := 0, t2Ns := 0, label := 0, own := false, ackDueNs := none, pool := Pool.init }

/-- Ones at the low end of `bits`, at most `fuel`. -/
def lowOnes : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, bits => if bits % 2 = 1 then lowOnes fuel (bits / 2) + 1 else 0

/-- A packet is marked as received. If it is the first missing one, the base moves to the next missing one, and "the bitmaps must
be shifted" (p. 84). -/
def Receiver.mark (c : Config) (r : Receiver) (psn : Nat) : Receiver :=
  let bits := r.bitmap ||| 1 <<< (psn - r.base)
  let n := lowOnes c.rxWindow bits
  { r with base := r.base + n, bitmap := bits >>> n }

/-- Reply of this kind with the present state. -/
def Receiver.reply (c : Config) (r : Receiver) (kind : ReplyKind) : Reply :=
  { kind := kind, base := r.base, t1Ns := r.t1Ns, t2Ns := r.t2Ns, rxLevel := r.pool.level c, label := r.label }

/-- **An ACK leaves.** It is an EACK if the packet has the bit ER, if the bitmap is not zero, or with OWN (p. 77). Bit 0 of the
bitmap is always 0, so a bitmap that is not zero has a hole. The ACK stops the coalescing timer and clears OWN. -/
def Receiver.ack (c : Config) (r : Receiver) (eackRequest : Bool) : Receiver × Reply :=
  let kind := if eackRequest || r.bitmap != 0 || r.own then .eack (r.bitmap % 2 ^ bitmapBits) r.own else .back
  ({ r with own := false, ackDueNs := none }, r.reply c kind)

/-- The coalescing timer starts, "if it has not already started". -/
def Receiver.coalesce (c : Config) (r : Receiver) (nowNs : Nat) : Receiver :=
  { r with ackDueNs := some (r.ackDueNs.getD (nowNs + c.ackTimeoutNs)) }

/-- What the receiver does with a data packet. -/
inductive Verdict where
  /-- It arrived before: below the window, or its bit is set. -/
  | duplicate
  /-- It lies beyond the window. -/
  | outside
  /-- The receive buffer is full. -/
  | noRoom
  | accept
  deriving DecidableEq, Repr

/-- §9.2.2.4, then the receive buffer. -/
def Receiver.verdict (c : Config) (r : Receiver) (p : DataPacket) : Verdict :=
  if p.psn < r.base then .duplicate
  else if p.psn ≥ r.base + c.rxWindow then .outside
  else if r.bitmap.testBit (p.psn - r.base) then .duplicate
  else if !r.pool.hasRoom c p.bytes then .noRoom
  else .accept

structure DataResult where
  receiver : Receiver
  verdict : Verdict
  reply : Option Reply
  deriving DecidableEq, Repr

/-- What the bits of a packet ask for: an ACK at once, or else the coalescing timer. -/
def Receiver.answer (c : Config) (r : Receiver) (verdict : Verdict) (nowNs : Nat) (atOnce eackRequest : Bool) : DataResult :=
  if atOnce then
    let (r, reply) := r.ack c eackRequest
    { receiver := r, verdict := verdict, reply := some reply }
  else { receiver := r.coalesce c nowNs, verdict := verdict, reply := none }

/-- **A data packet arrives** at `nowNs`, which is `T2`. AR and ER ask for an ACK at once. On a duplicate and on a packet beyond the
window only ER does (point 12). -/
def onData (c : Config) (r : Receiver) (nowNs : Nat) (p : DataPacket) : Except Refusal DataResult :=
  if p.psn ≥ c.packets ∨ p.bytes ≠ c.bytesOf p.psn ∨ p.t1Ns > nowNs then .error .invalid
  else
    let r := { r with t1Ns := p.t1Ns, t2Ns := nowNs, label := p.label }
    match r.verdict c p with
    | .duplicate => .ok (r.answer c .duplicate nowNs p.eackRequest p.eackRequest)
    | .outside => .ok ({ r with own := true }.answer c .outside nowNs p.eackRequest p.eackRequest)
    | .noRoom => .ok { receiver := r, verdict := .noRoom, reply := some (r.reply c (.nack p.psn)) }
    | .accept =>
      .ok ({ r.mark c p.psn with pool := r.pool.add c nowNs p.bytes }.answer c .accept nowNs
        (p.ackRequest || p.eackRequest) p.eackRequest)

/-- The coalescing timer: at its time the ACK leaves. -/
def onAckTimer (c : Config) (r : Receiver) (nowNs : Nat) : Receiver × Option Reply :=
  if r.ackDueNs.any (· ≤ nowNs) then
    let (r, reply) := r.ack c false
    (r, some reply)
  else (r, none)

/-- A packet leaves the receive buffer. -/
def onDrain (c : Config) (r : Receiver) : Receiver := { r with pool := r.pool.drain c }

/-! ## The congestion control: Swift and PLB (§10.3, §10.4) -/

/-- State and results of the rate engine (Tables 22 and 23). -/
structure Control where
  fcwndQ16 : Nat
  ncwndQ16 : Nat
  fabricMarkerNs : Nat
  nicMarkerNs : Nat
  ncwndDirection : SwiftSpec.NicDirection
  /-- `inter_packet_gap`. -/
  gapNs : Nat
  hasSample : Bool
  smoothedRttNs : Nat
  smoothedDelayNs : Nat
  /-- `retransmit_timeout`. -/
  rtoNs : Nat
  plb : PlbSpec.State
  deriving DecidableEq, Repr

def Control.init (c : Config) : Control :=
  { fcwndQ16 := c.firstFcwndQ16, ncwndQ16 := c.firstNcwndQ16, fabricMarkerNs := 0, nicMarkerNs := 0
    ncwndDirection := .increase, gapNs := 0, hasSample := false, smoothedRttNs := 0, smoothedDelayNs := 0
    rtoNs := c.swift.minRtoNs, plb := PlbSpec.State.init }

/-- The gap below a window of one packet. A gap that does not fit in 64 bits is longer than any run. -/
def paceNs (fcwndQ16 rttNs : Nat) : Nat := (SwiftSpec.computeIpg fcwndQ16 rttNs).toOption.getD maxU64

/-- What an ACK or NACK event carries (Table 24). -/
structure ReplyEvent where
  /-- The NACK for a full receive buffer. -/
  nack : Bool
  rttNs : Nat
  delayNs : Nat
  rxLevel : Nat
  /-- `num_packets_acked`: packets that are acknowledged for the first time. -/
  numAcked : Nat
  nowNs : Nat
  deriving DecidableEq, Repr

/-- **The event of an ACK or NACK:** `ProcessAckNackCommon` (p. 92), or for a NACK `ProcessNackResourceExhaustion` (p. 92). Then
PLB for an ACK, with the target and the windows from before the event (`PlbSpec`, points 3 and 4). -/
def Control.onReply (c : Config) (k : Control) (e : ReplyEvent) : Control :=
  let srtt := if k.hasSample then emaUpdate k.smoothedRttNs e.rttNs c.swift.emaQ16 else e.rttNs
  let sdelay := if k.hasSample then emaUpdate k.smoothedDelayNs e.delayNs c.swift.emaQ16 else e.delayNs
  let fabric := SwiftSpec.computeFabricWindow c.swift k.fcwndQ16 k.fabricMarkerNs sdelay e.rttNs e.nowNs e.numAcked
  let nic :=
    if e.nack then SwiftSpec.computeNicResourceNack c.nic k.ncwndQ16 k.ncwndDirection k.nicMarkerNs e.rttNs e.nowNs
    else SwiftSpec.computeNicWindow c.nic k.ncwndQ16 k.ncwndDirection k.nicMarkerNs e.rxLevel e.rttNs e.nowNs
  let plb :=
    match c.plb with
    | some p =>
      if e.nack then k.plb
      else
        (PlbSpec.computePlb p k.plb
          { numAcked := e.numAcked
            smoothedDelayNs := sdelay
            delayTargetNs :=
              SwiftSpec.fabricDelayTarget c.swift.baseTargetNs c.swift.hopNs c.swift.forwardHops c.swift.flowScaleNs
                k.fcwndQ16 c.swift.minCwndQ16 c.swift.maxCwndQ16
            oldWindowQ16 := min k.fcwndQ16 k.ncwndQ16 }).1
    | none => k.plb
  { k with
    fcwndQ16 := fabric.1
    fabricMarkerNs := fabric.2
    ncwndQ16 := nic.1
    ncwndDirection := nic.2.1
    nicMarkerNs := nic.2.2
    gapNs := paceNs fabric.1 e.rttNs
    hasSample := true
    smoothedRttNs := srtt
    smoothedDelayNs := sdelay
    plb := plb }

/-- **The event of one retransmitted packet:** `ProcessRetransmit` (p. 92). `count` is the number of retransmissions of this
packet with the present one (point 11). PLB and `ncwnd` stay as they are. -/
def Control.onRepeat (c : Config) (k : Control) (count nowNs : Nat) : Control :=
  let guard := if k.hasSample then k.smoothedRttNs else k.rtoNs
  let fabric :=
    if count = 1 ∧ SwiftSpec.hasRttElapsed k.fabricMarkerNs nowNs guard then (SwiftSpec.lossCut c.swift k.fcwndQ16, nowNs)
    else if count ≥ SwiftSpec.retransmitLimit then (c.swift.minCwndQ16, nowNs)
    else (k.fcwndQ16, k.fabricMarkerNs)
  { k with
    fcwndQ16 := fabric.1
    fabricMarkerNs := fabric.2
    gapNs := paceNs fabric.1 k.smoothedRttNs
    rtoNs := max (SwiftSpec.retransmitTimeoutScalar * k.smoothedRttNs) c.swift.minRtoNs }

/-! ## The sender: state (§9.1.1) -/

/-- Where a packet of the window is. -/
inductive Place where
  /-- It has left and is not acknowledged. Its timer runs. -/
  | inFlight
  /-- It was found lost and waits to leave again, as a probe or not. -/
  | waiting (probe : Bool)
  | acked
  deriving DecidableEq, Repr

structure Packet where
  place : Place
  /-- When it left last. -/
  sentNs : Nat
  /-- When RACK takes it for lost, if RACK has set its timer (p. 75). -/
  rackDueNs : Option Nat
  /-- Timeout-based Retransmit Counter. -/
  timeouts : Nat
  /-- Early Retransmission Counter. -/
  early : Nat
  deriving DecidableEq, Repr

/-- How often the packet was found lost. -/
def Packet.repeats (p : Packet) : Nat := p.timeouts + p.early

structure Sender where
  /-- DBPSN: the oldest packet that is not acknowledged. -/
  base : Nat
  /-- The packets `base`, `base + 1`, ... up to the last one that has left. -/
  packets : List Packet
  control : Control
  /-- `RACK.xmit_ts`. -/
  rackXmitNs : Nat
  /-- `rack_rto`. -/
  rackRtoNs : Nat
  /-- `tlp_pto`. -/
  tlpPtoNs : Nat
  /-- When the last data packet left or the last reply arrived. -/
  lastActivityNs : Nat
  /-- The probe of this period of inactivity has been decided. -/
  probed : Bool
  /-- Data packets that have left, for `ar_rate`. -/
  departures : Nat
  lastSendNs : Nat
  /-- "A fatal error is signaled": the repetitions of a packet are used up. -/
  failed : Bool
  /-- Its tick, its place at the card, or neither. -/
  pacer : Turn.Pacer
  deriving DecidableEq, Repr

/-- DNPSN: the PSN of the next new packet. -/
def Sender.next (s : Sender) : Nat := s.base + s.packets.length

/-- The sender of a flow that starts at `startNs`. A later stage of a collective has no tick until the stage starts. -/
def Sender.init (c : Config) (startNs stopNs : Nat) (gated : Bool) : Sender :=
  { base := 0, packets := [], control := Control.init c, rackXmitNs := 0, rackRtoNs := 0, tlpPtoNs := 0
    lastActivityNs := 0, probed := false, departures := 0, lastSendNs := 0, failed := false
    pacer := if gated then .resting else if startNs ≤ stopNs then .armed startNs else .stopped startNs }

/-! ## What may leave (§9.1.2) -/

/-- DORC: packets that were sent and are not acknowledged. -/
def dorc (packets : List Packet) : Nat := packets.countP fun p => p.place != .acked

/-- DORRC: +1 when a repeated packet leaves, -1 when it is acknowledged, -1 when it is found lost again. -/
def dorrc (packets : List Packet) : Nat := packets.countP fun p => p.place == .inFlight && 1 ≤ p.repeats

/-- "The integer portion of fcwnd"; below one packet it is one (p. 94). The same for `ncwnd`. -/
def limit (windowQ16 : Nat) : Nat := SwiftSpec.allowedPackets windowQ16

/-- "PSN < DBPSN + fcwnd and DORC < ncwnd", inside the window of the sender. -/
def mayLeaveFirst (c : Config) (s : Sender) : Bool :=
  s.next < c.packets && s.next < s.base + min (limit s.control.fcwndQ16) c.txWindow &&
    dorc s.packets < limit s.control.ncwndQ16

/-- "PSN < DBPSN + fcwnd" and "DORRC < ncwnd". -/
def mayLeaveAgain (s : Sender) (psn : Nat) : Bool :=
  psn < s.base + limit s.control.fcwndQ16 && dorrc s.packets < limit s.control.ncwndQ16

/-- The lowest PSN that waits to leave again, and whether it is a probe. The list starts at `psn`. -/
def lowestWaiting : Nat → List Packet → Option (Nat × Bool)
  | _, [] => none
  | psn, p :: rest =>
    match p.place with
    | .waiting probe => some (psn, probe)
    | _ => lowestWaiting (psn + 1) rest

inductive Choice where
  | again (psn : Nat) (probe : Bool)
  | first
  | nothing
  deriving DecidableEq, Repr

/-- The packet that the sender would send now, in the order of the PSNs (§9.1.3, §9.1.5). -/
def choice (c : Config) (s : Sender) : Choice :=
  match lowestWaiting s.base s.packets with
  | some (psn, probe) => if mayLeaveAgain s psn then .again psn probe else .nothing
  | none => if mayLeaveFirst c s then .first else .nothing

/-- What the sender could do if it were its turn. -/
def need (c : Config) (s : Sender) : Turn.Need :=
  if c.packets ≤ s.base then .finished
  else if s.failed then .exhausted
  else if choice c s = .nothing then .rest
  else .send

/-- Its next turn: the gap after its last packet (§10.3.5). -/
def turnNs (s : Sender) : Nat := if s.departures = 0 then 0 else s.lastSendNs + s.control.gapNs

/-- **What comes next** after each step: a tick, a place at the card, or neither. -/
def settle (c : Config) (byNs stopNs : Nat) (s : Sender) : Sender :=
  { s with pacer := s.pacer.next (need c s) (turnNs s) (turnNs s) byNs stopNs }

/-- The tick at `nowNs`. -/
def onTick (c : Config) (s : Sender) (stopNs nowNs : Nat) : Sender := settle c nowNs stopNs { s with pacer := .resting }

/-! ## A packet leaves (§9.1.3) -/

/-- The bit AR (point 27). -/
def ackRequest (c : Config) (s : Sender) (psn : Nat) (probe : Bool) : Bool :=
  probe || psn + 1 = c.packets || s.control.fcwndQ16 ≤ c.arThresholdQ16 || (s.departures + 1) % 2 ^ c.arRate = 0

/-- **The card has chosen the sender** at `nowNs`. `endNs` is when the packet has left. It gets the present label, also if it
leaves again (p. 74). -/
def onFrame (c : Config) (pair : PlbSpec.Pair) (s : Sender) (stopNs nowNs endNs : Nat) :
    Except Refusal (Sender × DataPacket) :=
  let send (psn : Nat) (probe : Bool) (packets : List Packet) : Sender × DataPacket :=
    (settle c endNs stopNs
        { s with
          packets := packets
          lastActivityNs := nowNs
          probed := false
          departures := s.departures + 1
          lastSendNs := nowNs
          pacer := .resting },
      { psn := psn, bytes := c.bytesOf psn, t1Ns := nowNs, ackRequest := ackRequest c s psn probe, eackRequest := probe
        label := pair.label s.control.plb })
  match choice c s with
  | .nothing => .error .invalid
  | .first =>
    .ok (send s.next false (s.packets ++ [{ place := .inFlight, sentNs := nowNs, rackDueNs := none, timeouts := 0, early := 0 }]))
  | .again psn probe =>
    .ok (send psn probe (s.packets.modify (psn - s.base) fun p => { p with place := .inFlight, sentNs := nowNs }))

/-! ## A packet is found lost (§9.1.4, §9.1.5) -/

inductive Cause where
  | timeout
  | early
  | probe
  deriving DecidableEq, Repr

/-- The packet is repeated as often as its maximum allows (point 13). -/
def Packet.usedUp (c : Config) (cause : Cause) (p : Packet) : Bool :=
  if cause = .timeout then c.maxTimeouts ≤ p.timeouts else c.maxEarly ≤ p.early

/-- It waits to leave again and has no timer. -/
def Packet.lose (cause : Cause) (p : Packet) : Packet :=
  { p with
    place := .waiting (cause == .probe)
    rackDueNs := none
    timeouts := if cause = .timeout then p.timeouts + 1 else p.timeouts
    early := if cause = .timeout then p.early else p.early + 1 }

/-- The packets in flight that `test` picks. The list starts at `psn`. -/
def pick (test : Nat → Packet → Bool) : Nat → List Packet → List Packet
  | _, [] => []
  | psn, p :: rest => if p.place = .inFlight ∧ test psn p then p :: pick test (psn + 1) rest else pick test (psn + 1) rest

/-- Changes the packets in flight that `test` picks. -/
def change (test : Nat → Packet → Bool) (f : Packet → Packet) : Nat → List Packet → List Packet
  | _, [] => []
  | psn, p :: rest => (if p.place = .inFlight ∧ test psn p then f p else p) :: change test f (psn + 1) rest

/-- **All packets in flight that `test` picks are found lost.** Each is one event of the congestion control, in the order of the
PSNs. If one of them has used up its repetitions, the connection fails. -/
def lose (c : Config) (cause : Cause) (test : Nat → Packet → Bool) (nowNs : Nat) (s : Sender) : Sender :=
  let lost := pick test s.base s.packets
  if s.failed then s
  else if lost.any (·.usedUp c cause) then { s with failed := true }
  else
    { s with
      packets := change test (·.lose cause) s.base s.packets
      control := lost.foldl (fun k p => k.onRepeat c (p.repeats + 1) nowNs) s.control }

/-! ### The distance rule and OWN (§9.1.4.1) -/

/-- "At least an RTT has passed since the last (re)transmission". -/
def rttPassed (p : Packet) (rttNs nowNs : Nat) : Bool := p.sentNs + rttNs ≤ nowNs

/-- The packet is more than the threshold below the highest one that has arrived ("PSN < psn_high - ooo_threshold"), or, with
OWN, it is anywhere in the window. In both cases it did not leave within the last RTT. -/
def lostByBitmap (c : Config) (base bitmap : Nat) (own : Bool) (rttNs nowNs psn : Nat) (p : Packet) : Bool :=
  (own || (bitmap != 0 && psn + c.oooThreshold < base + bitmap.log2)) && rttPassed p rttNs nowNs

/-! ### RACK and TLP (§9.1.4.2, §9.1.4.3) -/

/-- `rack_rto = (T4 - T1) + smoothed_rtt * reordering_window_rtt_factor`. -/
def rackRto (c : Config) (rttNs smoothedRttNs : Nat) : Nat := rttNs + divCeil (smoothedRttNs * c.rackFactorQ16) Q16

/-- `tlp_pto = max(smoothed_rtt * tlp_pto_rtt_factor, min_tlp_pto)`. -/
def tlpPto (c : Config) (smoothedRttNs : Nat) : Nat := max (divCeil (smoothedRttNs * c.tlpFactorQ16) Q16) c.minTlpPtoNs

/-- RACK looks at packets that the bitmap covers and that left no later than `RACK.xmit_ts`. -/
def rackSees (s : Sender) (psn : Nat) (p : Packet) : Bool := psn < s.base + bitmapBits && p.sentNs ≤ s.rackXmitNs

/-- **The search for lost packets after an EACK.** With RACK, a packet whose time has not come yet gets a timer. -/
def afterEack (c : Config) (bitmap : Nat) (own : Bool) (rttNs nowNs : Nat) (s : Sender) : Sender :=
  match c.recovery with
  | .distance => lose c .early (lostByBitmap c s.base bitmap own rttNs nowNs) nowNs s
  | .rackTlp =>
    let s' := lose c .early (fun psn p => rackSees s psn p && p.sentNs + s.rackRtoNs ≤ nowNs) nowNs s
    { s' with packets := change (rackSees s) (fun p => { p with rackDueNs := some (p.sentNs + s.rackRtoNs) }) s.base s'.packets }

/-! ## An ACK or NACK arrives (§9.2.3, §9.2.4) -/

/-- The packet with this PSN is acknowledged, if its bit is set. -/
def ackBits (bitmap : Nat) (packets : List Packet) : List Packet :=
  packets.mapIdx fun n p => if bitmap.testBit n then { p with place := .acked, rackDueNs := none } else p

/-- Bitmap and OWN of a reply. -/
def Reply.bits (r : Reply) : Nat :=
  match r.kind with
  | .eack bitmap _ => bitmap
  | _ => 0

/-- A reply that can belong to this sender. -/
def Reply.fits (r : Reply) (s : Sender) (t3Ns nowNs : Nat) : Bool :=
  r.t1Ns ≤ r.t2Ns && r.t2Ns ≤ t3Ns && t3Ns ≤ nowNs && r.base ≤ s.next && r.bits < 2 ^ (s.next - r.base) &&
    r.bits < 2 ^ bitmapBits && r.rxLevel ≤ SwiftSpec.maxRxLevel

/-- **An ACK or NACK arrives** at `nowNs`, which is `T4`. It left at `t3Ns`. The order is that of point 20. -/
def onReply (c : Config) (s : Sender) (stopNs t3Ns nowNs : Nat) (r : Reply) : Except Refusal Sender :=
  if !r.fits s t3Ns nowNs then .error .invalid
  else if s.failed ∨ c.packets ≤ s.base then .ok s
  else
    let s := { s with lastActivityNs := nowNs, probed := false }
    -- "If the DBPSN in the ACK packet is smaller than the transmitter's DBPSN, the receiver must discard the ACK packet."
    if r.base < s.base then .ok (settle c nowNs stopNs s)
    else
      let packets := ackBits r.bits (s.packets.drop (r.base - s.base))
      let numAcked := dorc s.packets - dorc packets
      let s := { s with base := r.base, packets := packets }
      -- The last packet is acknowledged: nothing is left to control.
      if c.packets ≤ s.base then .ok (settle c nowNs stopNs s)
      else
        let rtt := nowNs - r.t1Ns
        let nack := match r.kind with | .nack _ => true | _ => false
        let control :=
          s.control.onReply c
            { nack := nack, rttNs := rtt, delayNs := rtt - (t3Ns - r.t2Ns), rxLevel := r.rxLevel, numAcked := numAcked
              nowNs := nowNs }
        let s :=
          { s with
            control := control
            rackXmitNs := max s.rackXmitNs r.t1Ns
            rackRtoNs := rackRto c rtt control.smoothedRttNs
            tlpPtoNs := tlpPto c control.smoothedRttNs }
        let s := match r.kind with | .eack bitmap own => afterEack c bitmap own rtt nowNs s | _ => s
        .ok (settle c nowNs stopNs s)

/-! ## The timers of the sender (§9.1.4.2, §9.1.4.3, §9.1.5) -/

/-- When the timeout of a packet in flight comes. -/
def rtoDueNs (s : Sender) (p : Packet) : Nat := p.sentNs + s.control.rtoNs

/-- When the probe is due (point 23). -/
def tlpDueNs (c : Config) (s : Sender) : Option Nat :=
  if c.recovery = .rackTlp ∧ s.control.hasSample ∧ !s.probed ∧ s.packets ≠ [] then some (s.lastActivityNs + s.tlpPtoNs)
  else none

/-- The earliest of the times. -/
def earliest : List Nat → Option Nat
  | [] => none
  | t :: rest => some (rest.foldl min t)

/-- When `onTimer` must run next. If a retransmission has made the timeout shorter, the time can lie in the past. Then it runs at
once. -/
def dueNs (c : Config) (s : Sender) : Option Nat :=
  if s.failed then none
  else
    let flying := s.packets.filter (·.place == .inFlight)
    earliest (flying.map (rtoDueNs s) ++ flying.filterMap (·.rackDueNs) ++ (tlpDueNs c s).toList)

/-- **The timers at `nowNs`:** what RACK takes for lost, then the timeouts, then the probe, which is "the lowest unacknowledged
PSN". Without a timer that is due nothing changes. -/
def onTimer (c : Config) (s : Sender) (stopNs nowNs : Nat) : Sender :=
  let rack := lose c .early (fun _ p => p.rackDueNs.any (· ≤ nowNs)) nowNs s
  let timeout := lose c .timeout (fun _ p => rtoDueNs s p ≤ nowNs) nowNs rack
  let probe :=
    if (tlpDueNs c s).any (· ≤ nowNs) then { lose c .probe (fun psn _ => psn = s.base) nowNs timeout with probed := true }
    else timeout
  settle c nowNs stopNs probe

/-! ## Which flows can use it -/

inductive Unsupported where
  | invalidConfig
  /-- PLB needs a fabric of `SpraySpec`, with both hosts at its leaves. -/
  | unsupportedFabric
  deriving DecidableEq, Repr

def accept (c : Config) (stopNs : Nat) (fabric : Option SpraySpec.Fabric) (pair : PlbSpec.Pair) : Except Unsupported Unit :=
  if !c.valid stopNs then .error .invalidConfig
  else if c.plb.isNone then .ok ()
  else if fabric.any fun f => f.isLeaf pair.srcSw && f.isLeaf pair.dstSw then .ok ()
  else .error .unsupportedFabric

/-! ## Facts -/

/-- The check of recency lets a packet pass if it left no later than the packet that the reply answers. -/
theorem rttPassed_iff {p : Packet} {t1 now : Nat} (h : t1 ≤ now) : rttPassed p (now - t1) now = true ↔ p.sentNs ≤ t1 := by
  simp only [rttPassed, decide_eq_true_eq]
  omega

/-- No packet falls outside a receiver's window that is as large as the sender's: the sender's base is never ahead. -/
theorem no_drop_outside_window {senderBase receiverBase tx rx psn : Nat} (hw : tx ≤ rx) (hb : senderBase ≤ receiverBase)
    (h : psn < senderBase + tx) : psn < receiverBase + rx := by
  omega

theorem dorrc_le_dorc (packets : List Packet) : dorrc packets ≤ dorc packets := by
  apply List.countP_mono_left
  intro p _ h
  cases hp : p.place <;> simp_all

theorem lowestWaiting_lt {packets : List Packet} {base psn : Nat} {probe : Bool}
    (h : lowestWaiting base packets = some (psn, probe)) : psn < base + packets.length := by
  induction packets generalizing base with
  | nil => simp [lowestWaiting] at h
  | cons p rest ih =>
    simp only [lowestWaiting] at h
    split at h
    · simp at h; simp; omega
    · have := ih h; simp; omega

/-- If the windows stop the lowest packet that waits to leave again, they stop a new packet too (point 24). -/
theorem blocked_again_blocks_first {c : Config} {s : Sender} {psn : Nat} {probe : Bool}
    (h : lowestWaiting s.base s.packets = some (psn, probe)) (hb : mayLeaveAgain s psn = false) :
    mayLeaveFirst c s = false := by
  have h1 := lowestWaiting_lt h
  have h2 := dorrc_le_dorc s.packets
  have h3 := Nat.min_le_left (limit s.control.fcwndQ16) c.txWindow
  apply Bool.eq_false_iff.mpr
  intro h4
  simp only [mayLeaveFirst, Sender.next, Bool.and_eq_true, decide_eq_true_eq] at h4
  have h5 := of_decide_eq_true h4.1.2
  have h6 : mayLeaveAgain s psn = true := by
    simp only [mayLeaveAgain, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp [hb] at h6

/-- `fcwnd` stays between its bounds at a retransmission. -/
theorem onRepeat_bounds {c : Config} {k : Control} {count now : Nat} (hc : c.swift.minCwndQ16 ≤ c.swift.maxCwndQ16)
    (hk : c.swift.minCwndQ16 ≤ k.fcwndQ16 ∧ k.fcwndQ16 ≤ c.swift.maxCwndQ16) :
    c.swift.minCwndQ16 ≤ (k.onRepeat c count now).fcwndQ16 ∧ (k.onRepeat c count now).fcwndQ16 ≤ c.swift.maxCwndQ16 := by
  unfold Control.onRepeat SwiftSpec.lossCut SwiftSpec.clampNat
  dsimp only
  repeat' split
  all_goals simp only
  all_goals omega

/-- After a packet is marked, the bit of the base is 0: the base is a packet that has not arrived. -/
theorem lowOnes_shift_even {fuel bits : Nat} (h : bits < 2 ^ fuel) : (bits >>> lowOnes fuel bits) % 2 = 0 := by
  induction fuel generalizing bits with
  | zero => simp at h; simp [lowOnes, h]
  | succ n ih =>
    unfold lowOnes
    split
    · have hb : bits / 2 < 2 ^ n := by omega
      have := ih hb
      rwa [Nat.shiftRight_succ_inside]
    · simp; omega

end FalconSpec
