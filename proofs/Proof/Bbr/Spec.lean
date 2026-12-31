import Proof.Sack.Spec
import Proof.Spray.Spec

/-!
# BBR version 3 for TCP (R44)

This file states what a Days TCP flow with `congestion_control = "bbr"` does: how it measures its delivery rate and its RTT,
in which state it is, how fast and how much it sends, and what it does at a loss. It is written from the text below, not
from code. The octets, the scoreboard, the recovery and the timer are those of `Proof/Sack`, and BBR needs `sack = true`.
The receiver is that of `Proof/Sack` without any change.

`BRANCHES.md` beside this file lists every rule of the source with its place here. `Examples.lean` has cases computed by
hand.

## Sources

* **draft-ietf-ccwg-bbr-07**, "BBR Congestion Control" (IETF, CCWG), which describes BBR version 3. "§" without a name means
  this draft. §2 (pp. 6-15): state and constants. §4.1 (pp. 20-34): the rate sample. §5.2 (pp. 37-39): the order of the
  steps. §5.3 (pp. 39-60): the states. §5.4 (pp. 60-61): restart from idle. §5.5 (pp. 61-75): the model. §5.6 (pp. 75-83):
  pacing rate, quantum and window. §5.1 makes the pseudocode of §§5.3.3.9, 5.5 and 5.6 mandatory, "except where explicitly
  marked as optional".
* RFC 6928 §2, equation (1): the initial window, which §5.6.4.1 leaves to the transport.
* RFC 6675, RFC 2018 and RFC 6298 through `Proof/Sack`: what is lost, what is sent again, and the timer.

Where the draft contradicts itself or is silent, the implementation that it names in §6 (Linux, branch v3 of google/bbr) was
read to learn what is meant. Each such place is listed below.

## Differences from the source

Each entry says what it does to a run.

*Not modelled*

1. **No handshake.** C.srtt is an input of `begin`. Without it the draft takes 1 ms (§5.6.2), and the first packets leave at
   2.77 * InitialCwnd per ms until the first ACK. A packet that already waits keeps its time. *Effect:* on a path of
   10 microseconds the second packet of 4096 octets leaves only after 101 microseconds, for every new flow.
2. **No detection of a spurious recovery** (§§5.2.5, 5.5.11), as Days TCP has no D-SACK and no undo. The variables `undo_*`
   are left out, and `SaveStateUponLoss` only saves the window. *Effect:* only when packets overtake each other by more than
   2 segments, or when a pause lasts longer than the timeout. Then the lower short-term bounds stay until the next REFILL,
   a lower inflight_longterm stays until a probe raises it, and a Startup that ended does not start again.
3. **Losses are found by RFC 6675, not by RACK-TLP** (§5.5.10.2 names RACK as an example). *Effect:* a loss at the end of a
   flow, and a packet that is lost again, wait for the timer, which is at least 1 s. With RACK-TLP it would be about two
   RTTs. In the middle of a flow, a loss is found after 3 later packets.
4. **ECN.** §3.7 specifies no response, and asks for one only "if the connection claims ECN support". This sender claims
   none, so a mark changes nothing. *Effect:* a Days queue marks these packets as it does for Reno and CUBIC, and does not
   drop them. A real switch would drop a packet that does not claim ECN.
5. **One ACK for each segment, at once**, so the ACK frequency of §4.1.3.3 has no meaning, and QUIC's rules do not apply.
   *Effect:* every ACK gives a sample, and a round trip ends with the first ACK that can end it. extra_acked is not 0: the
   packet itself counts when an interval begins, so it is at least 1 segment after such an ACK. In Startup it is larger,
   because BBR.bw is behind the ACK rate.
6. **C.pending_transmissions is 0**: a packet that waits in the queue of the host counts as sent. The receive window has no
   limit. C.has_selective_acks is always true. A flow is written once, when it starts, so the check for an
   application-limited flow at each write (§4.1.2.4) is left out. A later write would need a rule of its own: `next` counts
   on every packet but the last one being whole.

*Contradictions and slips of the draft, and what is taken*

7. **Gains.** The functions `StartProbeBW_*` do not set the gains, and after `ExitProbeRTT` the window gain would stay 0.5.
   The table of §5.6.1 gives one pair for each state. The gains here are a function of the state. `SetPacingRate` reads
   `C.pacing_gain`, which is BBR.pacing_gain. *Effect:* with the pseudocode alone, a flow would pace at half its
   bandwidth from Drain until its first ProbeRTT, 10 s later.
8. **P.tx_in_flight** "includes data in P" (§4.1.2.2), but the test `C.inflight == 0` in the same function must not. The test
   comes first, then P is counted, then the snapshot.
9. **Rounds against octets.** `IsRenoCoexistenceProbeTime` takes the smaller of `TargetInflight()`, which is octets, and 63
   rounds. §5.3.3.8.2 calls it a BDP in packets. Here it is in segments, rounded up. *Effect:* a flow with a BDP of less than
   63 segments probes every BDP rounds, not every 63.
10. **`IsTimeToGoDown`** tests `C.inflight >= inflight_longterm`. C.cwnd is at most inflight_longterm, and the ACK has just
    taken its packet out of C.inflight, so this would almost never hold. Here C.inflight is the value that the ACK found, and
    it has reached the limit if one more segment would exceed it. *Effect:* the first probe after a bad one ends early, as
    §5.3.3.6 describes. With the literal test it would go on until a loss or until the pipe is full.
11. **RS in `HandleLostPacket`.** The draft writes the values of the lost packet into the sample of the ACK. Then the later
    steps of this ACK would read them. Here they are arguments, as in Linux, and the sample stays. RS.lost, RS.tx_in_flight,
    RS.newly_acked and RS.rtt are never assigned in the pseudocode; the definitions of §2.3 are used. RS.lost includes the
    losses that this ACK finds.
12. **The volume cap of Drain** includes inflight_longterm in the table of §5.6.1, but not in `BoundCwndForModel`. The
    pseudocode is taken. *Effect:* only after a Startup that ended by loss, for the round or so of Drain.
13. **`Inflight(BBR.max_bw, 1.0)`** has two arguments in `IsTimeToCruise`. It is the BDP for max_bw instead of BBR.bw.
14. **`InitPacingRate`** runs at the start, but §5.6.2 says "after the first non-zero RTT sample". It runs again at the first
    sample if no RTT was known. *Effect:* without that, a flow on a path of 100 ms would send each window of Startup as a
    burst, because the rate does not go down before the pipe was full once.
15. **Drain ends** "after 3 round trips" (text), `round_count > drain_start_round + 3` (pseudocode): the fourth round.
16. **A timeout** sets C.cwnd to `C.inflight + 1` (§5.6.4.4). The text says "a value that will allow 1 C.SMSS".
17. **"Exactly BBR.bw"** in the restart from idle (§5.4.1) goes through `SetPacingRateWithGain`, so it is 1% less.
18. **Zero as "not set".** The draft marks a delivered packet with `P.delivered_time = 0`, and an ACK without data with
    `RS.prior_time = 0`. A run of Days starts at time 0, so these are flags here.
19. **Values that `OnInit` leaves out**: see `Model`. They are 0 or empty.

*Chosen by us*

20. **ACKs that deliver nothing** end no round, and `UpdateRound`, `UpdateMaxBw`, `CheckFullBWReached` and
    `UpdateProbeBWCyclePhase` do nothing for them: their texts speak of an ACK "that acknowledges new data". All other steps
    run.
21. **The first retransmission** of a recovery waits for the pacer and for room in the window, as every packet. RFC 6675 (4.3)
    sends it at once. *Effect:* if the window has room, at most the wait for the next departure. If the loss ends a probe, the
    window falls to inflight_longterm on the same ACK (§§5.5.10.2, 5.6.4.7), often below C.inflight, and the segment waits
    until ACKs have brought C.inflight below it: a part of a round trip. This is the usual case at a full queue. On a link of
    16 Mbit/s with an RTT of 10 ms and a queue of 15 packets of 1000 octets, the window falls to 35714 with 37000 in flight,
    and the segment leaves after 1.5 ms.
22. **Which packets are lost.** At each ACK, every packet in flight that `IsLost` covers, once for each time it is sent. A
    packet that was sent again is marked only by the timer. At a timeout, every packet in flight. The order is ascending.
23. **C.inflight** counts each packet once. The pipe of RFC 6675 counts a packet twice if rule (3) or (4) of NextSeg sends it
    again although it is not lost.
24. **Whole packets.** Every segment is a packet of the first transmission, so that the state of a packet stays one record. So
    the rescue segment is the last packet and not the last SMSS octets, and no short packet is sent in the middle of a flow. A
    packet needs room for a whole SMSS.
25. **No count of duplicate ACKs.** Three of them report more than 2 * SMSS octets or three ranges, so IsLost holds anyway.
26. **After a timeout** the records of delivered packets stay while the scoreboard is emptied, so that nothing is counted twice.
    If such a packet is sent again, it counts again when it is acknowledged (§2.2: C.delivered "SHOULD include spurious
    retransmissions"). *Effect:* when old packets still arrive after a timeout, C.delivered runs ahead, and max_bw can come out
    slightly too high for two cycles. After a timeout with several holes, one ACK can count much old data again, and max_bw can
    be far too high: 1.9 times the link rate in a run with 5% random loss. Samples that are shorter than C.min_rtt are
    discarded, as §4.1.2.3 says.
27. **The short-term bound after a timeout.** `InitLowerBounds` starts inflight_shortterm from C.cwnd. If a loss round ends
    while the flow still recovers from a timeout, that window is small. Linux takes the window of before. The draft is
    followed. *Effect:* until the next REFILL, the bound is what that round delivered, or a little less than the small window.
28. **A burst is one packet.** C.send_quantum is a maximum, and here each packet leaves on its own at its own time. The quantum
    still enters the window through the offload budget of 3 quanta. *Effect:* max_inflight is never below 3 * min(1 ms of data,
    65536 octets). At 40 Gbps and 10 microseconds, Drain and DOWN stop at 196608 octets in flight, although the BDP is 50000.
    §5.6.3 allows other quanta (MAY).
29. **What waits, waits.** A new pacing rate acts from the next departure on. The time of a packet that waits does not change,
    as in §5.6.2. (A RoCE sender of Days does change it.)
30. **`C.is_cwnd_limited`**: "at any point in the last packet-timed round trip" is kept as one mark, like C.app_limited: the
    window was full, and since then not more was delivered than was in flight.
31. **Filters.** Both maxima are exact over their windows, the present slot included: 2 cycles for max_bw, 1 or 10 rounds for
    extra_acked. The draft suggests an estimate with 3 values (MAY).
32. **Random numbers.** `H = hashWords seed tag [flow key, n]` for the `n`-th draw of a flow, with one tag for each number. The
    rounds are `H % 2`, and the wait is `2 s + H % 1 s`. So the draws of a flow do not depend on any other flow or on the
    engine.
33. **C.InitialCwnd** is that of RFC 6928. C.SMSS is the TCP payload, as §2.2 asks (SHOULD).

*Two more contradictions, between the tests of Appendix A and the pseudocode, which is taken*

34. A.2 (p. 93): a Startup that ends by loss sets full_bw_now too. `CheckStartupHighLoss` sets only full_bw_reached.
    *Effect:* none, because UP resets the detector before its result is used.
35. A.6 (p. 94): inflight_longterm changes at a loss in UP "regardless of the application-limited state".
    `HandleInflightTooHigh` leaves it if the lost packet was application-limited. *Effect:* such a loss ends UP, without a new
    limit.

## Rounding

Every quantity is a natural number. There is one rule for each place:

| Quantity | Rule | What it can do |
|---|---|---|
| gains, 2%, 25% | exact comparisons of products | a tie falls as in the text |
| RS.delivery_rate, bytes per second | down | with the next line: `rate * min_rtt` gives back the volume (`bdp_exact`) |
| BBR.bdp | up | without it, a flow at exactly 1 BDP would be 1 octet above it, and Drain and DOWN would wait for one more packet |
| full_bw | rates are compared after rounding | growth of exactly 25% can count as less; three such rounds would be needed |
| gain * BDP, 0.7, 0.15, slope, InflightAtLoss | down | less than 1 octet |
| expected_delivered | down | none, the other side is an integer |
| pacing rate | down, at least 1 | less than 1 byte per second |
| pacing delay | up, in 1/1024 ns, and at least 1 ns | at 400 Gbps a packet of 1000 octets takes 20 ns. Whole ns could add up to 1 ns for each packet, which is more than the 1% margin |
| rounds between probes | up | |

## Units and ranges

Volumes are octets, times are nanoseconds, rates are bytes per second, and gains are hundredths. SMSS is at least 1. An RTT
sample is at least 1 ns. "Infinity" is `2^64 - 1`. For rates of up to 10^11 bytes per second and an RTT of up to 50 ms, all
products but one fit in 64 bits: the product of `UpdateACKAggregation`, whose interval can last as long as a timeout, needs
128 bits. `now * 1024` fits for runs of up to 200 days.
-/

namespace BbrSpec

open SackSpec (Ack Mode Segment update isLost octets beyond)

/-! ## Constants

A gain is a number of hundredths, so that every gain of the draft is exact. -/

/-- "Infinity": the largest 64-bit word. No bound below reaches it. -/
def inf : ℕ := 2 ^ 64 - 1

/-- Nanoseconds in a second, and in the 1 ms of `InitPacingRate` and `SetSendQuantum`. -/
def second : ℕ := 1000000000
def milli : ℕ := 1000000

/-- BBR.PacingMarginPercent (§2.5): 1%. -/
def pacingMargin : ℕ := 1
/-- BBR.StartupFullLossCnt (§2.13): 6. -/
def startupFullLossCnt : ℕ := 6
/-- BBR.MaxBwFilterLen (§2.11): 2 cycles. -/
def maxBwFilterLen : ℕ := 2
/-- BBR.ExtraAckedFilterLen (§2.12): 10 round trips. -/
def extraAckedFilterLen : ℕ := 10
/-- BBR.MinRTTFilterLen (§2.16.1): 10 s. -/
def minRttFilterLen : ℕ := 10 * second
/-- BBR.ProbeRTTDuration (§2.16.2): 200 ms. -/
def probeRttDuration : ℕ := 200 * milli
/-- The upper limit of C.send_quantum (§5.6.3), "64 KBytes". -/
def maxQuantum : ℕ := 65536
/-- The largest number of round trips between two probes (§5.3.3.8). -/
def maxProbeRounds : ℕ := 63
/-- Parts of a nanosecond in the pacing clock. -/
def tick : ℕ := 1024

/-- Tag of the draw of 0 or 1 round trips (`"BBR_RNDS"`). -/
def tagRounds : ℕ := 0x4242525f524e4453
/-- Tag of the draw of the wait in nanoseconds (`"BBR_WAIT"`). -/
def tagWait : ℕ := 0x4242525f57414954

/-- `a / b` rounded up. -/
def divUp (a b : ℕ) : ℕ := (a + b - 1) / b

/-! ## State -/

/-- BBR.state (§5.1.1). -/
inductive Phase
  | startup | drain | down | cruise | refill | up | probeRtt
deriving DecidableEq, Repr

namespace Phase

/-- BBR.pacing_gain in hundredths (§5.6.1, column "Pacing Gain"). -/
def pacingGain : Phase → ℕ
  | startup => 277 | drain => 50 | down => 90 | cruise => 100 | refill => 100 | up => 125 | probeRtt => 100

/-- BBR.cwnd_gain in hundredths (§5.6.1, column "Cwnd Gain"). -/
def cwndGain : Phase → ℕ
  | up => 225 | probeRtt => 50 | _ => 200

/-- `IsInAProbeBWState` (§5.3.3.9). -/
def inProbeBw : Phase → Bool
  | down | cruise | refill | up => true
  | _ => false

/-- `IsProbingBW` (§5.3.3.9). -/
def probing : Phase → Bool
  | startup | refill | up => true
  | _ => false

end Phase

/-- **The state of a packet** (P, §4.1.2.1.2): the octets `[start, stop)` and what was true when they were last sent. It
exists from the first transmission until the octets are acknowledged cumulatively. Sending the octets again replaces it. -/
structure Packet where
  start : ℕ
  /-- Also P.packet_id: "for TCP this is the ending sequence number of the packet". -/
  stop : ℕ
  sendTime : ℕ
  firstSendTime : ℕ
  deliveredTime : ℕ
  delivered : ℕ
  lost : ℕ
  txInFlight : ℕ
  appLimited : Bool
  /-- It is acknowledged, cumulatively or selectively. The draft writes `P.delivered_time = 0`. -/
  isDelivered : Bool := false
  /-- The last transmission is marked as lost. -/
  isLost : Bool := false
  /-- The octets were sent more than once. -/
  again : Bool := false
deriving DecidableEq, Repr

def Packet.size (p : Packet) : ℕ := p.stop - p.start

/-- Sent, and neither acknowledged nor marked as lost since the last transmission (C.inflight, §2.2). -/
def Packet.inFlight (p : Packet) : Bool := !p.isDelivered && !p.isLost

/-- **The state of the connection** (C, §§2.2, 2.4 and 4.1.2.1.1). C.cwnd is in `Sender.tcp`. -/
structure Conn where
  delivered : ℕ := 0
  deliveredTime : ℕ := 0
  firstSendTime : ℕ := 0
  lost : ℕ := 0
  inflight : ℕ := 0
  /-- C.app_limited: the value of C.delivered at which the bubble has passed, or 0. -/
  appLimited : ℕ := 0
  /-- The same mark for C.is_cwnd_limited: C.delivered plus C.inflight when the window was last full, or 0. -/
  cwndLimited : ℕ := 0
  /-- C.min_rtt: over the lifetime of the connection. -/
  minRtt : ℕ := inf
  /-- C.next_send_time in units of 1/1024 ns. -/
  nextSend : ℕ := 0
  /-- C.pacing_rate in bytes per second. -/
  pacingRate : ℕ := 0
  sendQuantum : ℕ := 0
deriving DecidableEq, Repr

/-- **The state of BBR** (§§2.7 to 2.16). The initial values are those of `OnInit` (§5.2.1); where it has none, the
comment says so. Rates are in bytes per second. -/
structure Model where
  phase : Phase := .startup
  roundCount : ℕ := 0
  roundStart : Bool := false
  nextRoundDelivered : ℕ := 0
  idleRestart : Bool := false
  /-- Not in `OnInit`; `EnterDrain` sets it. -/
  drainStartRound : ℕ := 0
  /-- BBR.max_bw. Not in `OnInit`: "bw is 0" (§5.6.2). -/
  maxBw : ℕ := 0
  /-- BBR.max_bw_filter: the largest sample of the previous ProbeBW cycle and of the present one. -/
  bwPrevious : ℕ := 0
  bwCurrent : ℕ := 0
  bwShortterm : ℕ := inf
  /-- BBR.bw. Not in `OnInit`: "bw is 0" (§5.6.2). -/
  bw : ℕ := 0
  minRtt : ℕ := inf
  minRttStamp : ℕ := 0
  inflightLongterm : ℕ := inf
  inflightShortterm : ℕ := inf
  bwLatest : ℕ := 0
  inflightLatest : ℕ := 0
  /-- Not in `OnInit`. -/
  lossRoundDelivered : ℕ := 0
  /-- Not in `OnInit`; every ACK sets it first. -/
  lossRoundStart : Bool := false
  isLossInRound : Bool := false
  lossEventsInRound : ℕ := 0
  extraAckedStart : ℕ := 0
  extraAckedDelivered : ℕ := 0
  /-- BBR.extra_acked_filter: the largest sample of each round trip in the window, `(round, value)`, latest first. -/
  extraAckedFilter : List (ℕ × ℕ) := []
  /-- Not in `OnInit`; the first ACK sets it before it is read. -/
  extraAcked : ℕ := 0
  fullBwReached : Bool := false
  fullBwNow : Bool := false
  fullBw : ℕ := 0
  fullBwCount : ℕ := 0
  isBwProbeStopping : Bool := false
  checkProbeLoss : Bool := false
  prevProbeTooHigh : Bool := false
  prevProbePrecautionary : Bool := false
  bwProbeUpAcked : ℕ := 0
  probeUpAckedPerInc : ℕ := inf
  bwProbeUpRounds : ℕ := 0
  roundsSinceProbeUp : ℕ := 0
  bwProbeWait : ℕ := 0
  cycleStamp : ℕ := 0
  /-- How often `PickProbeWait` has drawn. -/
  picks : ℕ := 0
  priorCwnd : ℕ := 0
  minRttExpired : Bool := false
  /-- BBR.probe_rtt_done_stamp; `none` is the 0 of the draft. -/
  probeRttDoneStamp : Option ℕ := none
  probeRttRoundDone : Bool := false
  probeRttCwnd : ℕ := inf
deriving DecidableEq, Repr

/-- **One TCP sender with BBR.** `tcp` is the sender of `Proof/Sack`: the sequence space, the scoreboard, the recovery and
its timer. Of its controller, which is that of Reno, only four fields are used: SMSS, `cwnd` = C.cwnd, `phase` (is there a
fast recovery?) and `recover` = RecoveryPoint. `packets` are the packets from SND.UNA to SND.NXT in ascending order. -/
structure Sender where
  /-- The seed of the scenario, and the key of the flow (`SpraySpec.flowKey`). -/
  seed : ℕ
  key : ℕ
  tcp : SackSpec.Sender
  packets : List Packet := []
  conn : Conn := {}
  model : Model := {}
deriving DecidableEq, Repr

/-- **The rate sample of one ACK** (RS, §§2.3 and 4.1.2.1.3). The initial values are those of `InitRateSample`; for an ACK
that delivers nothing, the fields that it does not name are 0 as well. -/
structure Sample where
  hasData : Bool := false
  newlyAcked : ℕ := 0
  rtt : Option ℕ := none
  priorDelivered : ℕ := 0
  priorTime : ℕ := 0
  priorLost : ℕ := 0
  txInFlight : ℕ := 0
  appLimited : Bool := false
  sendElapsed : ℕ := 0
  ackElapsed : ℕ := 0
  lastAckedId : ℕ := 0
  interval : ℕ := 0
  delivered : ℕ := 0
  lost : ℕ := 0
  /-- RS.delivery_rate in bytes per second. -/
  rate : ℕ := 0
deriving DecidableEq, Repr

namespace Sender

/-! ## Parts of the TCP sender -/

def smss (s : Sender) : ℕ := s.tcp.smss

/-- C.cwnd. -/
def cwnd (s : Sender) : ℕ := s.tcp.control.window

/-- Change the fields of the controller that are used. -/
def withReno (s : Sender) (f : TcpSpec.Reno → TcpSpec.Reno) : Sender :=
  match s.tcp.control with
  | .reno r => { s with tcp.control := .reno (f r) }
  | _ => s

def setCwnd (s : Sender) (w : ℕ) : Sender := s.withReno fun r => { r with cwnd := w }

/-- `InLossRecovery()`: from the start of a fast recovery to its end, and from a timeout until SND.UNA reaches the
RecoveryPoint that the timeout set. -/
def inLossRecovery (s : Sender) : Bool := decide (s.tcp.mode ≠ .ordinary)

/-- BBR.MinPipeCwnd (§2.8): 4 * C.SMSS. -/
def minPipeCwnd (s : Sender) : ℕ := 4 * s.smss

/-- C.InitialCwnd: RFC 6928 §2, equation (1). -/
def initialCwnd (s : Sender) : ℕ := min (10 * s.smss) (max (2 * s.smss) 14600)

/-! ## Volumes of the model (§5.6.4.2) -/

/-- BBR.bdp for the bandwidth `bw`, rounded up. It is 0 before the first RTT sample. -/
def bdpOf (s : Sender) (bw : ℕ) : ℕ := if s.model.minRtt = inf then 0 else divUp (bw * s.model.minRtt) second

/-- BBR.bdp. -/
def bdp (s : Sender) : ℕ := s.bdpOf s.model.bw

/-- `BDPMultiple` for the bandwidth `bw` and a gain in hundredths. -/
def bdpMultiple (s : Sender) (bw gain : ℕ) : ℕ :=
  if s.model.minRtt = inf then s.initialCwnd else gain * s.bdpOf bw / 100

/-- `QuantizationBudget` with `UpdateOffloadBudget` of TCP (§5.5.8.1). -/
def quantizationBudget (s : Sender) (cap : ℕ) : ℕ :=
  max (max cap (3 * s.conn.sendQuantum)) s.minPipeCwnd + if s.model.phase = .up then 2 * s.smss else 0

/-- `Inflight(gain)`; the bandwidth is BBR.bw, except in `IsTimeToCruise`. -/
def inflightFor (s : Sender) (bw gain : ℕ) : ℕ := s.quantizationBudget (s.bdpMultiple bw gain)

/-- `TargetInflight` (§5.3.3.8.3). -/
def targetInflight (s : Sender) : ℕ := min s.bdp s.cwnd

/-- `InflightWithHeadroom` (§5.3.3.9), with BBR.Headroom = 0.15. -/
def inflightWithHeadroom (s : Sender) : ℕ :=
  let long := s.model.inflightLongterm
  if long = inf then inf else max (long - max s.smss (15 * long / 100)) s.minPipeCwnd

/-- C.is_cwnd_limited (§2.2): the window was full at some time in the last packet-timed round trip. -/
def isCwndLimited (s : Sender) : Bool := decide (s.conn.delivered ≤ s.conn.cwndLimited)

/-! ## Application-limited phases (§4.1.2.4) -/

/-- `MarkConnectionAppLimited`. -/
def markAppLimited (s : Sender) : Sender :=
  { s with conn.appLimited := max (s.conn.delivered + s.conn.inflight) 1 }

/-- `CheckIfApplicationLimited`: every octet was sent, there is room in the window, and no packet that is marked as lost
still waits to be sent again. -/
def checkAppLimited (s : Sender) : Sender :=
  if s.tcp.total ≤ s.tcp.nxt ∧ s.conn.inflight < s.cwnd ∧ !(s.packets.any fun p => p.isLost && !p.isDelivered) then
    s.markAppLimited
  else s

/-! ## Saving and restoring the window (§5.6.4.4) -/

/-- `SaveCwnd`. -/
def saveCwnd (s : Sender) : Sender :=
  { s with model.priorCwnd :=
      if !s.inLossRecovery && s.model.phase ≠ .probeRtt then s.cwnd else max s.model.priorCwnd s.cwnd }

/-- `RestoreCwnd`. -/
def restoreCwnd (s : Sender) : Sender := s.setCwnd (max s.cwnd s.model.priorCwnd)

/-! ## Rounds and resets -/

/-- `StartRound` (§5.5.1). -/
def startRound (s : Sender) : Sender := { s with model.nextRoundDelivered := s.conn.delivered }

/-- `ResetFullBW` (§5.3.1.2), and the baseline that some callers set after it. -/
def resetFullBw (s : Sender) (baseline : ℕ := 0) : Sender :=
  { s with model.fullBw := baseline, model.fullBwCount := 0, model.fullBwNow := false }

/-- `ResetCongestionSignals` (§5.5.10.3). -/
def resetCongestionSignals (s : Sender) : Sender :=
  { s with model.isLossInRound := false, model.lossEventsInRound := 0, model.bwLatest := 0, model.inflightLatest := 0 }

/-- `ResetShortTermModel` (§5.5.10.3). -/
def resetShortTermModel (s : Sender) : Sender :=
  { s with model.bwShortterm := inf, model.inflightShortterm := inf }

/-! ## Transitions -/

/-- `PickProbeWait` (§5.3.3.8.3). The `n`-th pair of draws of a flow is a function of the seed, the flow and `n`. -/
def pickProbeWait (s : Sender) : Sender :=
  let n := s.model.picks
  { s with
    model.roundsSinceProbeUp := SpraySpec.hashWords s.seed tagRounds [s.key, n] % 2
    model.bwProbeWait := 2 * second + SpraySpec.hashWords s.seed tagWait [s.key, n] % second
    model.picks := n + 1 }

/-- `EnterDrain` (§5.3.2). -/
def enterDrain (s : Sender) : Sender := { s with model.phase := .drain, model.drainStartRound := s.model.roundCount }

/-- `StartProbeBW_DOWN` (§5.3.3.9). `EnterProbeBW` is the same, because the gains follow from the state. -/
def startDown (s : Sender) (now : ℕ) : Sender :=
  let s := s.resetCongestionSignals
  let s := pickProbeWait { s with model.probeUpAckedPerInc := inf }
  let s := startRound { s with model.cycleStamp := now, model.isBwProbeStopping := true }
  { s with model.phase := .down }

/-- `StartProbeBW_CRUISE`. -/
def startCruise (s : Sender) : Sender := { s with model.phase := .cruise }

/-- `StartProbeBW_REFILL`. -/
def startRefill (s : Sender) : Sender :=
  let s := s.resetShortTermModel
  let s := startRound { s with model.bwProbeUpRounds := 0, model.bwProbeUpAcked := 0,
                               model.prevProbePrecautionary := false, model.isBwProbeStopping := false }
  { s with model.phase := .refill }

/-- `RaiseInflightLongtermSlope`. -/
def raiseSlope (s : Sender) : Sender :=
  let growth := 2 ^ s.model.bwProbeUpRounds
  { s with model.bwProbeUpRounds := min (s.model.bwProbeUpRounds + 1) 30
           model.probeUpAckedPerInc := max (s.cwnd / growth) s.smss }

/-- `StartProbeBW_UP`. -/
def startUp (s : Sender) (rs : Sample) : Sender :=
  let s := (s.startRound.resetFullBw rs.rate)
  raiseSlope { s with model.phase := .up }

/-! ## The rate sample (§4.1.2.3) -/

/-- `UpdateRateSample(P)` for a packet that this ACK acknowledges and no ACK before it did. -/
def updateRateSample (c : Conn) (rs : Sample) (now : ℕ) (p : Packet) : Conn × Sample :=
  let newest := p.sendTime > c.firstSendTime ∨ (p.sendTime = c.firstSendTime ∧ p.stop > rs.lastAckedId)
  let rs := { rs with newlyAcked := rs.newlyAcked + p.size }
  let c := { c with delivered := c.delivered + p.size, deliveredTime := now,
                    inflight := if p.inFlight then c.inflight - p.size else c.inflight }
  if !rs.hasData ∨ newest then
    ({ c with firstSendTime := p.sendTime },
     { rs with hasData := true, priorDelivered := p.delivered, priorTime := p.deliveredTime, priorLost := p.lost,
               txInFlight := p.txInFlight, appLimited := p.appLimited, sendElapsed := p.sendTime - p.firstSendTime,
               ackElapsed := now - p.deliveredTime, lastAckedId := p.stop })
  else (c, rs)

/-- `GenerateRateSample`. RS.lost counts what was marked as lost up to and including this ACK. The rate is rounded
down. -/
def generateRateSample (s : Sender) (rs : Sample) : Sender × Sample :=
  let s := if s.conn.appLimited ≠ 0 ∧ s.conn.delivered > s.conn.appLimited then { s with conn.appLimited := 0 } else s
  if !rs.hasData then (s, rs)
  else
    let rs := { rs with interval := max rs.sendElapsed rs.ackElapsed, delivered := s.conn.delivered - rs.priorDelivered,
                        lost := s.conn.lost - rs.priorLost }
    if rs.interval < s.conn.minRtt ∨ rs.interval = 0 then (s, rs)
    else (s, { rs with rate := rs.delivered * second / rs.interval })

/-! ## Loss (§5.5.10.2) -/

/-- `IsInflightTooHigh` with BBR.LossThresh = 2%: exact. C.has_selective_acks is true. -/
def isInflightTooHigh (lost txInFlight : ℕ) : Bool := decide (2 * txInFlight < 100 * lost)

/-- `InflightAtLoss`. With `x` the volume before this packet and `l` the loss before it, the draft computes
`x + (0.02 * x - l) / 0.98`, and that is `(x - l) / 0.98`. It is rounded down, and 0 if `l` is greater than `x`. -/
def inflightAtLoss (txInFlight lost size : ℕ) : ℕ := 100 * ((txInFlight - size) - (lost - size)) / 98

/-- `HandleInflightTooHigh`, with BBR.Beta = 0.7. The arguments are the fields of the sample that it reads. -/
def handleInflightTooHigh (s : Sender) (txInFlight : ℕ) (appLimited : Bool) (now : ℕ) : Sender :=
  let s := { s with model.prevProbeTooHigh := true, model.checkProbeLoss := false }
  let s := if appLimited then s
    else { s with model.inflightLongterm := max txInFlight (7 * s.targetInflight / 10) }
  if s.model.phase = .up then s.startDown now else s

/-- `NoteLoss`. `SaveStateUponLoss` saves only the window, because no recovery is ever found to be spurious. -/
def noteLoss (s : Sender) : Sender :=
  let s := if s.model.isLossInRound then s
    else saveCwnd { s with model.lossRoundDelivered := s.conn.delivered }
  { s with model.isLossInRound := true, model.lossEventsInRound := s.model.lossEventsInRound + 1 }

/-- The packet `p` is marked as lost: C.lost and C.inflight, then `HandleLostPacket(P)`. The sample of the ACK stays as it
is. -/
def handleLostPacket (now : ℕ) (s : Sender) (p : Packet) : Sender :=
  let s := { s with conn.lost := s.conn.lost + p.size, conn.inflight := s.conn.inflight - p.size }
  let s := s.noteLoss
  if !s.model.checkProbeLoss then s
  else
    let lost := s.conn.lost - p.lost
    if isInflightTooHigh lost p.txInFlight then
      s.handleInflightTooHigh (inflightAtLoss p.txInFlight lost p.size) p.appLimited now
    else s

/-- Mark the packets that satisfy `q` and are in flight as lost, in ascending order. -/
def markLost (s : Sender) (q : Packet → Bool) (now : ℕ) : Sender :=
  let new := fun p : Packet => p.inFlight && q p
  let victims := s.packets.filter new
  let s := { s with packets := s.packets.map fun p => if new p then { p with isLost := true } else p }
  victims.foldl (handleLostPacket now) s

/-! ## The steps of `UpdateModelAndState` (§5.2.3), in this order -/

/-- `UpdateLatestDeliverySignals` (§5.5.10.3). -/
def updateLatestDeliverySignals (s : Sender) (rs : Sample) : Sender :=
  let s := { s with model.lossRoundStart := false, model.bwLatest := max s.model.bwLatest rs.rate
                    model.inflightLatest := max s.model.inflightLatest rs.delivered }
  if rs.hasData ∧ rs.priorDelivered ≥ s.model.lossRoundDelivered then
    { s with model.lossRoundDelivered := s.conn.delivered, model.lossRoundStart := true }
  else s

/-- `UpdateRound` (§5.5.1). P is the packet of the sample. -/
def updateRound (s : Sender) (rs : Sample) : Sender :=
  if rs.hasData ∧ rs.priorDelivered ≥ s.model.nextRoundDelivered then
    { s.startRound with model.roundCount := s.model.roundCount + 1
                        model.roundsSinceProbeUp := s.model.roundsSinceProbeUp + 1, model.roundStart := true }
  else { s with model.roundStart := false }

/-- `UpdateMaxBw` (§5.5.5). The window is the present ProbeBW cycle and the one before it. -/
def updateMaxBw (s : Sender) (rs : Sample) : Sender :=
  let s := s.updateRound rs
  if rs.rate > 0 ∧ (rs.rate ≥ s.model.maxBw ∨ !rs.appLimited) then
    let current := max s.model.bwCurrent rs.rate
    { s with model.bwCurrent := current, model.maxBw := max s.model.bwPrevious current }
  else s

/-- `AdvanceMaxBwFilter` (§5.5.6): BBR.cycle_count + 1. BBR.max_bw changes only with the next sample. -/
def advanceMaxBwFilter (s : Sender) : Sender :=
  { s with model.bwPrevious := s.model.bwCurrent, model.bwCurrent := 0 }

/-- `AdaptLowerBoundsFromCongestion`, `InitLowerBounds` and `LossLowerBounds` (§5.5.10.3). -/
def adaptLowerBounds (s : Sender) : Sender :=
  if s.model.phase.probing ∨ !s.model.isLossInRound then s
  else
    let bw := if s.model.bwShortterm = inf then s.model.maxBw else s.model.bwShortterm
    let vol := if s.model.inflightShortterm = inf then s.cwnd else s.model.inflightShortterm
    { s with model.bwShortterm := max s.model.bwLatest (7 * bw / 10)
             model.inflightShortterm := max s.model.inflightLatest (7 * vol / 10) }

/-- `UpdateCongestionSignals` (§5.5.10.3). -/
def updateCongestionSignals (s : Sender) (rs : Sample) : Sender :=
  let s := s.updateMaxBw rs
  if s.model.lossRoundStart then { s.adaptLowerBounds with model.isLossInRound := false } else s

/-- A windowed maximum over `len` round trips, the present one included: put `value` into the round `time`, and forget the
rounds that have left the window. -/
def windowMax (filter : List (ℕ × ℕ)) (time value len : ℕ) : List (ℕ × ℕ) :=
  match filter.filter fun e => decide (time < e.1 + len) with
  | (t, v) :: rest => if t = time then (t, max v value) :: rest else (time, value) :: (t, v) :: rest
  | [] => [(time, value)]

/-- `UpdateACKAggregation` (§5.5.9). BBR.bw is that of the ACK before. The expected volume is rounded down, which does not
change the comparison, because the other side is an integer. -/
def updateAckAggregation (s : Sender) (rs : Sample) (now : ℕ) : Sender :=
  let expected := s.model.bw * (now - s.model.extraAckedStart) / second
  let below := s.model.extraAckedDelivered ≤ expected
  let start := if below then now else s.model.extraAckedStart
  let expected := if below then 0 else expected
  let delivered := (if below then 0 else s.model.extraAckedDelivered) + rs.newlyAcked
  let extra := min (delivered - expected) s.cwnd
  let filter := windowMax s.model.extraAckedFilter s.model.roundCount extra
    (if s.model.fullBwReached then extraAckedFilterLen else 1)
  { s with model.extraAckedStart := start, model.extraAckedDelivered := delivered, model.extraAckedFilter := filter
           model.extraAcked := filter.foldl (fun m e => max m e.2) 0 }

/-- `CheckFullBWReached` (§5.3.1.2). "Less than 25 percent" is `4 * new < 5 * old`: exact. -/
def checkFullBwReached (s : Sender) (rs : Sample) : Sender :=
  if s.model.fullBwNow ∨ !s.model.roundStart ∨ rs.appLimited then s
  else if 4 * rs.rate ≥ 5 * s.model.fullBw then s.resetFullBw rs.rate
  else
    let count := s.model.fullBwCount + 1
    let full := decide (count ≥ 3)
    { s with model.fullBwCount := count, model.fullBwNow := full, model.fullBwReached := s.model.fullBwReached || full }

/-- `CheckStartupHighLoss` (§5.3.1.3). -/
def checkStartupHighLoss (s : Sender) (rs : Sample) : Sender :=
  if s.model.fullBwReached ∨ !s.model.lossRoundStart ∨ !s.inLossRecovery then s
  else if s.model.lossEventsInRound < startupFullLossCnt then s
  else if !isInflightTooHigh rs.lost rs.txInFlight then s
  else { s with model.fullBwReached := true, model.inflightLongterm := max s.bdp s.model.inflightLatest }

/-- `CheckStartupDone` (§5.3.1.1). -/
def checkStartupDone (s : Sender) (rs : Sample) : Sender :=
  let s := s.checkStartupHighLoss rs
  if s.model.phase = .startup ∧ s.model.fullBwReached then s.enterDrain else s

/-- `CheckDrainDone` (§5.3.2). -/
def checkDrainDone (s : Sender) (now : ℕ) : Sender :=
  if s.model.phase = .drain ∧
      (s.conn.inflight ≤ s.inflightFor s.model.bw 100 ∨ s.model.roundCount > s.model.drainStartRound + 3) then
    s.startDown now
  else s

/-- `ProbeInflightLongtermUpward` (§5.3.3.9). -/
def probeInflightLongtermUpward (s : Sender) (rs : Sample) : Sender :=
  if !s.isCwndLimited ∨ s.cwnd < s.model.inflightLongterm then s
  else
    let acked := s.model.bwProbeUpAcked + rs.newlyAcked
    let delta := acked / s.model.probeUpAckedPerInc
    let s := { s with model.bwProbeUpAcked := acked - delta * s.model.probeUpAckedPerInc
                      model.inflightLongterm := s.model.inflightLongterm + delta * s.smss }
    if s.model.roundStart then s.raiseSlope else s

/-- `AdaptLongTermModel` (§5.3.3.9). The Boolean says that it decided a transition. -/
def adaptLongTermModel (s : Sender) (rs : Sample) : Sender × Bool :=
  let ending := s.model.isBwProbeStopping ∧ s.model.roundStart
  let s := if ending then { s with model.checkProbeLoss := false, model.isBwProbeStopping := false } else s
  let s := if ending ∧ s.model.phase.inProbeBw ∧ !rs.appLimited then s.advanceMaxBwFilter else s
  if ending ∧ s.model.phase.inProbeBw ∧ s.model.prevProbePrecautionary ∧ !s.model.prevProbeTooHigh then
    (s.startRefill, true)
  else if isInflightTooHigh rs.lost rs.txInFlight ∨ s.model.inflightLongterm = inf then (s, false)
  else
    let s := { s with model.inflightLongterm := max s.model.inflightLongterm rs.txInFlight }
    (if s.model.phase = .up then s.probeInflightLongtermUpward rs else s, false)

/-- `IsTimeToProbeBW` with `HasElapsedInPhase` and `IsRenoCoexistenceProbeTime` (§5.3.3.8.3). The number of round trips is
`TargetInflight()` in segments, rounded up. -/
def isTimeToProbeBw (s : Sender) (now : ℕ) : Bool :=
  decide (now > s.model.cycleStamp + s.model.bwProbeWait ∨
    s.model.roundsSinceProbeUp ≥ min (divUp s.targetInflight s.smss) maxProbeRounds)

/-- `IsTimeToCruise` (§5.3.3.9). -/
def isTimeToCruise (s : Sender) : Bool :=
  decide (s.conn.inflight ≤ s.inflightWithHeadroom ∧ s.conn.inflight ≤ s.inflightFor s.model.maxBw 100)

/-- `IsTimeToGoDown` (§5.3.3.9). `found` is C.inflight as the ACK found it, and C.inflight has reached the limit if one more
segment would exceed it. -/
def isTimeToGoDown (s : Sender) (rs : Sample) (found : ℕ) : Sender × Bool :=
  if s.model.prevProbeTooHigh ∧ found + s.smss > s.model.inflightLongterm then
    ({ s with model.prevProbePrecautionary := true }, true)
  else if s.isCwndLimited ∧ s.cwnd ≥ s.model.inflightLongterm then (s.resetFullBw rs.rate, false)
  else (s, s.model.fullBwNow)

/-- `UpdateProbeBWCyclePhase` (§5.3.3.9), on an ACK that acknowledges new data. -/
def updateProbeBwCyclePhase (s : Sender) (rs : Sample) (found now : ℕ) : Sender :=
  if !rs.hasData ∨ !s.model.fullBwReached then s
  else
    let (s, decided) := s.adaptLongTermModel rs
    if decided then s
    else match s.model.phase with
      | .down => if s.isTimeToProbeBw now then s.startRefill else if s.isTimeToCruise then s.startCruise else s
      | .cruise => if s.isTimeToProbeBw now then s.startRefill else s
      | .refill => if s.model.roundStart then startUp { s with model.checkProbeLoss := true } rs else s
      | .up =>
        let (s, go) := s.isTimeToGoDown rs found
        if go then startDown { s with model.prevProbeTooHigh := false } now else s
      | _ => s

/-- `UpdateMinRTT` (§5.3.4.3). -/
def updateMinRtt (s : Sender) (rs : Sample) (now : ℕ) : Sender :=
  let expired := decide (now > s.model.minRttStamp + minRttFilterLen)
  let s := { s with model.minRttExpired := expired }
  let s := if expired then { s with model.probeRttCwnd := s.bdpMultiple s.model.bw 50 } else s
  match rs.rtt with
  | some r => if r < s.model.minRtt ∨ expired then { s with model.minRtt := r, model.minRttStamp := now } else s
  | none => s

/-- `ProbeRTTCwnd` (§5.6.4.5). -/
def probeRttCwndNow (s : Sender) : ℕ :=
  max (min (s.bdpMultiple s.model.bw 50) s.model.probeRttCwnd) s.minPipeCwnd

/-- `ExitProbeRTT` (§5.3.4.4). -/
def exitProbeRtt (s : Sender) (now : ℕ) : Sender :=
  let s := s.resetShortTermModel
  if s.model.fullBwReached then (s.startDown now).startCruise else { s with model.phase := .startup }

/-- `CheckProbeRTTDone` (§5.3.4.3). -/
def checkProbeRttDone (s : Sender) (now : ℕ) : Sender :=
  match s.model.probeRttDoneStamp with
  | some t => if now > t then (restoreCwnd { s with model.minRttStamp := now }).exitProbeRtt now else s
  | none => s

/-- `HandleProbeRTT` (§5.3.4.3). -/
def handleProbeRtt (s : Sender) (now : ℕ) : Sender :=
  let s := s.markAppLimited
  match s.model.probeRttDoneStamp with
  | none =>
    if s.conn.inflight ≤ s.probeRttCwndNow then
      startRound { s with model.probeRttDoneStamp := some (now + probeRttDuration), model.probeRttRoundDone := false }
    else s
  | some _ =>
    let s := if s.model.roundStart then { s with model.probeRttRoundDone := true } else s
    if s.model.probeRttRoundDone then s.checkProbeRttDone now else s

/-- `CheckProbeRTT` with `EnterProbeRTT` (§5.3.4.3). -/
def checkProbeRtt (s : Sender) (rs : Sample) (now : ℕ) : Sender :=
  let s :=
    if s.model.phase ≠ .probeRtt ∧ s.model.minRttExpired ∧ !s.model.idleRestart then
      let s := s.saveCwnd
      startRound { s with model.phase := .probeRtt, model.probeRttDoneStamp := none, model.isBwProbeStopping := true }
    else s
  let s := if s.model.phase = .probeRtt then s.handleProbeRtt now else s
  if rs.delivered > 0 then { s with model.idleRestart := false } else s

/-- `AdvanceLatestDeliverySignals` (§5.5.10.3). -/
def advanceLatestDeliverySignals (s : Sender) (rs : Sample) : Sender :=
  if s.model.lossRoundStart then
    { s with model.bwLatest := rs.rate, model.inflightLatest := rs.delivered, model.lossEventsInRound := 0 }
  else s

/-- `BoundBWForModel` (§5.5.10.3). -/
def boundBwForModel (s : Sender) : Sender := { s with model.bw := min s.model.maxBw s.model.bwShortterm }

/-- `UpdateModelAndState`. `found` is C.inflight as the ACK found it. -/
def updateModelAndState (s : Sender) (rs : Sample) (found now : ℕ) : Sender :=
  let s := s.updateLatestDeliverySignals rs
  let s := s.updateCongestionSignals rs
  let s := s.updateAckAggregation rs now
  let s := s.checkFullBwReached rs
  let s := s.checkStartupDone rs
  let s := s.checkDrainDone now
  let s := s.updateProbeBwCyclePhase rs found now
  let s := s.updateMinRtt rs now
  let s := s.checkProbeRtt rs now
  let s := s.advanceLatestDeliverySignals rs
  s.boundBwForModel

/-! ## The control parameters (§5.6) -/

/-- `InitPacingRate` (§5.6.2) for the RTT `rtt`. -/
def initPacingRate (s : Sender) (rtt : ℕ) : Sender :=
  { s with conn.pacingRate := 277 * (s.initialCwnd * second) / (100 * rtt) }

/-- `SetPacingRateWithGain` (§5.6.2) for a gain in hundredths. One division, rounded down, and at least 1 byte per
second. -/
def setPacingRateWithGain (s : Sender) (gain : ℕ) : Sender :=
  let rate := max 1 (gain * s.model.bw * (100 - pacingMargin) / 10000)
  if s.model.fullBwReached ∨ rate > s.conn.pacingRate then { s with conn.pacingRate := rate } else s

/-- `SetSendQuantum` (§5.6.3). -/
def setSendQuantum (s : Sender) : Sender :=
  { s with conn.sendQuantum := max (min (s.conn.pacingRate * milli / second) maxQuantum) (2 * s.smss) }

/-- `BoundCwndForModel` (§5.6.4.7). -/
def boundCwndForModel (s : Sender) : Sender :=
  let cap := match s.model.phase with
    | .down | .refill | .up => s.model.inflightLongterm
    | .cruise | .probeRtt => s.inflightWithHeadroom
    | .startup | .drain => inf
  s.setCwnd (min s.cwnd (max (min cap s.model.inflightShortterm) s.minPipeCwnd))

/-- `SetCwnd` (§5.6.4.6), with `UpdateMaxInflight` and `BoundCwndForProbeRTT`. -/
def updateCwnd (s : Sender) (rs : Sample) : Sender :=
  let maxInflight := s.quantizationBudget (s.bdpMultiple s.model.bw s.model.phase.cwndGain + s.model.extraAcked)
  let w :=
    if s.model.fullBwReached then min (s.cwnd + rs.newlyAcked) maxInflight
    else if s.cwnd < maxInflight ∨ s.conn.delivered < s.initialCwnd then s.cwnd + rs.newlyAcked
    else s.cwnd
  let w := max w s.minPipeCwnd
  boundCwndForModel (s.setCwnd (if s.model.phase = .probeRtt then min w s.probeRttCwndNow else w))

/-- **`UpdateOnACK`** (§5.2.3), after the deliveries, the losses and the recovery of this ACK. If no RTT was known, the first
sample sets the first pacing rate again (§5.6.2: "the initial C.srtt after the first non-zero RTT sample"). -/
def updateOnAck (s : Sender) (rs : Sample) (found now : ℕ) : Sender :=
  let (s, rs) := s.generateRateSample rs
  let first := s.model.minRtt = inf
  let s := s.updateModelAndState rs found now
  let s := match rs.rtt with
    | some r => if first then s.initPacingRate r else s
    | none => s
  let s := s.setPacingRateWithGain s.model.phase.pacingGain
  let s := s.setSendQuantum
  s.updateCwnd rs

/-! ## Sending -/

/-- The segment that the sender would send next. In a recovery and after a timeout `Proof/Sack` chooses it, and otherwise it
is new data. It is always one whole packet: of the rescue segment of RFC 6675, only the last packet is sent. -/
def next (s : Sender) : Option (SackSpec.Sender × Segment) :=
  let pick := match s.tcp.mode with
    | .recovery => s.tcp.nextSeg
    | .afterTimeout => s.tcp.nextHole
    | .ordinary => s.tcp.sendNew
  pick.map fun (t, g) =>
    let stop := g.start + g.size
    let start := (stop - 1) / s.smss * s.smss
    (t, ⟨start, stop - start, g.again⟩)

/-- There is room for a whole segment: C.inflight will not exceed C.cwnd. -/
def room (s : Sender) : Bool := decide (s.conn.inflight + s.smss ≤ s.cwnd)

/-- The first whole nanosecond at which pacing lets the next packet leave. -/
def due (s : Sender) : ℕ := divUp s.conn.nextSend tick

/-- **When the sender acts next without an ACK**: the time of the next departure, if there is a segment and room for it. A
time that has passed means "now". -/
def departure (s : Sender) : Option ℕ := if s.next.isSome ∧ s.room then some s.due else none

/-- `HandleRestartFromIdle` (§5.4.1), before each transmission. -/
def handleRestartFromIdle (s : Sender) (now : ℕ) : Sender :=
  if s.conn.inflight = 0 ∧ s.conn.appLimited ≠ 0 then
    let s := { s with model.idleRestart := true, model.extraAckedStart := now }
    if s.model.phase.inProbeBw then s.setPacingRateWithGain 100
    else if s.model.phase = .probeRtt then s.checkProbeRttDone now
    else s
  else s

/-- The clock of the pacer after a packet of `size` that leaves at `now` (§5.6.2). A packet that waited for its time
continues from that time, with its fraction of a nanosecond. The delay is rounded up, and is at least 1 ns. -/
def nextSendAfter (s : Sender) (size now : ℕ) : ℕ :=
  (if s.due < now then now * tick else s.conn.nextSend) + max tick (divUp (size * second * tick) s.conn.pacingRate)

/-- Put a packet in its place, instead of its earlier state if there is one. -/
def record (p : Packet) (ps : List Packet) : List Packet :=
  (ps.filter fun q => decide (q.start < p.start)) ++ p :: ps.filter fun q => decide (p.start < q.start)

/-- Send the segment `g` at `now`: `OnTransmit` (§5.2.2), then the pacer, then `OnPacketSent` (§4.1.2.2). The clocks restart
if nothing was in flight before this packet, and P.tx_in_flight includes it. Octets that are still in flight are not counted
twice. -/
def transmit (s : Sender) (t : SackSpec.Sender) (g : Segment) (now : ℕ) : Sender :=
  let s := s.handleRestartFromIdle now
  let s := { s with conn.nextSend := s.nextSendAfter g.size now }
  let c := if s.conn.inflight = 0 then { s.conn with firstSendTime := now, deliveredTime := now } else s.conn
  let counted := s.packets.any fun p => decide (p.start = g.start) && p.inFlight
  let c := { c with inflight := if counted then c.inflight else c.inflight + g.size }
  let p : Packet :=
    { start := g.start, stop := g.start + g.size, sendTime := now, firstSendTime := c.firstSendTime,
      deliveredTime := c.deliveredTime, delivered := c.delivered, lost := c.lost, txInFlight := c.inflight,
      appLimited := decide (c.appLimited ≠ 0), again := g.again }
  { s with tcp := { t with control := s.tcp.control }, packets := record p s.packets, conn := c }

/-- Send one segment if there is one, the window has room and its time has come. If there is no room for another one then,
the window is fully used. At most one segment leaves, because the next one is due at least 1 ns later. -/
def act (s : Sender) (now : ℕ) : Sender × List Segment :=
  let (s, out) := match s.next with
    | some (t, g) => if s.room ∧ s.due ≤ now then (s.transmit t g now, [g]) else (s, [])
    | none => (s, [])
  (if s.room then s else { s with conn.cwndLimited := s.conn.delivered + s.conn.inflight }, out)

/-- `act`, and then the retransmission timer (`SackSpec.Sender.setTimer`). -/
def finish (s : Sender) (now : ℕ) (restart : Bool) : Sender × List Segment :=
  let (s, out) := s.act now
  ({ s with tcp := s.tcp.setTimer now restart out }, out)

/-! ## Events -/

/-- **The flow starts** at `now` with `total` octets: `OnInit` (§5.2.1). `srtt` is C.srtt if an RTT is known before the first
packet, as after a handshake; otherwise the first pacing rate is that of an RTT of 1 ms. -/
def begin (seed key smss total : ℕ) (srtt : Option ℕ) (now : ℕ) : Sender × List Segment :=
  let tcp : SackSpec.Sender :=
    { total, una := 0, nxt := 0, sacked := [], highRxt := 0, rescue := 0, limited := 0, byTimer := 0, marked := 0,
      control := .reno { TcpSpec.Reno.initial smss with phase := .avoidance }, est := ⟨0, 0⟩,
      rto := TcpSpec.initialRto, timer := none }
  let known := srtt.getD inf
  let s : Sender := { seed, key, tcp, conn := { minRtt := known },
                      model := { minRtt := known, minRttStamp := now, extraAckedStart := now } }
  let s := s.setCwnd s.initialCwnd
  finish (s.initPacingRate (srtt.getD milli)).setSendQuantum now false

/-- **Pacing lets the next packet leave.** At any other time nothing happens, so a tick that became stale does no harm. -/
def onTick (s : Sender) (now : ℕ) : Sender × List Segment :=
  if s.departure = some now then s.finish now false else (s, [])

/-- The fast recovery of RFC 6675 starts: `OnEnterFastRecovery` (§5.6.4.4), RecoveryPoint = HighData, and `nextSeg` begins at
SND.UNA. The window does not change. -/
def enterRecovery (s : Sender) : Sender :=
  let s := s.saveCwnd
  let first := s.tcp.upTo ((s.tcp.unsacked s.tcp.una).getD (s.tcp.una, s.tcp.nxt))
  let s := s.withReno fun r => { r with phase := .recovery, recover := s.tcp.nxt }
  { s with tcp.highRxt := s.tcp.una, tcp.rescue := first.2 }

/-- **An ACK arrives.** In this order:

1. `CheckIfApplicationLimited` (§4.1.2.4: "At the beginning of ACK processing").
2. The scoreboard (RFC 6675, Update), and `UpdateRateSample` for each packet that is acknowledged for the first time.
3. The RTT sample: the time since the segment left that caused this ACK. An ACK that advances SND.UNA sets the timeout.
4. A recovery ends when SND.UNA reaches RecoveryPoint: `RestoreCwnd`.
5. Every packet in flight that `IsLost` of RFC 6675 now covers is marked as lost: `HandleLostPacket`. A packet that was sent
   again is left out, because RFC 6675 cannot see its loss.
6. A recovery starts if this ACK reports new octets above SND.UNA, SND.UNA is lost, and there is no recovery.
7. `UpdateOnACK`.
8. The next segment leaves, if pacing and the window allow it now. -/
def onAck (s : Sender) (ack : Ack) (now : ℕ) : Sender × List Segment :=
  let s := s.checkAppLimited
  let found := s.conn.inflight
  let before := s.tcp.mode
  let una := max s.tcp.una (min ack.edge s.tcp.nxt)
  let advanced := decide (s.tcp.una < una)
  let sacked := update una s.tcp.nxt s.tcp.sacked ack.blocks
  let isNew := decide (octets (beyond una s.tcp.sacked) < octets sacked)
  let arrived := fun p : Packet =>
    !p.isDelivered && (decide (p.stop ≤ una) || sacked.any fun r => decide (r.1 ≤ p.start ∧ p.stop ≤ r.2))
  let (conn, rs) := (s.packets.filter arrived).foldl (fun (c, rs) p => updateRateSample c rs now p) (s.conn, {})
  let sample := max (now - ack.echo) 1
  let rs := { rs with rtt := if rs.hasData then some sample else none }
  let conn := { conn with minRtt := if rs.hasData then min conn.minRtt sample else conn.minRtt }
  let est := if advanced then s.tcp.est.sample sample else s.tcp.est
  let packets := (s.packets.map fun p => if arrived p then { p with isDelivered := true } else p).filter
    fun p => decide (una < p.stop)
  let s := { s with conn, packets
                    tcp := { s.tcp with una, sacked, est, rto := if advanced then est.rto else s.tcp.rto } }
  let s := if before ≠ .ordinary ∧ s.tcp.control.recover ≤ una then
      restoreCwnd (s.withReno fun r => { r with phase := .avoidance })
    else s
  let s := s.markLost (fun p => !p.again && isLost s.smss s.tcp.sacked p.start) now
  let s := if before ≠ .recovery ∧ s.tcp.mode = .ordinary ∧ isNew ∧ isLost s.smss s.tcp.sacked una then s.enterRecovery
    else s
  (s.updateOnAck rs found now).finish now advanced

/-- **The retransmission timer expires** (RFC 6675 §5.1, `OnEnterRTO` in §5.6.4.4). An expiry that is not that of the present
timer does nothing.

1. `CheckIfApplicationLimited`.
2. Every packet in flight is marked as lost: `HandleLostPacket` for each, in ascending order.
3. `SaveCwnd`, and a window of one segment beyond C.inflight, which is 0 now.
4. As in `Proof/Sack`: the scoreboard is empty, RecoveryPoint is HighData, any fast recovery has ended, the timeout doubles,
   and the first segment to send is the one at SND.UNA.
5. It leaves as soon as pacing allows. -/
def onTimeout (s : Sender) (now : ℕ) : Sender × List Segment :=
  if s.tcp.timer ≠ some now then (s, []) else
  let s := s.checkAppLimited
  let s := s.markLost (fun _ => true) now
  let s := s.saveCwnd
  let s := s.setCwnd (s.conn.inflight + s.smss)
  let s := s.withReno fun r => { r with phase := .slowStart, recover := s.tcp.nxt }
  let s := { s with tcp.sacked := [], tcp.highRxt := s.tcp.una, tcp.rto := TcpSpec.backoff s.tcp.rto }
  s.finish now true

end Sender

end BbrSpec
