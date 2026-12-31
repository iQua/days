import Proof.Bbr.Spec

/-!
# BBR version 3: worked cases

Each case was computed by hand from the text of draft-ietf-ccwg-bbr-07. SMSS is 1000 octets, times are nanoseconds, and
`ms` is a millisecond. The cases are test vectors for each implementation.
-/

namespace BbrSpec.Examples

open SackSpec (Ack Segment Mode isLost)
open BbrSpec.Sender (isInflightTooHigh inflightAtLoss windowMax)

abbrev ms : ℕ := 1000000

/-! ## 1. Rounding -/

/-- The volume that arrives in exactly `min_rtt` gives a rate, and rate times `min_rtt` gives the same volume again: the
rounding down of the rate and the rounding up of the product cancel, for every `min_rtt` of up to 1 s. -/
theorem bdp_exact (volume rtt : ℕ) (h : 0 < rtt) (h' : rtt ≤ second) :
    divUp (volume * second / rtt * rtt) second = volume := by
  have e := Nat.div_add_mod (volume * second) rtt
  have m := Nat.mod_lt (volume * second) h
  rw [Nat.mul_comm rtt] at e
  generalize volume * second / rtt * rtt = x at e
  unfold divUp
  unfold second at *
  omega

/-- 3000 octets in 7 ms are 428571.4 bytes per second. 428571 * 7 ms are 2999.997 octets: rounded down, the BDP would be one
octet less than what arrived. -/
example : (3000 * second / (7 * ms), 428571 * (7 * ms) / second, divUp (428571 * (7 * ms)) second) = (428571, 2999, 3000) := by
  decide

/-- 2% of 100000 octets are 2000. A loss of 2000 is not above the threshold, and 2001 is. -/
example : isInflightTooHigh 2000 100000 = false := by decide
example : isInflightTooHigh 2001 100000 = true := by decide
/-- Without loss the test fails, also for a sample that is empty. -/
example : isInflightTooHigh 0 0 = false := by decide
/-- One lost segment is above 2% as long as less than 50 segments were in flight. -/
example : isInflightTooHigh 1000 50000 = false := by decide
example : isInflightTooHigh 1000 49999 = true := by decide

/-- InflightAtLoss: 100000 in flight with this packet, 3000 lost with it. inflight_prev = 99000, lost_prev = 2000, and
lost_prefix = (1980 - 2000) / 0.98 = -20.4. So 98979.6, rounded down. The prefix is negative here. -/
example : inflightAtLoss 100000 3000 1000 = 98979 := by decide
/-- The first loss: inflight_prev = 9000, lost_prev = 0, lost_prefix = 180 / 0.98 = 183.7. -/
example : inflightAtLoss 10000 1000 1000 = 9183 := by decide
/-- More was lost before than was in flight before: 0. -/
example : inflightAtLoss 2000 5000 1000 = 0 := by decide

/-- The tags are ASCII. -/
example : tagRounds = "BBR_RNDS".toList.foldl (fun n c => n * 256 + c.toNat) 0 := by decide
example : tagWait = "BBR_WAIT".toList.foldl (fun n c => n * 256 + c.toNat) 0 := by decide

/-! ## 2. The start, and pacing

An RTT of 27.7 ms is known, so the first pacing rate is 2.77 * 10000 / 27.7 ms = 1000000 bytes per second, which is 1 ms for
a packet. -/

/-- What happens to a sender. -/
inductive Event
  | ack (edge : ℕ) (blocks : List (ℕ × ℕ)) (echo now : ℕ)
  | tick (now : ℕ)
  | timeout (now : ℕ)

def step (s : Sender) : Event → Sender × List Segment
  | .ack edge blocks echo now => s.onAck ⟨edge, blocks, echo, false, 40⟩ now
  | .tick now => s.onTick now
  | .timeout now => s.onTimeout now

/-- The state after some events. -/
def run (s : Sender) (es : List Event) : Sender := es.foldl (fun s e => (step s e).1) s

/-- What each event sends: the first octet, and whether it was sent before. -/
def sent (s : Sender) : List Event → List (List (ℕ × Bool))
  | [] => []
  | e :: es => (step s e).2.map (fun g => (g.start, g.again)) :: sent (step s e).1 es

def start (total : ℕ) : Sender := (Sender.begin 7 42 1000 total (some 27700000) 0).1

/-- RFC 6928: the initial window is 10 segments of 1000 or 1460 octets, 14600 octets for 4096, and 2 segments for 9000. -/
example : (start 1).initialCwnd = 10000 := by decide +kernel
example : [1460, 4096, 9000].map (fun m => (Sender.begin 7 42 m 1 none 0).1.initialCwnd) = [14600, 14600, 18000] := by
  decide +kernel

/-- 2.77 * 10000 octets in 27.7 ms, and in the 1 ms that is taken if no RTT is known. -/
example : (start 11000).conn.pacingRate = 1000000 := by decide +kernel
example : (Sender.begin 7 42 1000 11000 none 0).1.conn.pacingRate = 27700000 := by decide +kernel

/-- Without a known RTT, the second packet of 4096 octets leaves 101.3 microseconds after the first one: the rate is 40442000
bytes per second. With an RTT of 10 microseconds it is 1.02 microseconds. -/
example : (Sender.begin 7 42 4096 100000 none 0).1.departure = some 101281 := by decide +kernel
example : (Sender.begin 7 42 4096 100000 (some 10000) 0).1.departure = some 1013 := by decide +kernel

/-- The first packet leaves at time 0, and then one leaves every millisecond. The time 0 is a time like any other. -/
example : (Sender.begin 7 42 1000 11000 (some 27700000) 0).2 = [⟨0, 1000, false⟩] := by decide +kernel
example : (start 11000).departure = some ms := by decide +kernel
/-- A tick at any other time does nothing. -/
example : sent (start 11000) [.tick (ms - 1), .tick ms, .tick ms, .tick (2 * ms)] =
    [[], [(1000, false)], [], [(2000, false)]] := by decide +kernel

/-- The pacing clock keeps the fraction. At 3000000 bytes per second a packet takes 333333.33 ns, which is 341333333.33 parts
of 1/1024 ns, rounded up. Three packets that wait for their time leave at 333334, 666667 and 1000001. -/
def third : Sender := let s := start 11000; { s with conn := { s.conn with pacingRate := 3000000, nextSend := 0 } }
example : (third.nextSendAfter 1000 0) = 341333334 := by decide +kernel
example : [341333334, 2 * 341333334, 3 * 341333334].map (divUp · tick) = [333334, 666667, 1000001] := by decide

/-- A packet that is sent later than its time starts a new interval at the time of sending: nothing is made up for. -/
example : third.nextSendAfter 1000 500 = 500 * 1024 + 341333334 := by decide +kernel

/-- A new pacing rate does not move the packet that already waits. -/
example : let s := start 11000
    ({ s with conn := { s.conn with pacingRate := 500000000 } } : Sender).departure = some ms := by decide +kernel

/-! ## 3. One lost packet through the whole sender

11 packets. Packet `k` leaves at `k` ms for `k` up to 9, and then the window of 10 is full. Each ACK comes 30 ms after its
packet. Packet 2 is lost. -/

def ten : List Event := (List.range 9).map fun k => .tick ((k + 1) * ms)
/-- Ten packets are in flight. -/
def full : Sender := run (start 11000) ten

example : (full.conn.inflight, full.cwnd, full.departure, full.tcp.timer) = (10000, 10000, none, some (1000 * ms)) := by
  decide +kernel
/-- The window is full, so the flow is limited by it for the next 10000 octets. -/
example : (full.conn.cwndLimited, full.isCwndLimited) = (10000, true) := by decide +kernel

/-- **The first ACK**, at 30 ms. 1000 octets in 30 ms are 33333 bytes per second. It starts round 1. BBR.bw was 0, so nothing
was expected, and extra_acked is the packet itself. 2.77 * 33333 is less than the present rate, which stays. The window grows
by 1000, because less than InitialCwnd was delivered. Packet 10 leaves at once. -/
def ack0 : Sender := run full [.ack 1000 [] 0 (30 * ms)]
example : (ack0.model.maxBw, ack0.model.bw, ack0.model.roundCount, ack0.model.roundStart, ack0.model.nextRoundDelivered) =
    (33333, 33333, 1, true, 1000) := by decide +kernel
example : (ack0.model.extraAcked, ack0.model.fullBw, ack0.conn.pacingRate, ack0.cwnd) = (1000, 33333, 1000000, 11000) := by
  decide +kernel
/-- The RTT was 30 ms, but 27.7 ms were known. -/
example : (ack0.model.minRtt, ack0.conn.minRtt) = (27700000, 27700000) := by decide +kernel
/-- The packet that it sent: its interval starts at this ACK, and at the send time of packet 0. -/
example : ack0.packets.getLast? = some
    { start := 10000, stop := 11000, sendTime := 30 * ms, firstSendTime := 0, deliveredTime := 30 * ms, delivered := 1000,
      lost := 0, txInFlight := 10000, appLimited := false } := by decide +kernel

/-- Packet 1 at 31 ms: 2000 octets in 31 ms. Every octet was sent and the window has room: the flow is application-limited
until 1000 + 10000 octets are delivered. -/
def ack1 : Sender := run ack0 [.ack 2000 [] ms (31 * ms)]
example : (ack1.model.maxBw, ack1.conn.appLimited, ack1.model.roundStart, ack1.cwnd) = (64516, 11000, false, 12000) := by
  decide +kernel

/-- Packets 3 and 4: 3000 octets in 33 ms, 4000 in 34 ms. 2000 octets above packet 2 are not enough for IsLost. -/
def ack4 : Sender := run ack1 [.ack 2000 [(3000, 4000)] (3 * ms) (33 * ms), .ack 2000 [(3000, 5000)] (4 * ms) (34 * ms)]
example : (ack4.model.maxBw, ack4.conn.lost, ack4.tcp.mode, ack4.cwnd, ack4.conn.inflight) =
    (117647, 0, .ordinary, 14000, 7000) := by decide +kernel

/-- **Packet 5 at 35 ms: packet 2 is lost.** C.inflight goes down by both. The recovery saves the window of 14000 that it
finds, which goes on growing. The loss round ends with the first ACK for a packet that was sent after 5000 octets were
delivered. In Startup, nothing else changes. Packet 2 leaves again at once. -/
def ack5 : Sender := run ack4 [.ack 2000 [(3000, 6000)] (5 * ms) (35 * ms)]
example : sent ack4 [.ack 2000 [(3000, 6000)] (5 * ms) (35 * ms)] = [[(2000, true)]] := by decide +kernel
example : (ack5.conn.lost, ack5.conn.inflight, ack5.tcp.mode, ack5.tcp.control.recover) = (1000, 6000, .recovery, 11000) := by
  decide +kernel
example : (ack5.model.isLossInRound, ack5.model.lossEventsInRound, ack5.model.lossRoundDelivered, ack5.model.priorCwnd,
    ack5.cwnd) = (true, 1, 5000, 14000, 15000) := by decide +kernel
/-- The new state of packet 2. It keeps nothing of the first transmission. -/
example : ack5.packets.head? = some
    { start := 2000, stop := 3000, sendTime := 35 * ms, firstSendTime := 5 * ms, deliveredTime := 35 * ms, delivered := 5000,
      lost := 1000, txInFlight := 6000, appLimited := true, again := true } := by decide +kernel

/-- Packets 6 to 9 at 36 to 39 ms, and packet 10 at 60 ms. -/
def rest : List Event :=
  [.ack 2000 [(3000, 7000)] (6 * ms) (36 * ms), .ack 2000 [(3000, 8000)] (7 * ms) (37 * ms),
   .ack 2000 [(3000, 9000)] (8 * ms) (38 * ms), .ack 2000 [(3000, 10000)] (9 * ms) (39 * ms),
   .ack 2000 [(3000, 11000)] (30 * ms) (60 * ms)]
def ack10 : Sender := run ack5 rest
/-- Nothing more is sent, and packet 2 is not marked again, although the scoreboard still calls it lost. -/
example : sent ack5 rest = [[], [], [], [], []] := by decide +kernel
example : (ack10.conn.lost, ack10.conn.inflight) = (1000, 1000) := by decide +kernel
/-- Packet 10: 10000 - 1000 octets in 30 ms. It was sent after the first round ended, so it ends round 2. -/
example : (ack10.model.maxBw, ack10.model.roundCount, ack10.model.nextRoundDelivered) = (300000, 2, 10000) := by
  decide +kernel

/-- **The packet that was sent again arrives**, at 65 ms: 6000 octets in 30 ms, application-limited and below max_bw, so
left out. The recovery ends, the loss round ends, and the timer stops. -/
def done : Sender := run ack10 [.ack 11000 [] (35 * ms) (65 * ms)]
example : (done.tcp.mode, done.conn.delivered, done.conn.inflight, done.packets, done.tcp.timer) =
    (.ordinary, 11000, 0, [], none) := by decide +kernel
example : (done.model.lossRoundStart, done.model.isLossInRound, done.model.maxBw, done.model.bwShortterm, done.model.phase) =
    (true, false, 300000, inf, .startup) := by decide +kernel

/-! ## 4. The packet that was sent again is lost too

RFC 6675 cannot see it. Only the timer finds it: 1 s after the second transmission. -/

example : ack10.tcp.timer = some (1035 * ms) := by decide +kernel
/-- The timer expires. The packet is lost once more, C.cwnd is C.inflight + SMSS = 1000, and the packet leaves for the third
time. The flow had sent all its octets, and nothing is in flight: it restarts from idle, so the clocks restart. -/
def expired : Sender := run ack10 [.timeout (1035 * ms)]
example : sent ack10 [.timeout (1034 * ms), .timeout (1035 * ms)] = [[], [(2000, true)]] := by decide +kernel
example : (expired.conn.lost, expired.conn.inflight, expired.cwnd, expired.tcp.mode, expired.tcp.timer) =
    (2000, 1000, 1000, .afterTimeout, some (3035 * ms)) := by decide +kernel
example : (expired.model.idleRestart, expired.conn.firstSendTime, expired.conn.deliveredTime) =
    (true, 1035 * ms, 1035 * ms) := by decide +kernel
/-- It arrives at 1065 ms: 1000 octets in 30 ms, below max_bw. The window gets back the 20000 that it had before the timeout.
It does not grow: InitialCwnd was delivered, and the window is above 2 * BDP + extra_acked = 16620 + 2000.

The 2000: the restart from idle set the start of the aggregation interval to 1035 ms, but it kept the 10000 octets counted
since 30 ms (§5.4.1). In 30 ms, 9000 octets were expected. 10000 is more, so the interval goes on, and 11000 - 9000 = 2000. -/
example : let s := run expired [.ack 11000 [] (1035 * ms) (1065 * ms)]
    (ack10.cwnd, s.tcp.mode, s.conn.delivered, s.bdp, s.model.extraAcked, s.cwnd, s.model.idleRestart) =
    (20000, Mode.ordinary, 11000, 8310, 2000, 20000, false) := by decide +kernel

/-! ## 5. A timeout while the first packets still arrive

Ten packets are in flight, and their ACKs are late. -/

/-- At 1000 ms all ten are lost. Packet 0 leaves again. -/
def late : Sender := run full [.timeout (1000 * ms)]
example : (late.conn.lost, late.conn.inflight, late.cwnd, late.model.lossEventsInRound, late.model.priorCwnd) =
    (10000, 1000, 1000, 10, 10000) := by decide +kernel
/-- The first transmission of packet 0 is acknowledged 5 ms later. Its RTT is 1005 ms, because the ACK names it. Its rate
would be 1000 octets in 5 ms, but that is less than min_rtt, so there is no rate. The window goes to 4 segments, the least that
BBR has, and packet 1 leaves. -/
def late0 : Sender := run late [.ack 1000 [] 0 (1005 * ms)]
example : (late0.model.maxBw, late0.conn.delivered, late0.cwnd, late0.conn.inflight) = (0, 1000, 4000, 1000) := by
  decide +kernel
example : sent late [.ack 1000 [] 0 (1005 * ms)] = [[(1000, true)]] := by decide +kernel
/-- Packets 1 and 2 of the first transmission: C.inflight goes down only for packets that count as in flight. -/
example : let s := run late0 [.ack 3000 [] (2 * ms) (1005 * ms + 1)]
    (s.conn.delivered, s.conn.inflight, s.conn.lost) = (3000, 0, 10000) := by decide +kernel

/-! ## 6. When a recovery starts -/

/-- Three duplicate ACKs report three packets, and at most one of them is shorter than SMSS. That is more than 2 * SMSS
octets, or three ranges, so IsLost holds without a count of duplicates. Two packets are not enough. -/
example : ([[(1000, 3001)], [(1000, 3000), (4000, 4001)], [(1000, 2000), (3000, 4000), (5000, 5001)]].map
    fun ranges => isLost 1000 ranges 0) = [true, true, true] := by decide
example : ([[(1000, 3000)], [(1000, 2000), (3000, 4000)]].map fun ranges => isLost 1000 ranges 0) = [false, false] := by
  decide

/-! ## 7. The steps of the model

A sender with SMSS 1000, min_rtt 10 ms and bw 10000000 bytes per second, so that the BDP is 100000 octets. -/

def model : Model :=
  { phase := .cruise, maxBw := 10000000, bwCurrent := 10000000, bw := 10000000, minRtt := 10 * ms, fullBwReached := true,
    bwProbeWait := 2500 * ms }

/-- The sender with the model `m`, C.inflight `inflight` and C.cwnd `cwnd`. -/
def sender (m : Model) (inflight cwnd : ℕ) : Sender :=
  let s := (start 1000000000).setCwnd cwnd
  { s with model := m, conn := { s.conn with inflight, minRtt := 10 * ms, pacingRate := 9900000, sendQuantum := 9900 } }

def base : Sender := sender model 100000 200000

example : (base.bdp, base.inflightFor base.model.bw 100, base.targetInflight) = (100000, 100000, 100000) := by decide +kernel

/-- **Volumes.** With the gain of 2 and extra_acked 0 the window is 2 * BDP. In UP it is 2.25 * BDP + 2 * SMSS. -/
example : (base.bdpMultiple 10000000 200, ({ base with model.phase := .up }).quantizationBudget 225000) =
    (200000, 227000) := by decide +kernel
/-- The offload budget of 3 quanta decides on a short path: 3 * 65536 is more than twice a BDP of 50000. -/
example : ({ base with conn.sendQuantum := 65536 }).quantizationBudget 100000 = 196608 := by decide +kernel
/-- 40 Gbps and 10 microseconds: the BDP is 50000, and Drain and DOWN take 196608 for it. -/
example : let s := sender { model with bw := 5000000000, maxBw := 5000000000, minRtt := 10000 } 0 196608
    (s.bdp, ({ s with conn.sendQuantum := 65536 }).inflightFor 5000000000 100) = (50000, 196608) := by decide +kernel
/-- The least offload budget is 6 segments, so MinPipeCwnd never decides here. -/
example : ({ base with conn.sendQuantum := 2000 }).quantizationBudget 0 = 6000 := by decide +kernel
/-- The quantum: 1 ms of data, at most 65536 octets, at least 2 segments. -/
example : [9900000, 65536000, 65537000, 1999999, 100].map
    (fun r => ({ base with conn.pacingRate := r }).setSendQuantum.conn.sendQuantum) = [9900, 65536, 65536, 2000, 2000] := by
  decide +kernel

/-- **The pacing rate** is 1% below gain * bw: 0.99, 0.891, 1.2375, 0.495 and 2.7423 times 10000000. -/
example : [Phase.cruise, .down, .up, .drain, .startup].map
    (fun p => (base.setPacingRateWithGain p.pacingGain).conn.pacingRate) =
    [9900000, 8910000, 12375000, 4950000, 27423000] := by decide +kernel
/-- Before the pipe was full once, the rate never goes down. -/
example : (({ base with model.fullBwReached := false }).setPacingRateWithGain 50).conn.pacingRate = 9900000 := by
  decide +kernel

/-! ### Is the pipe full? -/

def rate (r : ℕ) (limited : Bool := false) : Sample := { hasData := true, rate := r, appLimited := limited }
def growing (full count : ℕ) : Sender :=
  { base with model.phase := .startup, model.fullBwReached := false, model.roundStart := true, model.fullBw := full,
              model.fullBwCount := count }

/-- Exactly 25% more is growth: a new baseline, and the count starts again. One less is a round without growth. -/
example : let s := (growing 1000000 2).checkFullBwReached (rate 1250000)
    (s.model.fullBw, s.model.fullBwCount, s.model.fullBwReached) = (1250000, 0, false) := by decide +kernel
example : let s := (growing 1000000 1).checkFullBwReached (rate 1249999)
    (s.model.fullBw, s.model.fullBwCount, s.model.fullBwReached) = (1000000, 2, false) := by decide +kernel
/-- Rounding can turn a tie into "no growth": 1000 and 1250 octets in 3 ms are 333333 and 416666 bytes per second. -/
example : ((growing 333333 0).checkFullBwReached (rate 416666)).model.fullBwCount = 1 := by decide +kernel
/-- The third round without growth: the pipe is full, and Drain begins. -/
example : let s := ((growing 1000000 2).checkFullBwReached (rate 1249999)).checkStartupDone (rate 1249999)
    (s.model.fullBwNow, s.model.fullBwReached, s.model.phase) = (true, true, .drain) := by decide +kernel
/-- Samples that are application-limited, and those within a round, do not count. -/
example : ((growing 1000000 2).checkFullBwReached (rate 1 true)).model.fullBwCount = 2 := by decide +kernel
example : (({ growing 1000000 2 with model.roundStart := false }).checkFullBwReached (rate 1)).model.fullBwCount = 2 := by
  decide +kernel

/-- **Loss ends Startup** at the end of a loss round, in a recovery, with 6 losses and more than 2%.
inflight_longterm is the larger of the BDP and what the last round delivered. -/
def lossy (events : ℕ) : Sender :=
  let s := (growing 0 0).withReno fun r => { r with phase := .recovery }
  { s with model.lossRoundStart := true, model.lossEventsInRound := events, model.inflightLatest := 120000 }
def lossOf (lost : ℕ) : Sample := { hasData := true, lost, txInFlight := 200000 }
example : let s := (lossy 6).checkStartupDone (lossOf 6000)
    (s.model.phase, s.model.fullBwReached, s.model.inflightLongterm) = (.drain, true, 120000) := by decide +kernel
example : [(5, 6000), (6, 4000)].map (fun p => ((lossy p.1).checkStartupDone (lossOf p.2)).model.phase) =
    [.startup, .startup] := by decide +kernel

/-! ### Drain and ProbeBW -/

/-- Drain ends when C.inflight is at most the BDP, or in the fourth round after its start. -/
def draining (inflight round : ℕ) : Sender :=
  sender { model with phase := .drain, drainStartRound := 5, roundCount := round } inflight 200000
example : [(100000, 5), (100001, 5), (100001, 8), (100001, 9)].map
    (fun p => ((draining p.1 p.2).checkDrainDone (50 * ms)).model.phase) = [.down, .drain, .drain, .down] := by decide +kernel

/-- **DOWN begins**: the clock starts, the two random numbers are drawn, and a round starts. -/
example : let s := base.startDown (50 * ms)
    (s.model.phase, s.model.cycleStamp, s.model.isBwProbeStopping, s.model.picks, s.model.probeUpAckedPerInc) =
    (.down, 50 * ms, true, 1, inf) := by decide +kernel
/-- The rounds are 0 or 1, and the wait is between 2 s and 3 s, whatever the seed. -/
example : let draws := (List.range 8).map fun n => ({ base with model.picks := n }).pickProbeWait.model
    draws.all (fun m => decide (m.roundsSinceProbeUp ≤ 1 ∧ 2000 * ms ≤ m.bwProbeWait ∧ m.bwProbeWait < 3000 * ms)) ∧
    (draws.map (·.roundsSinceProbeUp)).dedup.length = 2 ∧ (draws.map (·.bwProbeWait)).dedup.length = 8 := by decide +kernel

/-- **DOWN ends** when C.inflight is at most 0.85 * inflight_longterm and at most the BDP. The first limit decides for
100000: 85000. The second one for 200000: 100000. -/
def down (long inflight : ℕ) : Bool := (sender { model with inflightLongterm := long } inflight 200000).isTimeToCruise
example : [down 100000 85000, down 100000 85001, down 200000 100000, down 200000 100001] = [true, false, true, false] := by
  decide +kernel
/-- The headroom is at least one segment, and what is left is at least 4 segments. -/
example : [6000, 5000, 4500].map (fun l => (sender { model with inflightLongterm := l } 0 0).inflightWithHeadroom) =
    [5000, 4000, 4000] := by decide +kernel

/-- **Time to probe**: after more than the wait, or after as many rounds as the BDP has segments, and at most 63. The BDP
has 100 segments here, and with a window of 20500 the target has 20.5, which is 21 rounds. -/
def probe (rounds now cwnd : ℕ) : Bool := (sender { model with roundsSinceProbeUp := rounds } 0 cwnd).isTimeToProbeBw now
example : [probe 0 (2500 * ms) 200000, probe 0 (2500 * ms + 1) 200000, probe 62 0 200000, probe 63 0 200000,
    probe 20 0 20500, probe 21 0 20500] = [false, true, false, true, false, true] := by decide +kernel

def acked (tx : ℕ) (rate : ℕ := 10000000) : Sample :=
  { hasData := true, newlyAcked := 1000, rate, txInFlight := tx, delivered := 100000 }

/-- **REFILL** forgets the short-term model. -/
example : let s := (sender { model with roundsSinceProbeUp := 63, bwShortterm := 9, inflightShortterm := 9 } 0 200000)
      |>.updateProbeBwCyclePhase (acked 100000) 0 0
    (s.model.phase, s.model.bwShortterm, s.model.inflightShortterm) = (.refill, inf, inf) := by decide +kernel
/-- One round later **UP** begins. Losses count from now on, and the baseline is the rate of this ACK. A segment must be
acknowledged C.cwnd / 1 octets to raise inflight_longterm by one segment. -/
example : let s := (sender { model with phase := .refill, roundStart := true } 100000 200000)
      |>.updateProbeBwCyclePhase (acked 100000 9000000) 100000 0
    (s.model.phase, s.model.checkProbeLoss, s.model.fullBw, s.model.probeUpAckedPerInc, s.model.bwProbeUpRounds) =
    (.up, true, 9000000, 200000, 1) := by decide +kernel
/-- The slope doubles with each round: C.cwnd / 2, C.cwnd / 4, and never less than a segment. -/
example : [1, 2, 7, 8, 30].map (fun n => ({ base with model.bwProbeUpRounds := n }).raiseSlope.model.probeUpAckedPerInc) =
    [100000, 50000, 1562, 1000, 1000] := by decide +kernel
example : ({ base with model.bwProbeUpRounds := 30 }).raiseSlope.model.bwProbeUpRounds = 30 := by decide +kernel

/-- In UP with a window that is full and is limited by inflight_longterm: 1500 + 1000 octets make two steps of 1000 and
leave 500. -/
def up : Model :=
  { model with phase := .up, inflightLongterm := 150000, bwProbeUpAcked := 1500, probeUpAckedPerInc := 1000, fullBw := 1 }
def climbing (m : Model) (inflight : ℕ := 149000) : Sender :=
  let s := sender m inflight 150000
  { s with conn.cwndLimited := 150000 }
example : let s := (climbing up).updateProbeBwCyclePhase (acked 150000) 150000 0
    (s.model.phase, s.model.inflightLongterm, s.model.bwProbeUpAcked) = (.up, 152000, 500) := by decide +kernel
/-- If the window was not full, inflight_longterm stays. -/
example : let s := sender up 149000 150000
    (({ s with conn.delivered := 1 } : Sender).updateProbeBwCyclePhase (acked 150000) 150000 0).model.inflightLongterm =
    150000 := by decide +kernel
/-- A packet was sent with more in flight than inflight_longterm and the loss is small: the limit goes up to it. -/
example : ((sender { model with inflightLongterm := 90000 } 0 90000).updateProbeBwCyclePhase (acked 95000) 0 0
    ).model.inflightLongterm = 95000 := by decide +kernel

/-- **UP ends** when the pipe is full. -/
example : let s := (sender { model with phase := .up, fullBwNow := true } 150000 200000)
      |>.updateProbeBwCyclePhase (acked 150000) 150000 0
    (s.model.phase, s.model.prevProbeTooHigh, s.model.prevProbePrecautionary) = (.down, false, false) := by decide +kernel
/-- After a probe with too much loss, UP ends as soon as one more segment would exceed inflight_longterm. -/
def careful (found : ℕ) : Model :=
  let m := { up with prevProbeTooHigh := true, inflightLongterm := 150500, probeUpAckedPerInc := 150500 }
  ((sender m (found - 1000) 150500).updateProbeBwCyclePhase (acked 100000) found 0).model
example : let m := careful 150000; (m.phase, m.prevProbeTooHigh, m.prevProbePrecautionary) = (.down, false, true) := by
  decide +kernel
example : (careful 149000).phase = .up := by decide +kernel
/-- A round later without loss, the flow goes straight back to REFILL. -/
example : let m := { model with phase := .down, isBwProbeStopping := true, roundStart := true, prevProbePrecautionary := true }
    ((sender m 100000 150000).updateProbeBwCyclePhase (acked 100000) 100000 0).model.phase = .refill := by decide +kernel
/-- The same without the precaution: the filter of max_bw goes on to the next cycle, and the flow cruises. -/
example : let m := { model with phase := .down, isBwProbeStopping := true, roundStart := true }
    let s := (sender m 100000 150000).updateProbeBwCyclePhase (acked 100000) 100000 0
    (s.model.phase, s.model.bwPrevious, s.model.bwCurrent, s.model.maxBw) = (.cruise, 10000000, 0, 10000000) := by
  decide +kernel

/-! ### Loss -/

/-- **A loss while UP probes.** The packet was sent with 100000 in flight, and 2001 octets were lost since, with it.
inflight_prev = 99000, lost_prev = 1001: 97999 / 0.98 = 99998.98. That is more than 0.7 * min(BDP, cwnd). DOWN begins. -/
def victim : Packet :=
  { start := 0, stop := 1000, sendTime := 0, firstSendTime := 0, deliveredTime := 0, delivered := 0, lost := 0,
    txInFlight := 100000, appLimited := false }
def probing (lostBefore : ℕ) : Sender :=
  let s := sender { model with phase := .up, checkProbeLoss := true } 100000 200000
  { s with conn.lost := lostBefore }
example : let s := (probing 1001).handleLostPacket 0 victim
    (s.model.phase, s.model.inflightLongterm, s.model.prevProbeTooHigh, s.model.checkProbeLoss) =
    (.down, 99998, true, false) := by decide +kernel
/-- Exactly 2% is not too much. -/
example : let s := (probing 1000).handleLostPacket 0 victim
    (s.model.phase, s.model.inflightLongterm, s.model.checkProbeLoss) = (.up, inf, true) := by decide +kernel
/-- The second loss of the same probe does not count. -/
example : let s := ((probing 1001).handleLostPacket 0 victim).handleLostPacket 0 victim
    (s.model.inflightLongterm, s.model.picks, s.model.isLossInRound) = (99998, 1, true) := by decide +kernel
/-- The 0.7 of CUBIC: 20000 in flight, but the target is 100000. -/
example : ((probing 1001).handleLostPacket 0 { victim with txInFlight := 20000 }).model.inflightLongterm = 70000 := by
  decide +kernel
/-- An application-limited packet leaves the limit, but it ends UP. -/
example : let s := (probing 1001).handleLostPacket 0 { victim with appLimited := true }
    (s.model.phase, s.model.inflightLongterm) = (.down, inf) := by decide +kernel

/-- **A loss in CRUISE** acts at the end of the loss round. The first time the bounds start from max_bw and C.cwnd. Each is
the larger of 0.7 times itself and what the last round delivered. -/
def cruising (bwLatest inflightLatest : ℕ) : Model :=
  (sender { model with lossRoundStart := true, isLossInRound := true, bwLatest, inflightLatest } 0 200000).adaptLowerBounds.model
example : ((cruising 9500000 95000).bwShortterm, (cruising 9500000 95000).inflightShortterm) = (9500000, 140000) := by
  decide +kernel
example : ((cruising 5000000 150000).bwShortterm, (cruising 5000000 150000).inflightShortterm) = (7000000, 150000) := by
  decide +kernel
/-- While the flow probes, or without a loss, nothing changes. -/
example : (({ base with model.phase := .refill, model.isLossInRound := true }).adaptLowerBounds.model.bwShortterm,
    base.adaptLowerBounds.model.bwShortterm) = (inf, inf) := by decide +kernel

/-! ### Filters -/

/-- max_bw: a larger sample counts at once, also if it is application-limited. A smaller one that is application-limited
does not count. The maximum covers this cycle and the last one. -/
def bandwidth (previous current maxBw : ℕ) (r : Sample) : Model :=
  ((sender { model with bwPrevious := previous, bwCurrent := current, maxBw } 0 0).updateMaxBw r).model
example : [bandwidth 5 7 7 (rate 9 true), bandwidth 5 7 7 (rate 6 true), bandwidth 5 0 7 (rate 3), bandwidth 0 0 7 (rate 3)].map
    (fun m => (m.bwCurrent, m.maxBw)) = [(9, 9), (7, 7), (3, 5), (3, 3)] := by decide +kernel

/-- extra_acked: the maximum of this round and the 9 before it. A value of round 1 has gone in round 11. -/
example : windowMax [(10, 3), (1, 9)] 10 5 10 = [(10, 5), (1, 9)] := by decide
example : windowMax [(10, 3), (1, 9)] 11 5 10 = [(11, 5), (10, 3)] := by decide
example : windowMax [(10, 3), (9, 9)] 11 5 1 = [(11, 5)] := by decide

/-- **Aggregation.** bw is 10000000, so 100000 octets are expected in 10 ms. If 100000 were delivered since the start of the
interval, a new interval begins, and the sample is this packet. If 100001 were delivered, the interval goes on, and the sample
is 1 octet more than the packet. -/
def aggregated (delivered : ℕ) : Model :=
  ((sender { model with extraAckedDelivered := delivered } 0 200000).updateAckAggregation (acked 100000) (10 * ms)).model
example : [100000, 100001].map (fun d => let m := aggregated d; (m.extraAckedStart, m.extraAckedDelivered, m.extraAcked)) =
    [(10 * ms, 1000, 1000), (0, 101001, 1001)] := by decide +kernel

/-! ### The window -/

/-- The pipe was full: cwnd + 1000, and at most max_inflight of 200000. Above it, the window is cut at once. -/
example : [150000, 199500, 250000].map (fun w => ((sender model 0 w).updateCwnd (acked 0)).cwnd) = [151000, 200000, 200000] := by
  decide +kernel
/-- The pipe was never full: the window grows below max_inflight, and is not cut. -/
example : [199999, 200000, 250000].map (fun w =>
    let s := sender { model with phase := .startup, fullBwReached := false } 0 w
    (({ s with conn.delivered := 1000000 } : Sender).updateCwnd (acked 0)).cwnd) = [200999, 200000, 250000] := by decide +kernel
/-- The volume caps: DOWN has inflight_longterm, CRUISE 0.85 of it, DRAIN only inflight_shortterm. -/
example : [Phase.down, .cruise, .drain].map (fun p =>
    ((sender { model with phase := p, inflightLongterm := 100000, inflightShortterm := 180000 } 0 200000).updateCwnd
      (acked 0)).cwnd) = [100000, 85000, 180000] := by decide +kernel

/-! ### ProbeRTT and restart from idle -/

/-- min_rtt is 10 s old: not yet expired. One nanosecond later it is, and the flow enters ProbeRTT with the new sample. The
window is limited to half of the smaller BDP, and the one of before is saved. -/
def aged (rtt now : ℕ) : Sender :=
  { base with model.cycleStamp := 9000 * ms }.updateOnAck { acked 100000 with rtt := some rtt } 100000 now
example : (aged (10 * ms) (10000 * ms)).model.phase = .cruise := by decide +kernel
/-- An equal sample does not renew min_rtt: the clock of 10 s goes on. A smaller one does. -/
example : (aged (10 * ms) 5).model.minRttStamp = 0 ∧ (aged (10 * ms - 1) 5).model.minRttStamp = 5 := by decide +kernel
def probeRtt : Sender := aged (12 * ms) (10000 * ms + 1)
example : (probeRtt.model.phase, probeRtt.model.minRtt, probeRtt.model.probeRttCwnd, probeRtt.cwnd, probeRtt.model.priorCwnd) =
    (.probeRtt, 12 * ms, 50000, 50000, 200000) := by decide +kernel
/-- C.inflight is above 50000, so the 200 ms have not started. -/
example : probeRtt.model.probeRttDoneStamp = none := by decide +kernel

/-- ProbeRTT with C.inflight at the limit: the 200 ms start. They end after more than 200 ms and one round. The window comes
back, the next ProbeRTT is due in 10 s, and the flow cruises. -/
def held (stamp : Option ℕ) (round : Bool) (now : ℕ) : Sender :=
  (sender { model with phase := .probeRtt, probeRttCwnd := 50000, priorCwnd := 200000, probeRttDoneStamp := stamp,
                       roundStart := round } 50000 50000).handleProbeRtt now
example : (held none false 7).model.probeRttDoneStamp = some (200 * ms + 7) := by decide +kernel
example : [held (some 100) true 100, held (some 100) false 101, held (some 100) true 101].map
    (fun s => (s.model.phase, s.cwnd, s.model.minRttStamp)) =
    [(.probeRtt, 50000, 0), (.probeRtt, 50000, 0), (.cruise, 200000, 101)] := by decide +kernel

/-- **Restart from idle in ProbeBW.** Nothing is in flight and the flow is application-limited when a packet is about to leave
at 100 ms. The pace is bw less 1%, and the next packet can leave after 1000 octets at 9900000 bytes per second, 101010.1 ns.
The window stays. min_rtt can expire without a ProbeRTT while `idle_restart` holds. -/
def idle : Sender :=
  let s := sender { model with phase := .down } 0 200000
  { s with conn.appLimited := 1000, conn.pacingRate := 8910000 }
def woken : Sender := idle.handleRestartFromIdle (100 * ms)
example : (woken.model.idleRestart, woken.conn.pacingRate, woken.cwnd, woken.model.extraAckedStart) =
    (true, 9900000, 200000, 100 * ms) := by decide +kernel
example : divUp (woken.nextSendAfter 1000 (100 * ms)) tick = 100101011 := by decide +kernel
example : (({ woken with model.minRttExpired := true }).checkProbeRtt {} 0).model.phase = .down := by decide +kernel
/-- A flow that is not application-limited, or that has a packet in flight, does not restart. -/
example : (({ idle with conn.appLimited := 0 }).handleRestartFromIdle (100 * ms)).model.idleRestart = false ∧
    (({ idle with conn.inflight := 1000 }).handleRestartFromIdle (100 * ms)).model.idleRestart = false := by decide +kernel

/-! ## 8. Segments are whole packets -/

/-- 11300 octets: the last packet has 300. The rescue segment of RFC 6675 would be the octets 10300 to 11299, and here it is
the packet 11000 to 11299. -/
def tail : Sender :=
  let s := start 11300
  { s.withReno fun r => { r with phase := .recovery, recover := 11300 } with
    tcp.una := 3000, tcp.nxt := 11300, tcp.sacked := [(4000, 5000)], tcp.highRxt := 11300, tcp.rescue := 2000 }
example : (tail.withReno fun r => { r with phase := .recovery, recover := 11300 }).next.map (·.2) =
    some ⟨11000, 300, true⟩ := by decide +kernel

end BbrSpec.Examples
