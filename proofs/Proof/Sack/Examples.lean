import Proof.Sack.Spec

/-!
# TCP with SACK: worked cases

Each case was computed by hand from the text of the RFC that it names. The numbers are octets and nanoseconds, and SMSS is
1000. A range `(a, b)` holds the octets from `a` to `b - 1`, so `b` is the "right edge" of RFC 2018. A segment
`⟨start, size, again⟩` has `again = true` if its octets were sent before. The cases are test vectors for each
implementation.
-/

namespace SackSpec.Examples

open TcpSpec

/-! ## 1. The receiver -/

/-- The blocks after each arriving segment, with the Acknowledgment Number and the size of the ACK. -/
def replies (r : Receiver) : List Range → List (ℕ × List Range × ℕ)
  | [] => []
  | d :: ds =>
    let r := r.receive d.1 d.2
    let a := r.reply 40 0 false
    (a.edge, a.blocks, a.size) :: replies r ds

/-- RFC 2018 §7, case 1: the first 4 segments arrive. No option. -/
example : replies ⟨5000, []⟩ [(5000, 5500), (5500, 6000), (6000, 6500), (6500, 7000)] =
    [(5500, [], 40), (6000, [], 40), (6500, [], 40), (7000, [], 40)] := by decide

/-- RFC 2018 §7, case 2: the first segment is lost, the other 7 arrive. -/
example : replies ⟨5000, []⟩ [(5500, 6000), (6000, 6500), (6500, 7000), (7000, 7500), (7500, 8000), (8000, 8500), (8500, 9000)] =
    [(5000, [(5500, 6000)], 52), (5000, [(5500, 6500)], 52), (5000, [(5500, 7000)], 52), (5000, [(5500, 7500)], 52),
     (5000, [(5500, 8000)], 52), (5000, [(5500, 8500)], 52), (5000, [(5500, 9000)], 52)] := by decide

/-- RFC 2018 §7, case 3, with its two sequels: segments 2, 4, 6 and 8 are lost, then segment 4 arrives, then segment 2. -/
example : replies ⟨5000, []⟩ [(5000, 5500), (6000, 6500), (7000, 7500), (8000, 8500), (6500, 7000), (5500, 6000)] =
    [(5500, [], 40),
     (5500, [(6000, 6500)], 52),
     (5500, [(7000, 7500), (6000, 6500)], 60),
     (5500, [(8000, 8500), (7000, 7500), (6000, 6500)], 68),
     (5500, [(6000, 7500), (8000, 8500)], 60),
     (7500, [(8000, 8500)], 52)] := by decide

/-- Five blocks: an ACK has room for four, and the oldest one is left out. When the first block of the list is
acknowledged, the fifth is reported again. -/
example : replies ⟨0, []⟩ [(9000, 9500), (7000, 7500), (5000, 5500), (3000, 3500), (1000, 1500), (0, 1000)] =
    [(0, [(9000, 9500)], 52),
     (0, [(7000, 7500), (9000, 9500)], 60),
     (0, [(5000, 5500), (7000, 7500), (9000, 9500)], 68),
     (0, [(3000, 3500), (5000, 5500), (7000, 7500), (9000, 9500)], 76),
     (0, [(1000, 1500), (3000, 3500), (5000, 5500), (7000, 7500)], 76),
     (1500, [(3000, 3500), (5000, 5500), (7000, 7500), (9000, 9500)], 76)] := by decide

/-- A segment that arrives twice. Beyond the gap, its block becomes the first one again. Below the frontier, the list stays
as it is. -/
example : replies ⟨1000, [(5000, 6000), (2000, 4000)]⟩ [(3000, 4000), (0, 1000)] =
    [(1000, [(2000, 4000), (5000, 6000)], 60), (1000, [(2000, 4000), (5000, 6000)], 60)] := by decide

/-! ## 2. The scoreboard -/

/-- The order of the blocks has no effect. Octets below SND.UNA and at or beyond SND.NXT are not marked. -/
example : update 2000 9000 [(1000, 3000)] [(8000, 9500), (4000, 5000), (5000, 6000)] =
    [(2000, 3000), (4000, 6000), (8000, 9000)] := by decide

/-- IsLost: exactly 2 * SMSS octets above are not enough, one more is. -/
example : isLost 1000 [(1000, 3000)] 0 = false := by decide
example : isLost 1000 [(1000, 3001)] 0 = true := by decide

/-- IsLost: three separate ranges are enough, however small. Two are not. -/
example : isLost 1000 [(1000, 1001), (2000, 2001), (3000, 3001)] 0 = true := by decide
example : isLost 1000 [(1000, 1001), (2000, 2001), (3000, 3001)] 1500 = false := by decide

/-- SetPipe. The octets 0..999 are lost and were sent again: once (b). 4000..4999 are not lost and were sent again: twice.
6000..7999 are not lost: once (a). -/
example : pipe 1000 [(1000, 4000), (5000, 6000)] 0 8000 5000 0 = 1000 + 2000 + 2000 := by decide

/-! ## 3. The sender -/

def second : ℕ := 1000000000

/-- An established flow of 100,000 octets with `una .. nxt - 1` outstanding. -/
def flow (una nxt : ℕ) (control : Control) (total : ℕ := 100000) : Sender :=
  { total, una, nxt, sacked := [], highRxt := 0, rescue := 0, limited := 0, byTimer := 0, marked := 0, control,
    est := ⟨1000, 0⟩, rto := second, timer := some 777 }

/-- Reno in slow start with a window of `cwnd` octets. -/
def reno (cwnd : ℕ) : Control := .reno { Reno.initial 1000 with cwnd, phase := .slowStart }

def ack (edge : ℕ) (blocks : List Range) : Ack := ⟨edge, blocks, 0, false, 40 + optionBytes blocks.length⟩

/-- What a case shows of the sender. -/
structure View where
  una : ℕ
  nxt : ℕ
  sacked : List Range
  mode : Mode
  dupAcks : ℕ
  window : ℕ
deriving DecidableEq, Repr

def view (s : Sender) : View := ⟨s.una, s.nxt, s.sacked, s.mode, s.control.dupAcks, s.control.window⟩

/-- ACKs that arrive one after the other, each at the time 1000. -/
def run (s : Sender) : List Ack → Sender × List (List Segment)
  | [] => (s, [])
  | a :: as =>
    let (t, out) := s.onAck a 1000
    let (u, rest) := run t as
    (u, out :: rest)

/-- **Two losses in one window** (RFC 6675 §5). Ten segments are outstanding with a window of ten. Those at 0 and 4000 are
lost.

* ACKs 1 and 2: Limited Transmit, pipe = 9000 each time.
* ACK 3: DupAcks = 3. FlightSize is 12000 - 2000 = 10000, so the window is 5000. RecoveryPoint + 1 = 12000. Pipe = 9000.
* ACKs 4 to 6: pipe is 8000, 7000 and then 5000, because the segment at 4000 is lost at 3000 octets above it.
* ACK 7: pipe = 4000. NextSeg (1) sends 4000.
* ACKs 8 to 10: pipe = 4000. NextSeg (2) sends new data.
* ACK 11: a partial ACK. Pipe = 4000. New data.
* ACK 12: RecoveryPoint is reached exactly. FlightSize is 4000, so one new segment fits into the window of 5000. -/
def twoLosses : List Ack :=
  [ack 0 [(1000, 2000)], ack 0 [(1000, 3000)], ack 0 [(1000, 4000)],
   ack 0 [(5000, 6000), (1000, 4000)], ack 0 [(5000, 7000), (1000, 4000)], ack 0 [(5000, 8000), (1000, 4000)],
   ack 0 [(5000, 9000), (1000, 4000)], ack 0 [(5000, 10000), (1000, 4000)], ack 0 [(5000, 11000), (1000, 4000)],
   ack 0 [(5000, 12000), (1000, 4000)], ack 4000 [(5000, 12000)], ack 12000 []]

example : (run (flow 0 10000 (reno 10000)) twoLosses).2 =
    [[⟨10000, 1000, false⟩], [⟨11000, 1000, false⟩], [⟨0, 1000, true⟩], [], [], [], [⟨4000, 1000, true⟩],
     [⟨12000, 1000, false⟩], [⟨13000, 1000, false⟩], [⟨14000, 1000, false⟩], [⟨15000, 1000, false⟩],
     [⟨16000, 1000, false⟩]] := by decide

example : view (run (flow 0 10000 (reno 10000)) (twoLosses.take 2)).1 =
    ⟨0, 12000, [(1000, 3000)], .ordinary, 2, 10000⟩ := by decide
example : view (run (flow 0 10000 (reno 10000)) (twoLosses.take 3)).1 =
    ⟨0, 12000, [(1000, 4000)], .recovery, 3, 5000⟩ := by decide
example : view (run (flow 0 10000 (reno 10000)) (twoLosses.take 11)).1 =
    ⟨4000, 16000, [(5000, 12000)], .recovery, 0, 5000⟩ := by decide
example : view (run (flow 0 10000 (reno 10000)) twoLosses).1 = ⟨12000, 17000, [], .ordinary, 0, 5000⟩ := by decide

/-- **Step (2).** The first two duplicates were lost. The first one that arrives reports 3000 octets: IsLost starts the
recovery at DupAcks = 1. -/
example : let r := (flow 0 10000 (reno 10000)).onAck (ack 0 [(1000, 4000)]) 1000
    (view r.1, r.2) = (⟨0, 10000, [(1000, 4000)], .recovery, 1, 5000⟩, [⟨0, 1000, true⟩]) := by decide

/-- **Step (1).** Three segments of 100 octets: IsLost is false, and DupAcks = 3 starts the recovery. FlightSize is
5000, below the window of 8000, and all of the flow is out. The segment at 0 is not lost and was sent again, so it counts twice: pipe = 2000 + 3700. -/
example : let r := run (flow 0 5000 (reno 8000) 5000) [ack 0 [(1000, 1100)], ack 0 [(1000, 1200)], ack 0 [(1000, 1300)]]
    (view r.1, r.2) = (⟨0, 5000, [(1000, 1300)], .recovery, 3, 2500⟩, [[], [], [⟨0, 1000, true⟩]]) ∧
    pipe 1000 r.1.sacked 0 5000 r.1.highRxt 0 = 5700 := by decide

/-- **The same ACK twice, and an old ACK.** The second copy reports nothing new and does nothing. The last ACK is
older than SND.UNA = 1000, but it reports octets that were not SACKed before, so it is a duplicate.

The first ACK acknowledges new octets and is a duplicate too. The window grows to 11000 with 9000 outstanding, so two of its
three segments are ordinary ones. Pipe is then 10000, and Limited Transmit adds the third. -/
def copies : List Ack := [ack 1000 [(2000, 3000)], ack 1000 [(2000, 3000)], ack 0 [(4000, 5000), (2000, 3000)]]

example : let r := run (flow 0 10000 (reno 10000)) copies
    (view r.1, r.2) = (⟨1000, 14000, [(2000, 3000), (4000, 5000)], .ordinary, 2, 11000⟩,
      [[⟨10000, 1000, false⟩, ⟨11000, 1000, false⟩, ⟨12000, 1000, false⟩], [], [⟨13000, 1000, false⟩]]) := by decide

example : ((flow 0 10000 (reno 10000)).onAck (ack 1000 [(2000, 3000)]) 1000).1.limited = 1000 := by decide

/-- **NextSeg (3).** All data was sent. The octets from 4000 are not lost, because only 1000 octets above them are SACKed.
ACK 1 starts the recovery (window 3000, pipe 3000). At ACK 2, pipe = 2000. There is no lost octet and no new data, so the
segment at 4000 is sent, and it now counts twice. -/
example : let r := run (flow 0 6000 (reno 6000) 6000) [ack 0 [(1000, 4000)], ack 0 [(5000, 6000), (1000, 4000)]];
    (r.2, pipe 1000 r.1.sacked 0 6000 r.1.highRxt 0) =
      ([[⟨0, 1000, true⟩], [⟨4000, 1000, true⟩]], 3000) := by decide

/-- **NextSeg (4).** All data was sent, and the segments at 0 and at the end are lost. At ACK 1, HighACK is not greater
than RescueRxt, so there is no rescue, although the window has room (3000 - 2000). At ACK 2, HighACK is greater: the last
octets are sent, although nothing above them is SACKed. RescueRxt is now RecoveryPoint, and HighRxt stays. A second rescue
does not follow, although the window has room for it (3000 - 2000). -/
example : let r := run (flow 0 6000 (reno 6000) 6000) [ack 0 [(1000, 5000)], ack 5000 []];
    (r.2, r.1.highRxt, r.1.rescue) = ([[⟨0, 1000, true⟩], [⟨5000, 1000, true⟩]], 1000, 6000) := by decide

/-- A sender in a recovery with RecoveryPoint + 1 = `recover` and a window of `cwnd`. The first segment was sent again. -/
def recovering (una nxt recover cwnd : ℕ) (sacked : List Range) (total : ℕ := 100000) : Sender :=
  { flow una nxt (.reno { Reno.initial 1000 with cwnd, ssthresh := cwnd, phase := .recovery, dupacks := 3, recover }) total
    with sacked, highRxt := 1000, rescue := 1000 }

/-- **NextSeg (4) at equality.** HighACK = RescueRxt = 999: no rescue. With one octet more, rule (1) first sends the lost
octets 1001..1999. Pipe is then 2500 + 999, and the last 1000 octets of the hole from 5000 to 7499 are the rescue. -/
example : ((recovering 0 7500 7500 5000 [(1000, 5000)] 7500).onAck (ack 1000 []) 1000).2 = [] := by decide
example : ((recovering 0 7500 7500 5000 [(2000, 5000)] 7500).onAck (ack 1001 [(2000, 5000)]) 1000).2 =
    [⟨1001, 999, true⟩, ⟨6500, 1000, true⟩] := by decide

/-- **Step (C) needs room for a whole segment.** Pipe is 1000 + 5000. A window of 6999 sends nothing, one of 7000 sends one
segment. -/
example : (recovering 0 10000 10000 6999 [(1000, 5000)]).recoverMore.2 = [] := by decide
example : (recovering 0 10000 10000 7000 [(1000, 5000)]).recoverMore.2 = [⟨10000, 1000, false⟩] := by decide

/-- **The ACK that ends a recovery reports new octets.** It is not counted as a duplicate, because the sender was in a
recovery when it arrived. The scoreboard stays. The next one counts. -/
example : let r := run (recovering 0 7000 5000 5000 [(1000, 4000)]) [ack 5000 [(6000, 7000)], ack 5000 [(6000, 8000)]];
    r.2 = [[⟨7000, 1000, false⟩, ⟨8000, 1000, false⟩, ⟨9000, 1000, false⟩], [⟨10000, 1000, false⟩, ⟨11000, 1000, false⟩]] ∧
    view (run (recovering 0 7000 5000 5000 [(1000, 4000)]) [ack 5000 [(6000, 7000)]]).1 =
      ⟨5000, 10000, [(6000, 7000)], .ordinary, 0, 5000⟩ ∧
    view r.1 = ⟨5000, 12000, [(6000, 8000)], .ordinary, 1, 5000⟩ := by decide

/-! ## 4. The timeout -/

/-- The timer expires during the recovery of `twoLosses`, after ACK 7: the segment at 0 was lost again.
12000 octets are not acknowledged, but the window lets only 5000 be in the network, so the threshold falls from 5000 to
2500. -/
def expired : Sender × List Segment := (run (flow 0 10000 (reno 10000)) (twoLosses.take 7)).1.onTimeout (1000 + second)

example : (view expired.1, expired.2) = (⟨0, 12000, [], .afterTimeout, 0, 1000⟩, [⟨0, 1000, true⟩]) ∧
    (expired.1.control.recover, expired.1.rto, expired.1.timer) = (12000, 2 * second, some (1000 + 3 * second)) := by decide

/-- The recovery restarted the timer, so the expiry of the first one (at 777) does nothing. -/
example : let s := (run (flow 0 10000 (reno 10000)) (twoLosses.take 7)).1
    s.onTimeout 777 = (s, []) := by decide

/-- After it, slow start fills the holes that the blocks report, and then sends new data.

* ACK 1 (window 2000): 4000 is the only hole below RecoveryPoint. Then new data.
* ACK 2 reports new octets, as ACK 1 did, so DupAcks = 2. More than 2 * SMSS octets are SACKed above 4000, but no recovery
  starts before RecoveryPoint.
* ACK 3 passes RecoveryPoint. The window reaches the threshold of 2500. FlightSize is 1000, so one whole segment and one
  of 500 octets fit. -/
example : let r := run expired.1 [ack 4000 [(5000, 12000)], ack 4000 [(5000, 13000)], ack 13000 []];
    r.2 = [[⟨4000, 1000, true⟩, ⟨12000, 1000, false⟩], [⟨13000, 1000, false⟩],
           [⟨14000, 1000, false⟩, ⟨15000, 500, false⟩]] ∧
    view (run expired.1 [ack 4000 [(5000, 12000)], ack 4000 [(5000, 13000)]]).1 =
      ⟨4000, 14000, [(5000, 13000)], .afterTimeout, 2, 2000⟩ ∧
    view r.1 = ⟨13000, 15500, [], .ordinary, 0, 2500⟩ := by decide

def threshold : Control → ℕ
  | .reno s => s.ssthresh
  | .cubic s => s.ssthresh
  | .dctcp s => s.reno.ssthresh

example : threshold expired.1.control = 2500 := by decide

/-- **A retransmission is lost, and new data goes on.** The segment at 0 and its second copy are lost, and nothing else.
The recovery starts with a window of 5000. Each further ACK finds pipe = 1000 and sends four new segments, so 30000 octets
are not acknowledged when the timer expires. Of these, 5000 are in the network. The threshold falls to 2500 and does not
rise to 15000. -/
def stuck : Sender :=
  (run (flow 0 10000 (reno 10000)) [ack 0 [(1000, 4000)], ack 0 [(1000, 10000)], ack 0 [(1000, 14000)],
    ack 0 [(1000, 18000)], ack 0 [(1000, 22000)], ack 0 [(1000, 26000)]]).1

example : (view stuck, threshold stuck.control) = (⟨0, 30000, [(1000, 26000)], .recovery, 1, 5000⟩, 5000) := by decide
example : let r := stuck.onTimeout (1000 + second)
    (view r.1, threshold r.1.control, r.2) = (⟨0, 30000, [], .afterTimeout, 0, 1000⟩, 2500, [⟨0, 1000, true⟩]) := by decide

/-- **The timer expires again for the same segment.** The threshold is held, and the timeout doubles once more. -/
example : let r := expired.1.onTimeout (1000 + 3 * second)
    (threshold r.1.control, r.1.rto, r.2) = (2500, 4 * second, [⟨0, 1000, true⟩]) := by decide

/-- **A retransmission is lost after a timeout.** ACK 1 sends 4000 again, which is lost, and new data. ACK 2 sends more new
data. At the expiry 10000 octets are not acknowledged, and the window is 2000. The threshold falls from 2500 to its lower
limit of 2000 and does not rise to 5000. -/
example : let s := (run expired.1 [ack 4000 [(5000, 12000)], ack 4000 [(5000, 13000)]]).1
    let r := s.onTimeout (1000 + second)
    (s.nxt - s.una, threshold s.control, threshold r.1.control, r.2) = (10000, 2500, 2000, [⟨4000, 1000, true⟩]) := by decide

/-- After a timeout, with RecoveryPoint + 1 = 20000, a threshold of 3000 and a window of 8000: half the window is 4000, and
the threshold stays at 3000. -/
example : threshold ((flow 0 20000 (.reno { Reno.initial 1000 with
      cwnd := 8000, ssthresh := 3000, phase := .avoidance, recover := 20000 })).onTimeout 777).1.control = 3000 := by decide

/-- **An ordinary Reno timeout outside recovery** halves the smaller of HighData - HighACK and cwnd,
subject to the 2 SMSS floor. The result can exceed the present threshold. -/
example : threshold ((flow 0 10000 (.reno { Reno.initial 1000 with
      cwnd := 10000, ssthresh := 3000, phase := .avoidance })).onTimeout 777).1.control = 5000 := by decide

/-- After a timeout with RecoveryPoint + 1 = 12000, new data up to 15999 was sent. -/
def refilling : Sender :=
  flow 10000 16000 (.reno { Reno.initial 1000 with cwnd := 2000, phase := .slowStart, recover := 12000 })

/-- **"Greater than or equal to the new value of RecoveryPoint"** (§5.1). At 12000, IsLost starts a recovery at once. One
segment earlier, it does not: the hole below 12000 is filled, and then new data follows. -/
example : let r := refilling.onAck (ack 12000 [(13000, 16000)]) 1000
    (r.1.mode, r.1.control.window, r.2) = (.recovery, 2000, [⟨12000, 1000, true⟩, ⟨16000, 1000, false⟩]) := by decide
example : let r := refilling.onAck (ack 11000 [(13000, 16000)]) 1000
    (r.1.mode, r.1.control.window, r.2) =
      (.afterTimeout, 3000, [⟨11000, 1000, true⟩, ⟨16000, 1000, false⟩, ⟨17000, 1000, false⟩]) := by decide

/-! ## 5. The three controllers -/

/-- **Reno.** At a FlightSize of 3000 the window is 2 * SMSS, not 1500. -/
example : ((flow 0 3000 (reno 3000)).onAck (ack 0 [(1000, 3000)]) 1000).1.control.window = 3000 ∧
    ((flow 0 3000 (reno 3000)).enter).1.control.window = 2000 := by decide

/-- **CUBIC.** FlightSize is 10 segments: the window is 7. It was 10 and the last peak 12, so the new peak is 8.5. The
recovery ends at exactly 7 segments, and a new epoch starts. Pipe is 1000 + 6000, so the start sends one segment. -/
def cubic : Control :=
  .cubic { Cubic.initial 1000 with cwnd := 10 * seg, wmax := 12 * seg, phase := .avoidance, epoch := 0, srtt := 1000 }

example : let r := (flow 0 10000 cubic).onAck (ack 0 [(1000, 4000)]) 1000
    r.2 = [⟨0, 1000, true⟩] ∧ r.1.control = .cubic { Cubic.initial 1000 with
      cwnd := 7 * seg, ssthresh := 7 * seg, phase := .recovery, dupacks := 1, recover := 10000,
      wmax := 8500000000, prior := 10 * seg, srtt := 1000 } := by decide +kernel

example : (run (flow 0 10000 cubic) [ack 0 [(1000, 4000)], ack 10000 []]).2 =
    [[⟨0, 1000, true⟩], [⟨10000, 1000, false⟩, ⟨11000, 1000, false⟩, ⟨12000, 1000, false⟩, ⟨13000, 1000, false⟩,
      ⟨14000, 1000, false⟩, ⟨15000, 1000, false⟩, ⟨16000, 1000, false⟩]] := by decide

/-- **DCTCP.** The start cuts as Reno does, and the estimate stays. A partial ACK with ECE then ends the observation
window: 4500 octets, 4000 of them marked, so the estimate is 32768 - 2048 + 58254 / 16. The window does not change. -/
def dctcp : Control :=
  .dctcp ⟨{ Reno.initial 1000 with cwnd := 10000, phase := .avoidance }, ⟨32768, 3000, 500, 0⟩⟩

example : let r := (flow 0 10000 dctcp).onAck (ack 0 [(1000, 4000)]) 1000
    let q := r.1.onAck { ack 4000 [] with ece := true } 1000
    let reno := { Reno.initial 1000 with cwnd := 5000, ssthresh := 5000, phase := .recovery, recover := 10000 }
    r.1.control = .dctcp ⟨{ reno with dupacks := 1 }, ⟨32768, 3000, 500, 0⟩⟩ ∧
    q.1.control = .dctcp ⟨reno, ⟨34360, 10000, 0, 0⟩⟩ := by decide

/-- CUBIC, timeout in the recovery: 7/10 of the window of 7 segments. -/
example : threshold ((((flow 0 10000 cubic).onAck (ack 0 [(1000, 4000)]) 1000).1.onTimeout (1000 + second)).1.control) =
    4900000000 := by decide

/-- CUBIC, transmission 1 lost. Limited Transmit sends the last segment. The ordinary timeout
counts the two-segment window despite three outstanding segments. A second expiry keeps the prior. -/
def fourSegments : Sender :=
  (run (Sender.begin 4000 (.cubic (Cubic.initial 1000)) 0).1
    [ack 1000 [], ack 1000 [(2000, 3000)], ack 1000 [(2000, 4000)]]).1

example : let t := (fourSegments.onTimeout (1000 + second)).1
    let u := (t.onTimeout (1000 + 3 * second)).1
    view fourSegments = ⟨1000, 4000, [(2000, 4000)], .ordinary, 2, 2000⟩ ∧
    threshold t.control = 2 * seg ∧
    (match u.control with | .cubic c => c.prior | _ => 0) = 2 * seg := by decide

/-- **CUBIC: two losses in successive windows.** A flow of 29 segments; those at 8000, 17000 and 19000 are lost.

* The third duplicate for 8000: 11000 octets are outstanding, 2000 of them by Limited Transmit. So FlightSize is 9000, the
  window goes from 9000 to 6300, and RecoveryPoint + 1 is 19000.
* During the recovery ten new segments go out for the SACKed ones, up to 29000. 17000 and then 19000 count as lost only when
  more than 2000 octets above them are SACKed, and are sent again.
* ACK 19000 ends the recovery. The window is 6300, and 29000 - 19000 = 10000 octets are outstanding.
* The next ACK reports new octets, and 19000 is lost by IsLost. The window goes from 6300 to 7/10 of 6300 = 4410. 7/10 of
  FlightSize would be 7000, a rise. The new peak is 85% of 6.3 segments. -/
def twoWindows : List Ack :=
  (List.range 8).map (fun n => ack (1000 * (n + 1)) []) ++
  [ack 8000 [(9000, 10000)], ack 8000 [(9000, 11000)], ack 8000 [(9000, 12000)], ack 8000 [(9000, 13000)],
   ack 8000 [(9000, 14000)], ack 8000 [(9000, 15000)], ack 8000 [(9000, 16000)], ack 8000 [(9000, 17000)],
   ack 8000 [(18000, 19000), (9000, 17000)], ack 17000 [(18000, 19000)],
   ack 17000 [(20000, 21000), (18000, 19000)], ack 17000 [(20000, 22000), (18000, 19000)],
   ack 17000 [(20000, 23000), (18000, 19000)], ack 17000 [(20000, 24000), (18000, 19000)],
   ack 17000 [(20000, 25000), (18000, 19000)], ack 19000 [(20000, 25000)]]

example : let s := (run (Sender.begin 29000 (.cubic (Cubic.initial 1000)) 0).1 twoWindows).1
    let r := s.onAck (ack 19000 [(20000, 26000)]) 1000
    view s = ⟨19000, 29000, [(20000, 25000)], .ordinary, 0, 6300⟩ ∧
    view r.1 = ⟨19000, 29000, [(20000, 26000)], .recovery, 1, 4410⟩ ∧ r.2 = [⟨19000, 1000, true⟩] ∧
    r.1.control = .cubic { Cubic.initial 1000 with
      cwnd := 4410000000, ssthresh := 4410000000, phase := .recovery, dupacks := 1, recover := 29000,
      wmax := 5355000000, prior := 6300000000, srtt := 1000 } := by decide +kernel

/-- **DCTCP: marks first, then a loss in the same window of data.** The estimate is one. The ACK of 1000 has ECE and ends
the observation window: 10000 becomes 5000. SND.NXT is 10000. The segment at 5000, sent before that, is lost. The third
duplicate starts the recovery with the window at 5000, not 2500. Pipe is 1000 + 3000, so one new segment follows. -/
def marksThenLoss : List Ack :=
  [{ ack 1000 [] with ece := true }, ack 2000 [], ack 3000 [], ack 4000 [], ack 5000 [],
   ack 5000 [(6000, 7000)], ack 5000 [(6000, 8000)], ack 5000 [(6000, 9000)]]

def marking : Control :=
  .dctcp ⟨{ Reno.initial 1000 with cwnd := 10000, phase := .avoidance }, Dctcp.Window.initial⟩

example : let r := run (flow 0 10000 marking) marksThenLoss
    r.2 = [[], [], [], [], [], [⟨10000, 1000, false⟩], [⟨11000, 1000, false⟩],
           [⟨5000, 1000, true⟩, ⟨12000, 1000, false⟩]] ∧
    view r.1 = ⟨5000, 13000, [(6000, 9000)], .recovery, 3, 5000⟩ ∧
    (threshold r.1.control, r.1.control.recover, r.1.highRxt, r.1.rescue) = (5000, 12000, 6000, 6000) := by
  decide +kernel

/-- DCTCP cuts 20000 to 10000 at marks, then grows to 11000. The loss of the segment at 11000
does not cut again. Its retransmission is lost. At expiry 69000 octets are outstanding, so the new
threshold uses the uninflated window of 11000 even though the old threshold is still 10000. -/
def marksThenExpiry : Sender :=
  let c := Control.dctcp ⟨{ Reno.initial 1000 with cwnd := 20000, phase := .avoidance }, Dctcp.Window.initial⟩
  (run (flow 0 20000 c) ([{ ack 1000 [] with ece := true }, ack 11000 []] ++
    [22000, 32000, 42000, 52000, 62000, 70000].map fun stop => ack 11000 [(12000, stop)])).1

example : let s := marksThenExpiry
    (s.mode, s.nxt - s.una, s.control.window, threshold s.control) = (.recovery, 69000, 11000, 10000) ∧
    threshold (s.onTimeout (1000 + second)).1.control = 5500 := by decide +kernel

/-- The boundary: SND.NXT was 5000 at the cut at marks. A loss at 5000 is in the next window of data, and cuts. One octet
earlier, it does not. -/
example : ({ flow 5000 15000 marking with marked := 5000 }.onAck (ack 5000 [(6000, 9000)]) 1000).1.control.window = 5000 ∧
    ({ flow 5000 15000 marking with marked := 5001 }.onAck (ack 5000 [(6000, 9000)]) 1000).1.control.window = 10000 := by
  decide

/-! ## 6. The start and the timer -/

/-- The start sends the initial window. A short flow ends with a short segment. -/
example : ((Sender.begin 100000 (.reno (Reno.initial 1000)) 5).2, (Sender.begin 1500 (.reno (Reno.initial 1000)) 5).2) =
    ([⟨0, 1000, false⟩, ⟨1000, 1000, false⟩], [⟨0, 1000, false⟩, ⟨1000, 500, false⟩]) := by decide

/-- The timer runs from the start. A duplicate leaves it alone. The start of a recovery sends the segment at SND.UNA, so it
restarts, and so does an ACK of new octets. It stops when nothing is outstanding. -/
example :
    (Sender.begin 100000 (.reno (Reno.initial 1000)) 5).1.timer = some (5 + second) ∧
    ((flow 0 10000 (reno 10000)).onAck (ack 0 [(1000, 2000)]) 1000).1.timer = some 777 ∧
    ((flow 0 10000 (reno 10000)).onAck (ack 0 [(1000, 4000)]) 1000).1.timer = some (1000 + second) ∧
    ((flow 0 10000 (reno 10000)).onAck (ack 1000 []) 1000).1.timer = some (1000 + second) ∧
    ((flow 9000 10000 (reno 10000) 10000).onAck (ack 10000 []) 1000).1.timer = none := by decide

end SackSpec.Examples
