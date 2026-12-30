import Proof.Tcp.Dctcp

/-!
# TCP loss recovery with selective acknowledgements (R43)

This file states what a Days TCP flow with `sack = true` does: which blocks the receiver reports, which octets the sender
sends again, in which order and when, and how each of the three controllers takes part. It is written from the texts below,
not from code. Without `sack = true`, nothing here applies, and Days TCP v1 is unchanged (`Proof/Tcp/Spec.lean`,
`Proof/Tcp/Host.lean`, `Proof/Tcp/Stream.lean`, `Proof/Tcp/Dctcp.lean`).

`BRANCHES.md` beside this file lists every rule, trigger, constant and initial value of the sources with its place here.
`Examples.lean` has cases computed by hand. `Facts.lean` and `Octets.lean` prove some properties; nothing depends on them.

## Sources

* **The sender: RFC 6675** (August 2012), "A Conservative Loss Recovery Algorithm Based on Selective Acknowledgment (SACK)
  for TCP". §2 (pp. 3-4): variables, duplicate acknowledgment, DupThresh. §4 (pp. 4-7): Update, IsLost, SetPipe, NextSeg.
  §5 (pp. 7-10): the steps (1) to (4) and (A) to (C). §5.1 (p. 10): timeouts. §6 (p. 11): the timer. It has no errata.
* **The receiver: RFC 2018** (October 1996), "TCP Selective Acknowledgment Options". §3 (pp. 3-4): format and size. §4
  (pp. 5-6): which blocks, in which order. §5 (pp. 6-7): the sender after a timeout, with the verified erratum 1610
  (https://www.rfc-editor.org/errata/eid1610), which changes the MUST of §5.1 to SHOULD. §7 (pp. 8-10): examples.
* What they keep in force: RFC 5681 (§3.1 windows and equation (4), §3.2 and RFC 3042 for Limited Transmit, §4.2 ACKs);
  RFC 6582 §3.2 step 4 (a timeout sets the recovery point); RFC 6298 §§2 and 5 (the timer); RFC 9438 §§4.6-4.8 (CUBIC);
  RFC 8257 §§3.3-3.5 (DCTCP and losses); RFC 9293 §3.1 (the header has whole 32-bit words).

## From highest octets to exclusive ends

RFC 6675 names the highest octet of a set, and Days its exclusive end. So each variable here is one more than in the RFC:

| RFC 6675 | here | a comparison of the RFC | the same here |
|---|---|---|---|
| HighACK | `una - 1` | "HighACK + 1" | `una` |
| HighData | `nxt - 1` | "HighData + 1" | `nxt` |
| HighRxt | `highRxt - 1` | `S1 <= HighRxt`; `S2` greater than HighRxt | `s < highRxt`; `highRxt ≤ s` |
| RescueRxt | `rescue - 1` | HighACK greater than RescueRxt | `rescue < una` |
| RecoveryPoint | `recover - 1` | ACK "for a sequence number greater than RecoveryPoint" (A) | `recover ≤ una` |
| | | HighACK greater than or equal to RecoveryPoint (§5.1) | `recover ≤ una` |

For (A), the Acknowledgment Number is the next octet expected, so it is greater than RecoveryPoint exactly if octet
RecoveryPoint is acknowledged. Step (4.1) says the same: "When the TCP sender receives a cumulative ACK for this data
octet, the loss recovery phase is terminated."

## Differences from the sources

*Left out*

1. There is no handshake, so no SACK-Permitted option (RFC 2018 §2). The scenario turns SACK on at both ends.
2. The receiver never discards data that it reported (RFC 2018 §8).
3. A segment that the receiver already had is not reported as such (no D-SACK, RFC 2883).
4. There is no timestamp option, so an ACK has room for 4 blocks, not 3. As in Days TCP v1, each ACK still echoes the
   time at which its segment was sent, at no cost on the wire, and the RTT samples use it.
5. The receive window has no limit, so "the receiver's advertised window allows" is always true.
6. Sequence numbers are octet offsets from 0 and do not wrap.
7. ACKs are not delayed: one ACK for each segment that arrives, as in Days TCP v1.
8. No proportional rate reduction, RACK, FACK or adaptive DupThresh. No slow start after an idle period (RFC 5681 §4.1),
   because a flow always has data until its last octet is sent.

*Chosen by us, where the sources leave a choice or are silent*

9. **Length of a segment that is sent again.** The RFC: "up to SMSS octets starting with S2". It ends at SMSS octets, at the
   next SACKed octet, or at HighData, whichever comes first. So it never repeats a SACKed octet and never mixes old and new
   data. The boundaries of the first transmission play no role ("a sender that is not keeping track of segment
   boundaries", §3).
10. **Order of the blocks after the first.** RFC 2018 leaves it free. They follow by the time at which they were last the
    first block, latest first. The receiver remembers this order for all blocks, not only for 4.
11. **No inflation.** RFC 5681 §3.2 adds 3 SMSS at the start of fast recovery and 1 SMSS for each further duplicate, and
    RFC 6582 deflates at a partial ACK. RFC 6675 replaces all of this with pipe. From the controllers we take only the cut
    of the threshold (4.2), and cwnd stays at the threshold until the end of the recovery.
12. **The cut.** (4.2) says `FlightSize / 2` "per RFC 5681", whose equation (4) has a lower limit of 2 SMSS. The limit
    holds. CUBIC takes its own cut, 7/10 with the same limit. Both cut the smaller of FlightSize and cwnd (difference 25).
13. **Which octets of Limited Transmit FlightSize leaves out (4.2).** Those that step (3) sent since the last ACK of new
    octets, which also sets DupAcks to 0. An ACK that is a duplicate and acknowledges new octets first sends what the
    ordinary window allows, and only then what step (3) adds.
14. **An ACK that ends a recovery and reports new octets.** §5 counts a duplicate if the sender "is not currently in loss
    recovery". We take the state in which the ACK finds the sender, so this ACK is not counted.
15. **An ACK that acknowledges new octets and starts a recovery.** The controller first takes the ACK, then the cut, in the
    order of §5.
16. **Sending outside a recovery.** Pipe "is used during recovery" (§2) and in step (3). Otherwise the rule of RFC 5681
    holds: FlightSize must stay below cwnd, SACKed octets included. Reno and DCTCP send a short segment when less than one
    SMSS of room is left, as in Days TCP v1. All loops with pipe need room for a whole SMSS.
17. **After a timeout: the scoreboard.** It is emptied (RFC 2018 §5, a SHOULD). Later ACKs fill it again.
18. **After a timeout: what is sent.** "The exact algorithm for this selection is not specified" (§5.1). We take the
    slow start of RFC 5681 §3.1 with the scoreboard. All octets below RecoveryPoint are presumed lost. Each ACK runs the
    loop of step (C): it sends the octets below RecoveryPoint that are not SACKed, in ascending order and each once, and
    then new data. A segment that is lost again waits for the next timeout. Pipe is the limit here, so new data can pass
    SND.UNA + cwnd, which RFC 5681 §2 does not allow outside a recovery. Days TCP v1 sends only one segment for each ACK of
    new octets there.
19. **A timeout outside a recovery** sets RecoveryPoint too. §5.1 speaks only of a timeout "during loss recovery". RFC
    6582 §3.2 step 4 does it for every timeout.
20. **When the next recovery can start.** After a timeout, as soon as HighACK reaches RecoveryPoint (§5.1). After a
    recovery, at once: the RFC has no condition. Days TCP v1 waits for an ACK beyond the recovery point (RFC 6582). That
    stricter condition remains only for the cut of DCTCP at marks after a loss (difference 26).
21. **The timer.** §6 allows the rule of RFC 6298, or a restart at each segment that is sent again. We restart at an ACK of
    new octets, and when the segment at SND.UNA is sent again. RFC 6298 §5 asks for that: no segment may be sent again
    "less than one RTO after the previous transmission of that segment".
22. **The rescue segment** (rule 4) covers the last SMSS octets of the highest hole. The RFC asks only that it contain the
    highest octet that is not SACKed.
23. **RTT samples** come only from ACKs of new octets, as in Days TCP v1.
24. The differences of Days TCP v1 and DCTCP in growth, thresholds, timer values and rounding apply
    (`Proof/Tcp/Spec.lean`, `Proof/Tcp/Dctcp.lean`), except where 25 and 26 say otherwise.
25. **FlightSize counts only up to cwnd.** RFC 5681 gives an upper bound: ssthresh is "no more than" equation (4) (§3.1).
    Two rules ask for less when FlightSize is above cwnd. RFC 5681 §4.3: "Loss in two successive windows of data, or the
    loss of a retransmission, should be taken as two indications of congestion and, therefore, cwnd (and ssthresh) MUST be
    lowered twice in this case". RFC 9438 §4.6: "the sender MUST reduce cwnd and ssthresh immediately upon entering loss
    recovery". HighData - HighACK can be larger than cwnd, because HighACK stands still at a hole while pipe lets new data
    out for the octets that were SACKed. After a recovery up to two windows are outstanding, and 7/10 of them is more than
    the window. If a segment sent again is lost, there is no limit, as the receive window has none (difference 5).
    *A recovery that starts* cuts the smaller of FlightSize and cwnd. Nothing inflates cwnd here (difference 11), so it is
    the right window in every state, and a smaller FlightSize counts in full. *A timeout during a recovery, or below the
    RecoveryPoint of an earlier timeout,* does the same, and the new threshold is also never above the present one.
    The cap follows the 2 SMSS floor, so 1 SMSS after DCTCP marks stays at 1 SMSS. On another timer retry of the same
    segment, keep ssthresh (§3.1). The controller uses the full flight to locate SND.UNA and applies the bound itself.
26. **DCTCP cuts once for each window of data** "across all loss signals" (RFC 8257 §3.5). *Marks first:* the sender
    remembers SND.NXT at its last cut at marks. A recovery that starts while SND.UNA is below it leaves cwnd and ssthresh as
    they are, however small that cut was, and all else is as in any recovery. Its end sets cwnd to ssthresh
    (RFC 5681 §4.3), which takes back what cwnd grew since the cut. *Loss first:* marks do not cut until an ACK beyond
    RecoveryPoint. A timeout always goes to the loss window.

## Units and ranges

Offsets, sizes and windows are octets, times are nanoseconds, and CUBIC's own windows are 10^-9 segments. SMSS is at least
1. A sender holds `una ≤ nxt ≤ total`, `limited ≤ nxt - una`, and a scoreboard of separate ranges between `una` and `nxt`.
An ACK beyond `nxt` cannot arrive, and is cut to `nxt`.
-/

namespace SackSpec

open TcpSpec

/-- The octets `[start, stop)`. -/
abbrev Range := TcpStream.Range

/-! ## Constants -/

/-- RFC 6675 §2 (p. 4): "this threshold is defined to be 3 duplicate acknowledgments". -/
def dupThresh : ℕ := 3

/-- RFC 2018 §3 (p. 4): "the 40 bytes available for TCP options". -/
def optionSpace : ℕ := 40

/-- RFC 2018 §3 (p. 4): `n` blocks take `8*n+2` bytes, so 40 bytes hold "a maximum of 4 blocks". -/
def maxBlocks : ℕ := (optionSpace - 2) / 8

/-! ## Ranges -/

/-- A range that overlaps `[start, stop)` or has an end in common with it. -/
def touches (start stop : ℕ) (r : Range) : Bool := decide (r.1 ≤ stop ∧ start ≤ r.2)

/-- `[start, stop)` joined with every range of `rs` that it touches. If the ranges of `rs` are separate, the result
touches none of the others. -/
def joined (start stop : ℕ) (rs : List Range) : Range :=
  (rs.filter (touches start stop)).foldl (fun j r => (min j.1 r.1, max j.2 r.2)) (start, stop)

/-- The number of octets in separate ranges. -/
def octets (rs : List Range) : ℕ := (rs.map fun r => r.2 - r.1).sum

/-! ## The receiver: RFC 2018 §4 -/

/-- `frontier` is the first octet not received (RCV.NXT). `held` are the blocks of data beyond it, each "contiguous and
isolated" (§3, p. 4). The first is the one that was reported first most recently. -/
structure Receiver where
  frontier : ℕ
  held : List Range
deriving DecidableEq, Repr

def Receiver.initial : Receiver := ⟨0, []⟩

/-- The segment `[start, stop)` arrives.

* It has no octet at or beyond the frontier: nothing changes.
* It advances the frontier, over every held block that it touches. The other blocks keep their order.
* It lies beyond a gap. The block that now contains it is the first one, also if the receiver had all of the segment
  (§4, p. 5: "The first SACK block ... MUST specify the contiguous block of data containing the segment which triggered
  this ACK, unless that segment advanced the Acknowledgment Number field"). The others keep their order, so the list
  repeats "the most recently reported SACK blocks (based on first SACK blocks in previous SACK options)". A block that
  became part of the first one is gone, as a block that is a subset of one in the option is not repeated. -/
def Receiver.receive (r : Receiver) (start stop : ℕ) : Receiver :=
  if stop ≤ start ∨ stop ≤ r.frontier then r
  else
    let j := joined start stop r.held
    let others := r.held.filter fun h => !touches start stop h
    if start ≤ r.frontier then ⟨j.2, others⟩ else ⟨r.frontier, j :: others⟩

/-- §4 (p. 5): "as many distinct SACK blocks as possible". No block remains exactly if the ACK acknowledges "the highest
sequence number in the data receiver's queue", and then there is no option. -/
def Receiver.blocks (r : Receiver) : List Range := r.held.take maxBlocks

/-- Bytes of the option on the wire: `8*n+2` (§3, p. 4), filled up to whole 32-bit words, in which RFC 9293 §3.1 counts
the length of the header. No block: no option. -/
def optionBytes (blocks : ℕ) : ℕ := if blocks = 0 then 0 else (8 * blocks + 2 + 3) / 4 * 4

/-- An ACK. `edge` is the Acknowledgment Number. `echo` is the time at which the segment that caused the ACK was sent,
and `ece` its congestion mark (only DCTCP). `size` is the size of the packet. -/
structure Ack where
  edge : ℕ
  blocks : List Range
  echo : ℕ
  ece : Bool
  size : ℕ
deriving DecidableEq, Repr

/-- One immediate ACK for each arriving segment, after `receive`. `base` is the size of an ACK without options. -/
def Receiver.reply (r : Receiver) (base sent : ℕ) (ce : Bool) : Ack :=
  ⟨r.frontier, r.blocks, sent, ce, base + optionBytes r.blocks.length⟩

/-! ## The scoreboard: RFC 6675 §§3 and 4

The SACKed octets between HighACK and HighData, as separate ranges in ascending order. -/

/-- What remains of the ranges at and beyond `una`. -/
def beyond (una : ℕ) (rs : List Range) : List Range :=
  (rs.filter fun r => decide (una < r.2)).map fun r => (max r.1 una, r.2)

/-- Mark the octets of one block. -/
def mark (rs : List Range) (b : Range) : List Range :=
  (rs.filter fun r => decide (r.2 < b.1)) ++ joined b.1 b.2 rs :: rs.filter fun r => decide (b.2 < r.1)

/-- **Update ()** (§4, p. 5): mark the octets of each block that lie between HighACK and HighData. Octets that are
acknowledged cumulatively leave the scoreboard. The order of the blocks has no effect. -/
def update (una nxt : ℕ) (rs blocks : List Range) : List Range :=
  blocks.foldl (fun rs b =>
    let start := max b.1 una
    let stop := min b.2 nxt
    if start < stop then mark rs (start, stop) else rs) (beyond una rs)

/-- The octets of `[from, nxt)` that are not SACKed, as ranges in ascending order. -/
def holes (nxt : ℕ) : ℕ → List Range → List Range
  | a, [] => if a < nxt then [(a, nxt)] else []
  | a, r :: rs => if a < r.1 then (a, r.1) :: holes nxt r.2 rs else holes nxt r.2 rs

/-- **IsLost (SeqNum)** (§4, p. 5): "DupThresh discontiguous SACKed sequences have arrived above 'SeqNum' or more than
(DupThresh - 1) * SMSS bytes with sequence numbers greater than 'SeqNum' have been SACKed". Exactly
`(DupThresh - 1) * SMSS` bytes are not enough. The value is the same for all octets of one hole, and it can only go from
true to false as `s` grows. -/
def isLost (smss : ℕ) (sacked : List Range) (s : ℕ) : Bool :=
  let above := sacked.filter fun r => decide (s + 1 < r.2)
  decide (dupThresh ≤ above.length ∨
    (dupThresh - 1) * smss < (above.map fun r => r.2 - max r.1 (s + 1)).sum)

/-- **SetPipe ()** (§4, p. 5). An octet between HighACK and HighData that is not SACKed counts once if it is not lost (a),
and once if it was sent again, `S1 <= HighRxt` (b). `presumed` is 0 in this function of the RFC. After a timeout every
octet below it is taken as lost (`Mode.afterTimeout`). -/
def pipe (smss : ℕ) (sacked : List Range) (una nxt highRxt presumed : ℕ) : ℕ :=
  ((holes nxt una sacked).map fun h =>
    (if isLost smss sacked h.1 then 0 else h.2 - max h.1 presumed) + (min h.2 highRxt - h.1)).sum

/-! ## The controllers

The recovery takes over which octets are sent, and when. The controller keeps its own answer to a loss (the new threshold),
its growth and its answer to a timeout, as `Proof/Tcp/Spec.lean` and `Proof/Tcp/Dctcp.lean` state them. Three fields
of the controller serve the recovery: `dupacks` is DupAcks, `recover` is RecoveryPoint, and `phase` says whether the
sender is in loss recovery. -/

inductive Control
  | reno (s : Reno)
  | cubic (s : Cubic)
  | dctcp (s : Dctcp.State)
deriving DecidableEq, Repr

namespace Control

def smss : Control → ℕ
  | .reno s => s.smss
  | .cubic s => s.smss
  | .dctcp s => s.reno.smss

/-- cwnd in bytes. The window of CUBIC is rounded down to a whole byte. -/
def window : Control → ℕ
  | .reno s => s.cwnd
  | .cubic s => sat (s.cwnd * s.smss / seg)
  | .dctcp s => s.reno.cwnd

def phase : Control → Phase
  | .reno s => s.phase
  | .cubic s => s.phase
  | .dctcp s => s.reno.phase

def dupAcks : Control → ℕ
  | .reno s => s.dupacks
  | .cubic s => s.dupacks
  | .dctcp s => s.reno.dupacks

def recover : Control → ℕ
  | .reno s => s.recover
  | .cubic s => s.recover
  | .dctcp s => s.reno.recover

/-- Only CUBIC waits for a whole segment of room outside a recovery. -/
def isCubic : Control → Bool
  | .cubic _ => true
  | _ => false

def countDup : Control → Control
  | .reno s => .reno { s with dupacks := sat (s.dupacks + 1) }
  | .cubic s => .cubic { s with dupacks := sat (s.dupacks + 1) }
  | .dctcp s => .dctcp { s with reno := { s.reno with dupacks := sat (s.reno.dupacks + 1) } }

/-- Steps (4.1) and (4.2) for Reno: RecoveryPoint = HighData, `ssthresh = cwnd = FlightSize / 2`, with the lower limit
of two segments of RFC 5681 equation (4). FlightSize counts only up to cwnd (difference 25). -/
def enterReno (s : Reno) (flight high : ℕ) : Reno :=
  let t := lossThreshold (min flight s.cwnd) s.smss
  { s with ssthresh := t, cwnd := t, phase := .recovery, counted := 0, recover := high }

/-- The same for CUBIC, with the cut and the fast convergence of RFC 9438 §§4.6 and 4.7. The bound is its window in octets. -/
def enterCubic (s : Cubic) (flight high : ℕ) : Cubic :=
  let r := s.reduce (min flight (window (.cubic s)))
  { r with wmax := if s.cwnd < s.wmax then s.cwnd * 17 / 20 else s.cwnd,
           cwnd := min r.ssthresh maxWindow, phase := .recovery, recover := high }

/-- A recovery starts. The window becomes the new threshold and stays there until the end of the recovery. There is no
inflation, because `pipe` already leaves out the octets that have left the network. DCTCP answers a loss as Reno does
(RFC 8257 §3.5), but if this window of data was already `cut` at marks, it keeps cwnd and ssthresh. -/
def enter (c : Control) (flight high : ℕ) (cut : Bool) : Control :=
  match c with
  | .reno s => .reno (enterReno s flight high)
  | .cubic s => .cubic (enterCubic s flight high)
  | .dctcp s => .dctcp { s with reno :=
      if cut then { s.reno with phase := .recovery, counted := 0, recover := high } else enterReno s.reno flight high }

/-- An ACK of `bytes` new octets up to `ack`, outside a recovery or at its end. At the end of a recovery it sets the
window to the threshold. `nxt` is HighData when the ACK arrives. -/
def newAck (c : Control) (bytes ack nxt now sample : ℕ) (ece : Bool) : Control :=
  match c with
  | .reno s => .reno (s.newAck bytes ack)
  | .cubic s => .cubic (s.newAck bytes now sample ack)
  | .dctcp s => .dctcp (Dctcp.progress s bytes ack nxt ece)

/-- Whether this ACK makes `newAck` cut the window of DCTCP at marks (the condition of `Dctcp.progress`). -/
def cutsAtMarks (c : Control) (bytes ack nxt : ℕ) (ece : Bool) : Bool :=
  match c with
  | .dctcp s => (Dctcp.observe s.window bytes ack nxt ece).2 && s.reno.recover == 0 && s.reno.phase != .recovery
  | _ => false

/-- An ACK of new octets that does not reach RecoveryPoint, during a recovery. The window stays. CUBIC keeps its smoothed
RTT and DCTCP its count of marked octets, which does not look at SACK blocks (RFC 8257 §3.3, step 1). -/
def partialAck (c : Control) (bytes ack nxt sample : ℕ) (ece : Bool) : Control :=
  match c with
  | .reno s => .reno { s with dupacks := 0 }
  | .cubic s => .cubic { s with dupacks := 0, srtt := smooth s.srtt sample }
  | .dctcp s => .dctcp ⟨{ s.reno with dupacks := 0 }, (Dctcp.observe s.window bytes ack nxt ece).1⟩

/-- SACK has no window inflation. Leave recovery without deflating cwnd before the shared timeout
rule chooses its loss window. Preserve slow start so a repeated expiry keeps the CUBIC prior. -/
def leaveRecovery (phase : Phase) : Phase := if phase = .recovery then .avoidance else phase

/-- The timer expires: a window of one segment and RecoveryPoint = HighData. `threshold` chooses the new threshold from the
present one and that of the controller. -/
def timeout (c : Control) (flight high : ℕ) (threshold : ℕ → ℕ → ℕ) : Control :=
  match c with
  | .reno s =>
    let t := { s with phase := leaveRecovery s.phase }.timeout flight high
    .reno { t with ssthresh := threshold s.ssthresh t.ssthresh }
  | .cubic s =>
    let t := { s with phase := leaveRecovery s.phase }.timeout flight high
    .cubic { t with ssthresh := threshold s.ssthresh t.ssthresh }
  | .dctcp s =>
    let t := Dctcp.expiry { s with reno := { s.reno with phase := leaveRecovery s.reno.phase } } flight high
    .dctcp { t with reno := { t.reno with ssthresh := threshold s.reno.ssthresh t.reno.ssthresh } }

end Control

/-! ## The sender -/

structure Sender where
  /-- The size of the flow. -/
  total : ℕ
  /-- SND.UNA = HighACK + 1. -/
  una : ℕ
  /-- SND.NXT = HighData + 1. -/
  nxt : ℕ
  /-- The scoreboard. -/
  sacked : List Range
  /-- HighRxt + 1. It has a meaning only in a recovery and after a timeout, and both set it. -/
  highRxt : ℕ
  /-- RescueRxt + 1. It has a meaning only in a recovery, which sets it. -/
  rescue : ℕ
  /-- Octets that Limited Transmit sent since the last ACK of new octets. -/
  limited : ℕ
  /-- The end of the last segment that the timer sent again, or 0. -/
  byTimer : ℕ
  /-- SND.NXT at the last cut of DCTCP at marks, or 0. -/
  marked : ℕ
  control : Control
  est : Estimator
  rto : ℕ
  /-- The time at which the retransmission timer expires, if it runs. -/
  timer : Option ℕ
deriving DecidableEq, Repr

/-- A segment that is sent now. `again` says that all its octets were sent before. -/
structure Segment where
  start : ℕ
  size : ℕ
  again : Bool
deriving DecidableEq, Repr

inductive Mode
  /-- Neither of the two below. -/
  | ordinary
  /-- The loss recovery of RFC 6675 §5. -/
  | recovery
  /-- From a timeout until HighACK reaches the RecoveryPoint that the timeout set (§5.1). -/
  | afterTimeout
deriving DecidableEq, Repr

namespace Sender

def mode (s : Sender) : Mode :=
  if s.control.phase = .recovery then .recovery
  else if s.una < s.control.recover then .afterTimeout
  else .ordinary

def smss (s : Sender) : ℕ := s.control.smss

/-- The smallest octet at or beyond `start` that is not SACKed, and the end of its hole. -/
def unsacked (s : Sender) (start : ℕ) : Option Range :=
  ((holes s.nxt s.una s.sacked).find? fun h => decide (start < h.2)).map fun h => (max h.1 start, h.2)

/-- The end of the highest SACKed octet, or 0. -/
def highestSack (s : Sender) : ℕ := (s.sacked.getLast?.map Prod.snd).getD 0

/-- "One segment of up to SMSS octets" from the start of `h`. It ends before a SACKed octet and before HighData + 1. -/
def upTo (s : Sender) (h : Range) : Range := (h.1, min (h.1 + s.smss) h.2)

/-- Send `r` once more and set HighRxt to its end. -/
def resend (s : Sender) (r : Range) : Sender × Segment :=
  ({ s with highRxt := r.2 }, ⟨r.1, r.2 - r.1, true⟩)

/-- The next segment of data that was not sent yet, if there is any: up to SMSS octets from HighData + 1. -/
def sendNew (s : Sender) : Option (Sender × Segment) :=
  if s.nxt < s.total then
    let stop := min (s.nxt + s.smss) s.total
    some ({ s with nxt := stop }, ⟨s.nxt, stop - s.nxt, false⟩)
  else none

/-- **NextSeg ()** (§4, p. 6) with the effects of steps (C.2) and (C.3).

1. The smallest octet beyond HighRxt that is not SACKed, if it is below the highest SACKed octet and lost. No higher octet
   can be lost if this one is not.
2. Else new data.
3. Else the octet of rule 1, although it is not lost.
4. Else, if HighACK is greater than RescueRxt, up to SMSS octets that end with the highest octet that is not SACKed.
   RescueRxt becomes RecoveryPoint and HighRxt stays.
5. Else nothing. -/
def nextSeg (s : Sender) : Option (Sender × Segment) :=
  let candidate := (s.unsacked s.highRxt).filter fun h => decide (h.1 < s.highestSack)
  let lost := candidate.filter fun h => isLost s.smss s.sacked h.1
  let rescue : Option (Sender × Segment) :=
    if s.rescue < s.una then
      (holes s.nxt s.una s.sacked).getLast?.map fun h =>
        let start := max h.1 (h.2 - s.smss)
        ({ s with rescue := s.control.recover }, ⟨start, h.2 - start, true⟩)
    else none
  ((lost.map fun h => s.resend (s.upTo h)) <|> s.sendNew <|> (candidate.map fun h => s.resend (s.upTo h)) <|> rescue)

/-- The next segment after a timeout: fill the holes below RecoveryPoint in ascending order, each octet once, then new
data. -/
def nextHole (s : Sender) : Option (Sender × Segment) :=
  match s.unsacked s.highRxt with
  | some h =>
    if h.1 < s.control.recover then some (s.resend (s.upTo (h.1, min h.2 s.control.recover))) else s.sendNew
  | none => s.sendNew

/-- Limited Transmit sends only new data, and counts it. -/
def nextLimited (s : Sender) : Option (Sender × Segment) :=
  s.sendNew.map fun (t, g) => ({ t with limited := t.limited + g.size }, g)

/-- Steps (C.1) to (C.5), and (3.3): while `cwnd - pipe >= 1 SMSS`, send the next segment and add its octets to pipe. The
number of steps is limited only to show that the loop ends: each step adds at least one octet to pipe. -/
def loop (next : Sender → Option (Sender × Segment)) : ℕ → ℕ → Sender → Sender × List Segment
  | 0, _, s => (s, [])
  | n + 1, inPipe, s =>
    if inPipe + s.smss ≤ s.control.window then
      match next s with
      | none => (s, [])
      | some (t, g) =>
        let (u, rest) := loop next n (inPipe + g.size) t
        (u, g :: rest)
    else (s, [])

/-- Set pipe and run the loop. -/
def transmit (s : Sender) (next : Sender → Option (Sender × Segment)) (highRxt presumed : ℕ) :
    Sender × List Segment :=
  loop next (s.control.window + 1) (pipe s.smss s.sacked s.una s.nxt highRxt presumed) s

/-- Step (C). -/
def recoverMore (s : Sender) : Sender × List Segment := s.transmit nextSeg s.highRxt 0

/-- The same loop after a timeout. All octets below RecoveryPoint are taken as lost. -/
def refill (s : Sender) : Sender × List Segment := s.transmit nextHole s.highRxt s.control.recover

/-- Step (3), Limited Transmit. Step (3.1) sets HighRxt to HighACK, so that no octet counts as sent again. -/
def limitedTransmit (s : Sender) : Sender × List Segment := s.transmit nextLimited s.una 0

/-- New segments outside a recovery: `TcpHost.lengths`, with a limit of the number of steps. -/
def lengths (cubic : Bool) (smss : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, left, room =>
    let size := TcpHost.amount cubic smss left room
    if size = 0 then [] else size :: lengths cubic smss n (left - size) (room - size)

/-- Data that follows `start`, cut into the given sizes. -/
def cut : ℕ → List ℕ → List Segment
  | _, [] => []
  | start, n :: ns => ⟨start, n, false⟩ :: cut (start + n) ns

/-- Outside a recovery the rule of Days TCP holds: new data while FlightSize is below cwnd (RFC 5681 §2). -/
def fill (s : Sender) : Sender × List Segment :=
  let sizes := lengths s.control.isCubic s.smss (s.total - s.nxt) (s.total - s.nxt) (s.control.window - (s.nxt - s.una))
  ({ s with nxt := s.nxt + sizes.sum }, cut s.nxt sizes)

/-- Step (4): cut the window, send the segment at HighACK + 1 again whatever pipe is, and go on with step (C).
FlightSize leaves out what Limited Transmit sent (4.2). The controller bounds it by cwnd. -/
def enter (s : Sender) : Sender × List Segment :=
  let first := s.upTo ((s.unsacked s.una).getD (s.una, s.nxt))
  let t := { s with control := s.control.enter (s.nxt - s.una - s.limited) s.nxt (decide (s.una < s.marked)),
                    highRxt := first.2, rescue := first.2 }
  let (u, rest) := t.recoverMore
  (u, ⟨first.1, first.2 - first.1, true⟩ :: rest)

/-- RFC 6298 §5. No octet is outstanding: the timer stops (5.2). `restart` holds at an ACK of new octets (5.3) and when
the timer expired (5.6). It also restarts when the segment at SND.UNA is sent. Else a timer that runs is left alone. -/
def setTimer (s : Sender) (now : ℕ) (restart : Bool) (sent : List Segment) : Sender :=
  let fresh := some (now + s.rto)
  { s with timer :=
      if s.nxt ≤ s.una then none
      else if restart || sent.any (fun g => g.start == s.una) then fresh
      else s.timer <|> fresh }

/-- The flow starts. -/
def begin (total : ℕ) (control : Control) (now : ℕ) : Sender × List Segment :=
  let s : Sender :=
    { total, una := 0, nxt := 0, sacked := [], highRxt := 0, rescue := 0, limited := 0, byTimer := 0,
      marked := 0, control,
      est := ⟨0, 0⟩, rto := initialRto, timer := none }
  let (t, out) := s.fill
  (t.setTimer now false out, out)

/-- What an ACK of new octets does before anything is sent: the RTT sample, the controller, no more octets of Limited
Transmit, and a note of a cut at marks. -/
def advance (s : Sender) (ack : Ack) (edge now : ℕ) : Sender :=
  let bytes := edge - s.una
  let sample := max (now - ack.echo) 1
  let est := s.est.sample sample
  let control :=
    if s.mode = .recovery ∧ edge < s.control.recover then s.control.partialAck bytes edge s.nxt sample ack.ece
    else s.control.newAck bytes edge s.nxt now sample ack.ece
  let marked := if s.control.cutsAtMarks bytes edge s.nxt ack.ece then s.nxt else s.marked
  { s with una := edge, control, est, rto := est.rto, limited := 0, marked }

/-- **An ACK arrives** (RFC 6675 §5). The steps are in the order of the text.

1. Update () for every ACK, also for one that is older than the last.
2. New octets are acknowledged cumulatively: DupAcks = 0, and the window moves.
3. In a recovery (as the ACK found it): step (A) if RecoveryPoint is reached, else (B) and (C).
4. Else the ACK is a duplicate if it reports octets as SACKed that were neither acknowledged nor SACKed before. DupAcks
   grows by 1. After a timeout, no recovery can start, and holes are filled. Otherwise step (1) or (2) leads to step (4),
   or step (3) sends new data. If the ACK also acknowledges new octets, the window sends first what it allows, so that
   Limited Transmit counts only what goes beyond it.
5. An ACK of new octets that is no duplicate opens the window as in Days TCP. Any other ACK does nothing. -/
def onAck (s : Sender) (ack : Ack) (now : ℕ) : Sender × List Segment :=
  let edge := min ack.edge s.nxt
  let advanced := decide (s.una < edge)
  let una := max s.una edge
  let sacked := update una s.nxt s.sacked ack.blocks
  let isNew := decide (octets (beyond una s.sacked) < octets sacked)
  let t := { (if advanced then s.advance ack edge now else s) with sacked }
  let (u, out) :=
    if s.mode = .recovery then
      if t.una < s.control.recover then t.recoverMore else t.fill
    else
      let d := if isNew then { t with control := t.control.countDup } else t
      if d.mode = .afterTimeout then d.refill
      else if isNew then
        if dupThresh ≤ d.control.dupAcks ∨ isLost d.smss d.sacked d.una then d.enter
        else
          let (e, opened) := if advanced then d.fill else (d, [])
          let (u, extra) := e.limitedTransmit
          (u, opened ++ extra)
      else if advanced then d.fill
      else (d, [])
  (u.setTimer now advanced out, out)

/-- **The timer expires** (RFC 6675 §5.1, RFC 2018 §5, RFC 6298 (5.4) to (5.6)). The scoreboard is empty again,
RecoveryPoint is HighData, any recovery has ended, and exactly the segment at SND.UNA is sent. An expiry that is not that of
the present timer does nothing. An ACK at the same nanosecond comes first, as in Days TCP v1.

The controller uses the full flight to find SND.UNA and counts only up to cwnd for the cut. In a recovery or below an
earlier RecoveryPoint the threshold never rises. It stays if the timer already sent the octet at SND.UNA again
(difference 25). -/
def onTimeout (s : Sender) (now : ℕ) : Sender × List Segment :=
  if s.timer ≠ some now then (s, []) else
  let first := s.upTo (s.una, s.nxt)
  let flight := s.nxt - s.una
  let threshold := fun present new =>
    if s.una < s.byTimer then present else if s.mode = .ordinary then new else min present new
  let t := { s with sacked := [], limited := 0, highRxt := first.2, byTimer := first.2, rto := backoff s.rto,
                    control := s.control.timeout flight s.nxt threshold }
  let out := [⟨first.1, first.2 - first.1, true⟩]
  (t.setTimer now true out, out)

end Sender

end SackSpec
