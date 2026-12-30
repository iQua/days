# TCP with SACK: every branch of the sources

Each row quotes a rule, trigger, constant or initial value, and names the line of `Spec.lean` that states it, or the number
of the entry in "Differences from the sources" at the head of that file. Pages are those printed in the RFC.

## RFC 2018, the receiver

| Source | Where | Here | Note |
|---|---|---|---|
| SACK-Permitted "may be sent in a SYN" | §2, p. 3 | difference 1 |  |
| Option: kind 5, length, then left and right edge of each block | §3, p. 3 | `Spec.lean:194` | the edges as offsets; difference 6 |
| Left edge: "the first sequence number of this block"; right edge: "immediately following the last" | §3, p. 4 | `Spec.lean:131` |  |
| "bytes just below the block ... and just above ... have not been received" | §3, p. 4 | `Spec.lean:177` | blocks that touch are joined |
| "n blocks will have a length of 8*n+2 bytes" | §3, p. 4 | `Spec.lean:190` | filled up to 32-bit words (RFC 9293 §3.1) |
| "40 bytes available ... a maximum of 4 blocks" | §3, p. 4 | `Spec.lean:142` |  |
| With timestamps "a maximum of 3" | §3, p. 4 | difference 4 |  |
| SACK "does not change the meaning of the Acknowledgement Number" | §3, p. 4 | `Spec.lean:204` |  |
| "included in all ACKs which do not ACK the highest sequence number in the data receiver's queue" | §4, p. 5 | `Spec.lean:186` | also after a segment that filled a gap, and after an old one |
| "an ACK for every valid segment that arrives containing new data" | §4, p. 5 | `Spec.lean:203` | one for each segment, also without new data (difference 7) |
| The first block "MUST specify the contiguous block of data containing the segment which triggered this ACK" | §4, p. 5 | `Spec.lean:182` |  |
| "unless that segment advanced the Acknowledgment Number" | §4, p. 5 | `Spec.lean:182` |  |
| Segment below the frontier | no rule in RFC 2018; RFC 2883 | `Spec.lean:178` | the list stays as it is; difference 3 |
| "as many distinct SACK blocks as possible" | §4, p. 5 | `Spec.lean:186` |  |
| "repeating the most recently reported SACK blocks (based on first SACK blocks in previous SACK options)" | §4, p. 5 | `Spec.lean:181` |  |
| "that are not subsets of a SACK block already included" | §4, p. 5 | `Spec.lean:181` | a joined block leaves the list |
| The following blocks "may be listed in arbitrary order" | §4, p. 5 | difference 10 |  |
| The receiver may discard reported data | §8, p. 10 | difference 2 |  |

## RFC 2018, the sender

| Source | Where | Here | Note |
|---|---|---|---|
| "SHOULD record the selective acknowledgment" | §5, p. 6 | `Spec.lean:220` |  |
| SACKed flag for segments "wholly contained within that block"; "will skip that segment" | §5, p. 6 | `Spec.lean:227` | octets instead of segments, as in RFC 6675 §3 |
| "After a retransmit timeout the data sender SHOULD turn off all of the SACKed bits" | §5, p. 6 | `Spec.lean:597` | difference 17 |
| "MUST retransmit the segment at the left edge of the window after a retransmit timeout, whether or not the SACKed bit is on" | §5, p. 6 | `Spec.lean:593` |  |
| "MUST ignore prior SACK information" (erratum 1610: SHOULD) | §5.1, p. 7 | `Spec.lean:597` |  |
| "recovery is not triggered by a single ACK reporting out-of-order packets" | §5.1, p. 7 | `Spec.lean:235` | one ACK that reports more than 2 SMSS does start it: RFC 6675 §5 step (2) |

## RFC 6675 §2, variables

| Source | Where | Here | Note |
|---|---|---|---|
| HighACK, HighData | p. 3 | `Spec.lean:367` |  |
| HighRxt: "retransmitted during the current loss recovery phase" | p. 3 | `Spec.lean:373` | no initial value in the RFC; (4.3) sets it |
| RescueRxt | p. 3 | `Spec.lean:375` | "undefined" (§4) before (4.3), never read there |
| Pipe | p. 3 | `Spec.lean:243` | computed anew at each ACK, not stored |
| DupAcks: "received since the last cumulative acknowledgment" | p. 3 | `Spec.lean:278` | initially 0 |
| Duplicate: a block "identifies previously unacknowledged and un-SACKed octets between HighACK and HighData" | p. 3 | `Spec.lean:566` |  |
| Counted "even if it ... moves the cumulative acknowledgment point" | p. 3-4 | `Spec.lean:572` |  |
| DupThresh "is defined to be 3" | p. 4 | `Spec.lean:136` |  |

## RFC 6675 §4, functions

| Source | Where | Here | Note |
|---|---|---|---|
| Update: "each octet that is cumulatively ACKed or SACKed should be marked" | p. 5 | `Spec.lean:220` |  |
| "the total number of octets SACKed should be recorded" | p. 5 | `Spec.lean:155` | computed, not stored |
| SACKed data "MUST NOT be removed from the TCP's retransmission buffer until the data is cumulatively acknowledged"; RFC 2018 §§5 and 8 say the same | p. 5 | `Spec.lean:368` | every octet from `una` can be sent again; a timeout may send a SACKed one |
| IsLost: "DupThresh discontiguous SACKed sequences have arrived above" | p. 5 | `Spec.lean:237` |  |
| or "more than (DupThresh - 1) * SMSS bytes" | p. 5 | `Spec.lean:238` | equality is not lost |
| SetPipe: "from HighACK to HighData", octets not SACKed | p. 5 | `Spec.lean:243` | `Octets.lean`: `pipe_by_octets` |
| (a) "If IsLost (S1) returns false" | p. 5 | `Spec.lean:245` |  |
| (b) "If S1 <= HighRxt" | p. 5 | `Spec.lean:245` | not lost and sent again: counted twice |
| NextSeg (1): smallest octet with (1.a), (1.b), (1.c), "up to SMSS octets" | p. 6 | `Spec.lean:454` |  |
| (1.a) "greater than HighRxt" | p. 6 | `Spec.lean:446` |  |
| (1.b) "less than the highest octet covered by any received SACK" | p. 6 | `Spec.lean:446` |  |
| (1.c) "IsLost (S2) returns true" | p. 6 | `Spec.lean:447` |  |
| (2) "previously unsent data starting with sequence number HighData+1" | p. 6 | `Spec.lean:430` | window of the receiver: difference 5 |
| (3) as (1) without (1.c), SHOULD | p. 6 | `Spec.lean:454` |  |
| (4) "HighACK is greater than RescueRxt (or RescueRxt is undefined)", SHOULD | p. 6 | `Spec.lean:449` |  |
| "MUST include the highest outstanding unSACKed sequence number" | p. 6 | `Spec.lean:451` | difference 22 |
| "RescueRxt set to RecoveryPoint. HighRxt MUST NOT be updated" | p. 6 | `Spec.lean:452` |  |
| (5) failure | p. 7 | `Spec.lean:475` |  |

## RFC 6675 §5, each ACK

| Source | Where | Here | Note |
|---|---|---|---|
| "any ACK containing SACK information": Update | p. 7 | `Spec.lean:565` | also an ACK older than HighACK |
| "cumulative acknowledgment ... MUST reset DupAcks to zero" | p. 7 | `Spec.lean:541` | in `Reno.newAck`, `Cubic.newAck`, `Dctcp.progress` and `partialAck` |
| Duplicate and "not currently in loss recovery": DupAcks + 1 | p. 7 | `Spec.lean:572` | difference 14 |
| (1) "If DupAcks >= DupThresh, go to step (4)" | p. 7 | `Spec.lean:575` |  |
| (2) "IsLost (HighACK + 1) returns true" | p. 7 | `Spec.lean:575` |  |
| (3) Limited Transmit, MAY | p. 8 | `Spec.lean:493` | done |
| (3.1) "Set HighRxt to HighACK" | p. 8 | `Spec.lean:493` |  |
| (3.2) SetPipe; (3.3) room for 1 SMSS and new data: send, "return to (3.2)" | p. 8 | `Spec.lean:470` | only new data: `nextLimited` |
| (3.4) "Terminate processing of this ACK" | p. 8 | `Spec.lean:579` |  |
| (4.1) "RecoveryPoint = HighData" | p. 8 | `Spec.lean:516` |  |
| (4.2) "ssthresh = cwnd = (FlightSize / 2)" | p. 8 | `Spec.lean:300`, `Spec.lean:305` | of the smaller of FlightSize and cwnd; differences 11, 12 and 25 |
| Limited Transmit "not be counted in FlightSize" | p. 8 | `Spec.lean:516` | difference 13 |
| (4.3) "Retransmit the first data segment presumed dropped" | p. 8 | `Spec.lean:515` | also without room in cwnd |
| "set both HighRxt and RescueRxt to the highest sequence number in the retransmitted segment" | p. 8 | `Spec.lean:517` |  |
| (4.4) SetPipe; (4.5) "proceed to step (C)" | p. 8-9 | `Spec.lean:518` |  |
| (A) cumulative ACK "greater than RecoveryPoint": the recovery ends | p. 9 | `Spec.lean:570` |  |
| Scoreboard "SHOULD NOT be cleared when leaving" | p. 9 | `Spec.lean:567` |  |
| (B.1) Update; (B.2) SetPipe | p. 9 | `Spec.lean:487` |  |
| (C) "If cwnd - pipe >= 1 SMSS"; (C.5) | p. 9 | `Spec.lean:473` |  |
| (C.1) NextSeg; on failure "return without sending" | p. 9 | `Spec.lean:474` |  |
| (C.2) HighRxt "unless NextSeg () rule (4) was invoked" | p. 9 | `Spec.lean:426` |  |
| (C.3) HighData | p. 9 | `Spec.lean:433` |  |
| (C.4) pipe grows "by the number of octets transmitted" | p. 9 | `Spec.lean:477` |  |

## RFC 6675 §§5.1 and 6, timeout and timer

| Source | Where | Here | Note |
|---|---|---|---|
| "SHOULD expunge the SACK information" | §5.1, p. 10 | `Spec.lean:597` | difference 17 |
| RTO "during loss recovery": "RecoveryPoint MUST be set to HighData", the recovery "MUST be terminated" | §5.1, p. 10 | `Spec.lean:598` | for every timeout: difference 19 |
| No new recovery "until HighACK is greater than or equal to the new value of RecoveryPoint" | §5.1, p. 10 | `Spec.lean:410` | difference 20 |
| "Update () SHOULD continue to be used" | §5.1, p. 10 | `Spec.lean:565` |  |
| "SHOULD utilize all SACK information made available during the loss recovery following an RTO"; "use this SACK information when determining what data should be sent" | §5.1, p. 10 | `Spec.lean:458` | SACKed octets are skipped |
| What to send after a timeout: "not specified"; NextSeg "is inappropriate" | §5.1, p. 10 | `Spec.lean:458`, `Spec.lean:490` | difference 18 |
| The timer: RFC 6298, or "re-arms the RTO timer on each retransmission" | §6, p. 11 | `Spec.lean:523` | difference 21 |

## What stays in force from other texts

| Source | Where | Here | Note |
|---|---|---|---|
| RFC 5681: data beyond HighACK + cwnd is not sent | §2, p. 3 | `Spec.lean:508` | difference 16 |
| RFC 5681 (4): `max (FlightSize / 2, 2*SMSS)` | §3.1, p. 7 | `Spec.lean:300` | `TcpSpec.lossThreshold` of at most cwnd: ssthresh is "no more than" (4); difference 25 |
| RFC 5681: after a timeout the "loss window" of 1 segment, then slow start | §3.1, p. 8 | `Spec.lean:348` |  |
| RFC 5681: a segment already sent again by the timer keeps ssthresh | §3.1, p. 7 | `Spec.lean:596` | held constant; difference 25 |
| RFC 5681 step 1, RFC 3042: no new data "unless the incoming duplicate acknowledgment contains new SACK information" | §3.2, p. 9 | `Spec.lean:581` |  |
| RFC 5681 steps 3, 4 and 6: inflation and deflation | §3.2, p. 9-10 | difference 11 |  |
| RFC 5681: at the end "cwnd MUST be set to no more than ssthresh and congestion avoidance" | §4.3, p. 13 | `Spec.lean:322` | the full-ACK branch of the controllers |
| RFC 5681: "the loss of a retransmission" lowers cwnd and ssthresh a second time | §4.3, p. 13 | `Spec.lean:594` | only a timeout finds such a loss; FlightSize counts only up to cwnd, and ssthresh never rises; difference 25 |
| RFC 5681: "Loss in two successive windows of data" lowers cwnd and ssthresh twice | §4.3, p. 13 | `Spec.lean:300`, `Spec.lean:305` | FlightSize can be above cwnd after a recovery, and counts only up to cwnd; difference 25 |
| RFC 5681: "slow start to restart transmission after a relatively long idle period" | §4.1, p. 10-11 | difference 8 |  |
| RFC 5681: conditions (a) to (e) of a duplicate acknowledgment | §2, p. 4 | `Spec.lean:566` | replaced: "can leverage the SACK information", RFC 6675 §2 |
| RFC 3042, RFC 5681 step 1: at most two segments beyond cwnd, on the first two duplicates | RFC 3042 §2; §3.2, p. 9 | `Spec.lean:493` | replaced by the room `cwnd - pipe` of step (3.3) |
| RFC 6582: fast retransmit only if the ACK "covers more than recover" | §3.2 step 2, p. 5 | `Spec.lean:408` | difference 20 |
| RFC 6582: a partial ACK sends the first missing segment again and deflates cwnd | §3.2 step 3, p. 6 | `Spec.lean:336` | replaced by (B) and (C); difference 11 |
| RFC 6582: "For the first partial ACK ... also reset the retransmit timer" | §3.2 step 3, p. 6 | `Spec.lean:523` | every ACK of new octets does (RFC 6298 (5.3)) |
| RFC 6582: a timeout records the highest sequence number sent | §3.2 step 4, p. 6 | `Spec.lean:598` |  |
| RFC 6298 (5.1) to (5.3): start, stop, restart | §5, p. 5 | `Spec.lean:523` |  |
| RFC 6298 (5.4) to (5.6): send the earliest segment, double, start | §5, p. 5 | `Spec.lean:597` |  |
| RFC 6298 (2.1): 1 second before the first sample | §2, p. 3 | `Spec.lean:535` |  |
| RFC 9438: cut 7/10, fast convergence, `cwnd_prior` | §§4.6, 4.7 | `Spec.lean:305` | of the smaller of FlightSize and cwnd; difference 25 |
| RFC 8257: "SACK options are ignored for this computation" | §3.3 step 1, p. 7 | `Spec.lean:336` |  |
| RFC 8257: losses "in the same way as conventional TCP"; one cut for each window of data "across all loss signals" | §3.5, p. 8-9 | `Spec.lean:313` | no second cut if marks already cut this window (`Spec.lean:548`); a timeout always goes to the loss window; difference 26 |

## Not in the tables

- RFC 6675 §3 and the notes of §4: how to store the scoreboard, and what it costs. No rule.
- RFC 6675 §§7 to 9: research, security, and changes from RFC 3517. The changes repeat the rules above.
- RFC 2018 §6: why blocks are repeated. No rule.
