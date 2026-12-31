# Falcon: every branch of the source and where it is

`S:n` is line `n` of `Spec.lean`. `D n` is point `n` of "Differences from the source" in its header. "Swift" and "Plb" are `Proof/Swift/Spec.lean` and `Proof/Plb/Spec.lean`. The source is Falcon 1.2.0; pages are those printed at the foot. "Isekai" is the simulator of the authors of Falcon, commit `ab3a0282dbfba6edcdf80786efdcef006ddaa6c8`.

## A. The two windows (§9, §9.1.1, §9.1.2)

| Source | Page | Quote | Ours |
|---|---|---|---|
| Two sliding windows | 64 | "separate out requests and data" | the data window only, D 2 |
| Size at the receiver | 65 | "is 512" | S:174, S:213; smaller ones are allowed (version 1.1 has 256, p. 114) |
| Size at the sender | 65 | "configurable and must be sized considering the network RTT" | S:211, at most 1024: S:180 |
| Upper edge at the receiver | 64, 84 | "less than or equal to BSN + Rx Window Size"; "greater or equal to ... must discard" | S:419; D 14 |
| Two states, received and acknowledged | 65 | "for a Push Data packet, the receiver waits for ULP acknowledgement" | one state, D 3 |
| DBPSN of the sender | 66-67 | "the oldest packet ... yet to be acknowledged" | S:574, first field; moves at S:791 |
| DNPSN | 67 | "incremented when a packet is transmitted" | S:600 |
| Data ACK and Receive bitmaps | 67 | "updated based on the data-ack-bitmap field" | `Place.acked`, S:766; one for both, D 3 |
| First PSN | 67 | "initialized by the CM" | 0, D 36 |
| DORC | 68 | "sent by the transmitter but have not yet been acknowledged" | S:611 |
| First transmission | 70 | "PSN < DBPSN + fcwnd and DORC < ncwnd" | S:620 |
| Repetition | 70 | "PSN < DBPSN + fcwnd"; "DORRC < ncwnd" | S:625 |
| DORRC, three rules | 70-71 | "incremented by 1 when retransmitted request sent out"; "decremented by 1 when a retransmitted request is ACKed"; "decremented by 1 when a retransmitted request becomes eligible for retransmission again" | S:614 |
| Integer part of the windows | 94 | "limits the number of outstanding packets to the integer portion" | S:617 |
| Below one packet | 94 | "the number of outstanding packets is fixed to one and packet pacing is enabled" | S:617, S:486, S:656 |
| `ncwnd` an integer | 94, 106 | "ncwnd is always integer"; `ncwnd_fraction` | S:238; D 16 |
| Tie at a window of one packet | 93, 94 | "if fcwnd > 1: return 0"; "greater than or equal to one" | no gap at 1; D 17 (Swift 2) |

## B. A packet leaves (§9.1.3, §6.6)

| Source | Page | Quote | Ours |
|---|---|---|---|
| Order | 71, 76 | "must transmit the packet in PSN order", also for repetitions | S:629, S:643 |
| Repetition or new packet first | - | not given | repetition, D 24, S:885 |
| Timer after departure | 71, 76 | "must start the retransmit timer after the packet is transmitted" | S:673, `sentNs`; deadline S:813 |
| AR with a small window | 71 | "fcwnd is smaller than or equal to the ACK Request Fcwnd Threshold" | S:668; a tie asks |
| AR by a share | 71, 108 | "ACK-Request-Percent fraction"; "every 2^N packet" | `2^N`, S:668; D 27 |
| AR on the last packet of an operation | 18 | "for the last packet of a large multi-MTU operation" | S:668; D 27 |
| Limit on the rate of ACKs | 18 | "configured at a global level" | left out, D 8 |
| Path and scheduler | 71-72 | "open_fcwnd[i] = flow_fcwnd[i] − outstanding_packets[i]" | left out, D 1 |
| Label of a repeated packet | 74 | "the remaining bits of the flow-label can be changed" | the present label, S:685 |
| Size | 35 | base header of 6 words, one word, payload | D 35 |

## C. The receiver (§7.2, §9.1.6, §9.1.7, §9.2.1, §9.2.2.4, Table 27)

| Source | Page | Quote | Ours |
|---|---|---|---|
| DBPSN of the receiver | 78-79 | "the oldest packet ... yet to be received" | S:360 |
| Bitmaps at the start | 79 | "initialized to all 0s" | S:376 |
| Below the window | 84 | "considered old and duplicate ... must discard" | S:418 |
| Beyond it | 84 | "discard the packet and set the corresponding R-OWN/D-OWN bit" | S:419, S:445 |
| Bit already set | 84 | "is considered a duplicate" | S:420 |
| Discarded packets and the timer | 84 | "should also trigger ACK coalescing, but its AR bit is ignored" | S:444, S:431; D 12 |
| ... "send ACK" | 111 | Table 27, both duplicates | D 12 |
| ER | 31 | "to request an immediate Extended ACK (EACK)" | S:439; also on a discarded packet, D 12 |
| AR | 32, 76 | "must send an ACK packet when the packet is acknowledged" | S:449 |
| Accepted: bit, base, shift | 84 | "the bitmaps must be shifted by the amount" | S:386, S:911 |
| Full buffer | 111 | "Drop packet and send resource drop NACK" | S:446; D 26 |
| Timer starts | 68, 76 | "within or beyond the receiver's sliding window"; "if it has not already started" | S:402 |
| Timer stops | 68, 76 | "must be reset when an ACK is sent" | S:397 |
| Timer ends | 69, 77 | "equals this timeout value, an ACK is sent" | S:452 |
| Timer and a packet of the other direction | 68, 76 | "piggybacks all useful acknowledged and received states" | no case, D 7 |
| EACK or BACK: ER, bitmap, missing PSN, OWN | 77 | "EACK must be sent"; "Otherwise, BACK can be sent" | S:398 |
| OWN is cleared | 79 | "when an outgoing EACK carries the notification" | S:397; an ACK with OWN is always an EACK |
| Bitmap in an EACK | 41 | 128 bits | S:177 |
| Contents of an ACK: base, T1, T2, metadata | 77 | "latest values", "latest snapshot" | S:392 |
| Which T1 and T2 | 89 | "from the most recently received packet" | S:442; D 25 |
| Label of an ACK | 77 | "the flow label of the incoming packet is also stored" | the same line; NACK alike, D 25 |
| Contents of a NACK | 77-78 | "must include the PSN of the received packet" | S:288 |
| NACK for a packet beyond the window | 42, 110 | "packets received out of order beyond the receiver sliding window" | OWN instead, D 15 |
| Sizes 32, 72, 40 bytes | 38-42 | Figures 22, 23, 24 | S:305 |
| Fill level: when | 90 | "updated each time the occupancy changes" | S:333 |
| Fill level: which | 90 | "the maximum quantized buffer level across the 2 pools" | S:355; levels from Swift |
| How long a packet stays in the buffer | - | not given | S:341, S:349; D 33 |

## D. An ACK or NACK arrives (§9.2.3, §9.2.4)

| Source | Page | Quote | Ours |
|---|---|---|---|
| Base behind the sender's | 84, 85 | "must discard the ACK packet" (NACK the same) | S:787 |
| Base ahead | 84, 85 | "must update the transmitter's DBPSN" | S:791 |
| Resources freed | 84 | "all acknowledged packets in the retransmit buffer" | packets below the base are dropped, the others are `acked` |
| RTT | 84, 88 | "rtt == T4 - T1" | S:795 |
| Delay | 88 | "(T4 - T1) - (T3 - T2)" | S:799; `delay_select` (p. 106) is this one |
| Newly acknowledged packets | 84 | "by inspecting each acknowledged PSN" | S:790 |
| EACK: OR of the bitmap | 85 | "after adjusting the DBPSN" | S:766 |
| EACK: search for losses | 85 | "should trigger early retransmission" | S:807 |
| NACK code 1 | 86 | "indicate the resource drop to the RUE"; "retransmit the packet as normal" | `nack := true`, no search; D 20 |
| NACK codes 2, 4, 6-8 | 43, 86 | RNR, xLR, errors of the upper layer | left out, D 2, D 5 |
| Order of all this | - | not given | D 20 |

## E. A packet is found lost (§9.1.4, §9.1.5)

| Source | Page | Quote | Ours |
|---|---|---|---|
| Choice of the method | 65 | "select either method at initialization time for the entire system" | S:185 |
| Distance | 73 | "all '0' in bitmap whose PSN < psn_high - ooo_threshold" | S:741; strict |
| Highest packet | 73 | "highest '1' PSN in bitmap" | `base + bitmap.log2`, the same line |
| Which bitmap | 73 | "uses data-rx-bitmap, not data-ack-bitmap" | one for both, D 3 |
| Recency | 73 | "at least an RTT has passed"; "+ rtt < now" | S:737; D 10; S:860 |
| OWN: range | 74 | "for psn in [bpsn, bpsn + tx_window_size]" | all packets in flight, S:741 |
| OWN: received packets | 74 | "if ... bitmap[psn] == 1: continue" | they are `acked`, S:714 |
| OWN: recency | 74 | "not retransmitted recently within an RTT" | S:737; D 29 |
| RACK: range | 74, 75 | "within the range of the received Rx bitmap"; "<= window.rack_psn_limit" | S:753; D 9. The limit never falls, since no older base is taken |
| RACK: recency | 75 | "packet.tx_time <= RACK.xmit_ts" | S:753; a tie counts |
| RACK: which time | 74, 75 | "since their original transmission"; "packet.tx_time" | the last departure, as §9.1.1 has for each timer |
| RACK: lost | 75 | "elapsed_time >= rack_rto: Retransmit" | S:760 |
| RACK: not yet | 75 | "Setup retransmit timer with expiry at rack_rto" | S:761; D 21 |
| `RACK.xmit_ts` | 75 | "max(RACK.xmit_ts, {E/N}ACK.T1)" | S:804 |
| `rack_rto` | 75 | "(ACK.T4 - ACK.T1) + (smoothed_rtt * reordering_window_rtt_factor)" | S:747 |
| TLP: when | 75 | "no packets transmitted or received ... exceeds" | S:816; D 23, D 34 |
| TLP: which packet | 75 | "the lowest unacknowledged PSN" | S:838 |
| TLP: bits | 75 | "The EACK Request (ER) bit and ACK Request (AR) bit ... is set" | S:673, S:668 |
| `tlp_pto` | 75 | "max((smoothed_rtt * tlp_pto_rtt_factor), min_tlp_pto)" | S:750 |
| Timeout | 66, 68 | "matches this timeout value the packet must be retransmitted" | S:837 |
| Counters | 69, 76 | "should not include early retransmissions" | S:706 |
| Maximum | 69, 76, 110 | "matches"; "exceeds"; "at Max Retransmit Attempts" | S:702, S:728; D 13 |
| Resync packet at the maximum | 110 | "Transmit resync packet with same PSN" | D 5 |
| Repetition waits for the windows | 76 | "whether the packet is eligible for retransmission using the Tx gating functions" | `Place.waiting`, S:643 |
| Same PSN and path | 76 | "with the same PSN and path-id" | the entry of the packet stays; one path |
| ACK during a repetition | 76 | "permitted to complete the transmission" | a packet that has left is not recalled |

## F. Events of the congestion control (§10.3, §10.6.2.1)

| Source | Page | Quote | Ours |
|---|---|---|---|
| Which events exist | 104 | "ACK or a NACK packet is received or when a retransmission event occurs (either due to early retransmission or due to timeout ...)" | S:502, S:536 |
| Skipped events | 103 | "Using two predicates" | none, D 8 |
| `ProcessAckNackCommon`, order | 92 | smoothed RTT, smoothed delay, `fcwnd`, gap, `ncwnd` | S:502 |
| `ComputeAckFabricCongestionWindow` | 90-91 | "if smoothed_delay <= delay_target" | S:505 |
| `ComputeAckNICCongestionWindow` | 91 | "at most once per RTT" | S:508 |
| `ProcessNackResourceExhaustion` | 92 | "ncwnd is reduced by maximum" | S:507; direction and smoothing D 17 |
| `num_packets_acked` | 107 | "reset to zero when any RUE event is generated" | each reply gives its own number |
| `ProcessRetransmit`: count | 92, 100, 105 | "retransmit_count += 1"; "successive ... on the connection"; "cumulative retx_count" | the count of the packet, S:732; both effects in D 11 |
| ... first one | 92 | "if retransmit_count == 1 and HasRttElapsed" | S:539 |
| ... limit | 92, 99 | "else if retransmit_count >= retransmit_limit: fcwnd = min_fcwnd" | S:540; value D 32 |
| ... RTT of the guard | 107 | `rtt_state`: "when RTT information is not available" | S:537; D 19 |
| ... timeout | 92, 109 | "max(retransmit_timeout_scalar * smoothed_rtt, min...)"; "both future packets and existing" | S:546, S:813; D 28 |
| ... gap | 92, 94 | "return [fcwnd, inter_packet_gap, ncwnd, retransmit_timeout]", the old gap | a new gap from the cut window, S:545; D 17 |
| ... `ncwnd`, PLB | 92 | returned unchanged; no path | S:536 |
| Reason `Rto` or `Early` | 105 | `retransmit_reason` | read by no rule of Swift |
| `eack_drop`, `eack_own` | 105 | "potential drop is detected" | read by no rule of Swift, D 6 |
| Is a probe an event | 75, 104 | "the sender retransmits a probe packet" | yes, D 18 |
| When | - | not given | when found lost, D 18 |
| Time markers | 94-96 | two rules, and the bounds | Swift |
| PLB | 96 | "It runs at every ACK event" | S:514; not at a NACK or a repetition (Plb 3, 6) |

## G. Start values and parameters

| Source | Page | Quote | Ours |
|---|---|---|---|
| RTO | 68 | "initialized by the CM based on expected round-trip latencies" | S:483; D 28 |
| `fcwnd`, `ncwnd` | - | not given | S:197; D 31 |
| `RACK.xmit_ts`, `rack_rto`, `tlp_pto` | - | not given | 0, S:603; not read before the first reply |
| Tables 17-20, Swift | 97-99 | no values | S:195 |
| Table 19, PLB | 98 | no values | S:200 |
| Out-of-order Distance Threshold | 69 | "within the ... Threshold are not interpreted to be lost" | S:203; D 31 |
| ACK Coalescing Timeout | 69 | "usually kept small (microsecond level)" | S:219 |
| Max Timeout-Based, Max Early Attempts | 69 | no values | S:221, S:223 |
| All default values | - | none given | S:257; D 31 |

## H. What is taken from Isekai and from the paper

Files of Isekai are under `isekai/`; `gen1`, `gen3` and `rue` are in `isekai/host/falcon/`. The paper is the one of SIGCOMM 2025.

| Rule | Where | Ours |
|---|---|---|
| RACK stops one PSN before its limit | `gen3/rack_retransmission_policy.cc:287`; paper §4.1, "applies only to packets within the Rx bitmap's range" | S:753, D 9 |
| The distance must exceed the threshold | paper §6.1, "the OOO-threshold" | S:741 |
| RACK acts before the timeout of the same moment | `gen3/rack_retransmission_policy.cc:104-108` | S:835, D 21 |
| A resource NACK updates `RACK.xmit_ts` and starts no search | `gen3/rack_retransmission_policy.cc:98-102`, `gen1/packet_reliability_manager.cc:1436` | D 20 |
| T1, T2 and label of the last packet | `gen1/ack_coalescing_engine.cc:315-330` | D 25 |
| Bitmap of 1024 PSNs at the sender | `common/constants.h:80` | S:180 |
| First windows 32 and 64; AR at 2 packets; coalescing 8000 ns | `common/default_config_generator.cc:250, 252, 98, 102` | S:257 |
| RACK factor 0.25, TLP factor 2, shortest probe time 50000 ns | `common/default_config_generator.cc:342, 355, 353` | S:257 |
| `2^4` for AR (Falcon p. 18: "every 8 or 16 packets") | `rue/algorithm/swift.h:1569` | S:257 |
| RACK-TLP as the default | paper §6.1, "7-18% lower goodput than RACK-TLP" | D 31 |

## I. Rules of Isekai that Falcon does not have

None of them is in `Spec.lean`.

| Isekai | Where |
|---|---|
| An ACK after 10 packets without AR; a dropped packet counts as 2 | `gen1/ack_coalescing_engine.cc` |
| The distance is enough when it equals the threshold | `gen1/packet_reliability_manager.cc` |
| OWN: checks of recency are skipped, first transmissions pause, a slack of 64 packets | `gen1/packet_reliability_manager.cc` |
| RACK is skipped if `rack_rto` is longer than the timeout, or after a plain ACK beyond the last EACK | `gen3/rack_retransmission_policy.cc` |
| The probe time includes the coalescing timeout | `gen3/tlp_retransmission_policy.cc` |
| RACK looks at an ACK before the congestion control, also at a stale one | `gen3/reliability_manager.cc` |
| Above the maximum of early retransmissions the packet waits for its timeout | both files of `gen3` |
| `rack_rto` changes only if T1 is later than `RACK.xmit_ts` | `gen3/rack_retransmission_policy.cc` |
| AR on each packet also if only `ncwnd` is at most 2 | `rue/algorithm/swift.h` |
| The timeout is computed at each ACK, and includes the gap | `rue/algorithm/swift.cc` |
