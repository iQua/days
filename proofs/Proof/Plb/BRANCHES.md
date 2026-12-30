# PLB: every branch of the sources and where it is

`S:n` is line `n` of `Spec.lean`. `D n` is point `n` of "Differences from the source" in its header. "Swift" is `Proof/Swift/Spec.lean`. "Isekai" is the Falcon simulator of the authors of Falcon, commit `ab3a0282dbfba6edcdf80786efdcef006ddaa6c8`; it only settles what the text leaves open.

## A. Falcon 1.2.0 (decides)

### The rule (§10.4)

| Source | Page | Quote | Ours |
|---|---|---|---|
| When it runs | 96 | "It runs at every ACK event" | `onFeedback` S:226, `runsPlb` S:204; D 2, D 3 |
| Order after Swift | 97 | "before Swift adjusts them at the current ACK event" | S:226-231: Swift's step first, windows from before it (S:212-216) |
| `old_window_size` | 97 | "the minimum of fcwnd and ncwnd" | `effectiveCwndQ16 before`, S:216 |
| Start of the call | 97 | "reroute = false" | second part of each result, S:182-188 |
| Packets of the round | 97 | "plb_packets_acknowledged + num_packets_acked" | S:177 |
| Congested ACK | 97 | "smoothed_delay > delay_target * plb_target_delay_multiplier" | `congestedAck` S:164; strict, a tie is not congested |
| All its packets count | 97 | "new_packets_congestion_acknowledged += num_packets_acked" | S:178, first case |
| ACK not congested | 97 | no `else` | S:178, second case: the count stays |
| Round ends | 97 | "new_packets_acknowledged >= old_window_size" | `roundEnds` S:168, S:179; a tie ends it |
| Fraction | 97 | "congested_frac = ... / new_packets_acknowledged" | multiplied out in `roundCongested` S:172; D 5; never a division by zero, S:352 |
| Clean round | 97 | "if (congested_frac < plb_congestion_threshold): plb_reroute_attempted = 0" | S:186 |
| Congested round | 97 | "else: plb_reroute_attempted += 1"; text: "no less than" | S:172 (a tie is congested), S:181, S:184 |
| Move | 97 | "if (plb_reroute_attempted >= plb_attempt_threshold): reroute = true" | S:181-182 |
| Move resets the row | 97 | "plb_reroute_attempted = 0" | S:182 |
| End of round resets the counts | 97 | "plb_packets_congestion_acknowledged = 0, plb_packets_acknowledged = 0" | S:182, S:184, S:186 |
| Round goes on | 97 | "else: ... = new_packets_acknowledged" | S:188 |

### Parameters, state, inputs, outputs

| Source | Page | Quote | Ours |
|---|---|---|---|
| Table 19 `plb_target_delay_multiplier` | 98 | "above which the ACK is considered to reflect congestion" | S:113; range D 12, default D 11 |
| Table 19 `plb_congestion_threshold` | 98 | "above which PLB considers the RTT as congested" | S:115. "Above" here, "no less than" and `<` in §10.4: §10.4 decides |
| Table 19 `plb_attempt_threshold` | 99 | "above which PLB conducts a rerouting" | S:117. The same: `>=` of §10.4 decides |
| Default values | - | none given | D 11, S:121 |
| Table 21 `num_packets_acked` | 100 | "Number of acked packets since last Ack" | S:212-213; D 3 |
| Table 24 `num_packets_acked` | 107 | "the counter reset to zero when any RUE event is generated" | D 3: packets of a buffer NACK are in no round |
| Table 24, the same | 107 | "Counter saturates" (10 bits) | D 5 |
| Table 22 `plb_packets_acknowledged` | 100 | "in the current RTT" | S:134 |
| Table 22 `plb_packets_congestion_acknowledged` | 100 | "that are congested" | S:136 |
| Table 22 `plb_reroute_attempted` | 100 | "Number of consecutive RTTs that are congested" | S:138 |
| Tables 24, 25 `plb_state` | 106, 108 | "CC state related to Protective Load Balancing" (24 bits) | the three fields above; D 5 |
| Initial state | - | not given | zeros, S:144 (Isekai: "An initial value of 0 for PLB state") |
| Table 23 `randomize_path` | 101 | "a path change, using the IPv6 flow label" | `moved`, and `moves + 1` at S:182 |
| Table 25 `flow_label[3:0]` | 109 | "Four 20-bit flow label values" | one label of 20 bits, S:244, S:271; D 1, D 9 |

### What the rule reads from Swift (§10.3)

| Source | Page | Quote | Ours |
|---|---|---|---|
| `smoothed_delay` | 92 | "smoothed_delay = GetSmoothed(...)" before the windows | the value after the step, S:214 |
| `delay_target` | 91 | "delay_target = FabricDelayTarget()", before `fcwnd` changes | `delayTarget` with the old window, S:208, S:215; D 4 |
| `fcwnd`, `ncwnd` | 90-91 | changed after the target is read | `before`, S:216 |
| NACK, common part | 92 | `ProcessAckNackCommon` | a loss NACK of Days is an ACK event with a bitmap, D 3 |
| NACK for resource exhaustion | 92 | `ProcessNackResourceExhaustion`: no call of PLB | S:205, `kind != .resourceNack` |
| Retransmission | 92 | "return [fcwnd, inter_packet_gap, ncwnd, retransmit_timeout]": no path | `onTimeout` S:234; D 6 |
| Stale ACK or NACK | 84, 85 | "must discard" | S:205, `before.sndUna ≤ h.acknowledgment` |
| Last ACK of a flow | - | not a case of Falcon (connections stay) | S:205, `h.acknowledgment < c.totalBytes`; nothing left to send |

### Events and queues (§10.6)

| Source | Page | Quote | Ours |
|---|---|---|---|
| Which events exist | 104 | "when a ACK or a NACK packet is received or when a retransmission event occurs" | S:204, S:234 |
| Skipped events | 103 | "Using two predicates, the packet delivery layer decides whether to enqueue an event" | D 2: none is skipped |
| Result queue | 107 | "produces a CC result into this queue for every CC event" | D 2: at once |

### Which packet has which label

| Source | Page | Quote | Ours |
|---|---|---|---|
| Switches hash the label | 16 | "perform ECMP hashing over packet header fields (including the IPv6 Flow Label)" | S:293-305; D 10 |
| A move changes the label | 16 | "reroute traffic by changing the flow label" | S:271, S:275 |
| New packets | 71 | "associates each outgoing packet with a specific path ... by assigning a 20-bit flow label" | label read when the card takes the packet, `onFrame` S:279 |
| Packets under way | 71 | the label is a field of the packet | keep their label, S:279 |
| Early retransmission | 74 | "the remaining bits of the flow-label can be changed" | the present label, S:279 (Isekai: "Return the up-to-date flow label") |
| Retransmission after a timeout | 76 | "with the same PSN and path-id as the original packet" | the same; one path, so all bits are free, D 1 |
| ACK | 77 | "The ACK packet uses the same flow label as the corresponding path and so the flow label of the incoming packet is also stored" | `feedbackLabel` S:286, `feedbackRank` S:301 |
| NACK | 77 | nothing about its label | as an ACK, D 13 |
| First label | - | not given | `moves = 0`, D 9 |
| Several paths, scheduler, path-id bits | 69, 71-72 | "00b, 01b, 10b and 11b" | left out, D 1 |

## B. The PLB paper (SIGCOMM 2022)

| Source | Page | Quote | Ours |
|---|---|---|---|
| Alg. 1, line 2: ECN | 209 | "is_congested = (ACK has CE echoed)" | not for Swift; the delay decides |
| Alg. 1, line 6: Swift | 209 | "ACK RTT > swift_target_delay" | Falcon: smoothed fabric delay, times a multiplier (S:164) |
| Alg. 1, lines 10-13 | 209 | "pkts_congested += pkts_acknowledged" | S:177-178 |
| Alg. 1, line 14 | 209 | "for every round trip do" | Falcon: a window of packets, S:168 |
| Alg. 1, lines 15-18 | 209 | "pkts_congested ≥ K * pkts_delivered", `K = 0.5` | S:172, D 11 |
| Alg. 2, line 2, first case | 210 | "congested_rounds ≥ M AND pkts_in_flight = 0", `M = 3` | left out, D 8 |
| Alg. 2, line 2, second case | 210 | "congested_rounds ≥ N", `N = 12` | S:181 |
| Alg. 2, line 2, third case | 210 | "RTO_retransmit" | left out, D 6 |
| Alg. 2, lines 3-4 | 210 | "Assign flow to a new random flow label; congested_rounds = 0" | S:182, D 9 |
| When the label changes | 210 | in `SendDataPacket()` | Falcon: at the ACK. The next packet has the new label in both |
| Pause after a timeout | 211 | "randomly selected between one to two times the expected recovery time" | left out, D 7 |

## C. Linux v6.12, `tcp_plb.c`

| Source | Quote | Ours |
|---|---|---|
| `tcp_plb_update_state` | `if (cong_ratio < ...cong_thresh) consec_cong_rounds = 0; else if (... < rehash_rounds) ...++` | S:172, S:184, S:186 |
| `tcp_plb_check_rehash`, forced | `consec_cong_rounds >= ...rehash_rounds` | S:181 |
| `tcp_plb_check_rehash`, idle | `!tcp_sk(sk)->packets_out && ... >= ...idle_rehash_rounds` | left out, D 8 |
| `pause_until` | "Upon RTO, disallow load balancing for a while" | left out, D 7 |
| `tcp_plb_update_state_upon_rto` | `plb->consec_cong_rounds = 0` | left out, D 6 |
