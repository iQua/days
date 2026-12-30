# Packet trimming: every branch of the source

Source: *Ultra Ethernet Specification* 1.1 (October 12, 2026), printed page numbers. "Dn" is difference n in the header of `Spec.lean`. Numbers after `Spec:` are lines of `Spec.lean`. R25 is `lean/LeanGuard/Days/RoceSelective/Semantics.lean`, Queue is `proofs/Proof/Queue/Spec.lean`, Spray is `proofs/Proof/Spray/Spec.lean`. "Ex. n" is a case of `Examples.lean`.

## When a switch trims (§4.1, §3.6.4.4)

| Page | Source | Here |
|---|---|---|
| 591 | "MUST only be performed on valid IP packets that fail buffer admission checks" | Spec:275, only after `Policy.decide` says drop (Queue:171). Ex. 1, 2 |
| 591 | "after [...] the switch next hop lookup has found a valid egress port" | One `Port` per egress link, Spec:223 |
| 591 | "Only packets belonging to the TRIMMABLE category SHALL be trimmed" | `data trimmable`, Spec:196, 276, 279. Ex. 8 |
| 596 | "UET data packets SHOULD be marked as trimmable"; 444: all data of a connection or none | All data of a pair with selective recovery, new or sent again, Spec:194 |
| 591 | "the switch MUST trim the incoming packet" (never one that waits) | Spec:277, the arriving `x`. Ex. 2 |
| 443 | "if a queue would overflow and the packet would be dropped" | Spec:275 |
| 592 | `if pkt.IP.DSCP == DSCP_TRIMMED`: `queue_trimmed.size < drop_threshold` → `enqueue(pkt,queue_trimmed)` | Spec:270, 260; form of the test D2. Ex. 5, 7 |
| 592 | the same, `else: drop(pkt)` | Spec:261. Ex. 5 |
| 592 | `DSCP_TRIMMABLE`: `queue_trimmable.size < drop_threshold` → `enqueue(pkt,queue_trimmable)` | Spec:273, 274; D2, D3, D4. Ex. 1, 10 |
| 592 | the same, `else: trim(pkt)`, room in `queue_trimmed` → `enqueue` | Spec:277, 260. Ex. 2 |
| 592 | the same, no room in `queue_trimmed` → `drop(pkt)` | Spec:277, 261. Ex. 4 |
| 592 | `else: all other packets—normal processing applies` | Data: Spec:279, Ex. 8. Control: Spec:270, 255, Ex. 6 |
| 593 | "dynamic buffer admission thresholds SHOULD also be supported" | Left out, D3 |
| 590 | "Sending a trimmed packet back to the source [...] is not part of this specification" | D18 |

## What the switch makes of it

| Page | Source | Here |
|---|---|---|
| 592 | `pkt.IP.DSCP = DSCP_TRIMMED` | `kind := .trimmed lastHop`, Spec:219; D8 |
| 591 | "larger than or equal to the MIN_TRIM_SIZE parameter" | `minSizeBytes` 64, Spec:120, refusal Spec:181; D7. Ex. 24 |
| 595 | Table 4-1: 20 B (UET over IP), 24 B (over UDP) of IP payload | D7. With UDP and IPv4: 24 + 20 + 18 = 62 ≤ 64. With IPv6 more is needed: set `size_bytes` |
| 591 | "MUST NOT be larger than the original packet size" | `min`, Spec:219; fact Spec:391 |
| 591 | shorter than `MIN_TRIM_SIZE`: "MAY treat the packet as trimmed (without updating its length [...]), or it MAY drop" | The first, Spec:219; D5. Ex. 9 |
| 591 | "Trimming is most effective when it is applied to large data packets"; 592: small ones SHOULD be marked non-trimmable | Refusal `sizeNotSmaller` for a whole pair, Spec:182. A short last packet stays trimmable, D5. Ex. 24 |
| 592 | IP length, checksums, FCS; 593: TTL "exact same behavior" | Not modelled, D8 |
| 443, 594 | other fields, "including the UDP length field", stay as they are | The packet number, `retx` flag, mark and choice stay. The original length is no field: the receiver knows it from the packet number |
| 593 | "SHOULD follow the same path" | The route and the choice do not change, Spec:203 |
| 443 | "cannot be trimmed again" | Spec:270; fact Spec:399. Ex. 7 |
| 592 | "MUST be treated as a new incoming packet for DSCP_TRIMMED" | The same `toHigh` for both, Spec:270, 277 |
| 596 | "DSCP_TRIMMED_LAST_HOP SHOULD be set on packets that are trimmed at the last hop switch [...] destined to directly connected hosts"; 444: MAY | `lastHop` of the port, Spec:263, 277. Ex. 3 |
| 444 | "In the switch, DSCP_TRIMMED_LASTHOP should be treated the same" | `.trimmed _`, Spec:270, 256 |
| 593 | trimmed packets "are still subject to packet loss at the trimming switch, at subsequent switches [...], or at the destination" | Spec:261. Then the timeout of R25. Not lost at the destination |

## Classes, service, marks

| Page | Source | Here |
|---|---|---|
| 596 | "Switches MUST place trimmed packets into a different traffic class than untrimmed data" | `high` and `data`, Spec:223 |
| 596 | "Trimmed and control packets SHOULD be placed in separate traffic classes"; "can use the TC_high traffic class if only two traffic classes are available" | One class, D1 |
| 596 | `DSCP_CONTROL` MUST map to `TC_high`; 446: ACKs and NACKs are `DSCP_CONTROL` | Spec:200, 270. Ex. 6 |
| 446 | Table 3-86: ACKs ≥ `Trimmable_ACK_Size` and RUDI responses are trimmable | No such packets, D10 |
| 446–448 | `DSCP_NO_TRIM` → `TC_low` | `data false`, Spec:271. Ex. 8 |
| 447 | `DSCP_TRIMMABLE_RTX`, OPTIONAL; 515: 1.5 × Plane_BDP | Left out, D9 |
| 445 | each class has "independent packet buffering" | `bytesOf p.data` and `bytesOf p.high`, Spec:272, 260. Ex. 10 |
| 597 | shared class: others than control "SHOULD have a lower drop threshold" | `highLimit`, Spec:254; refusal Spec:186. Ex. 6 |
| 515 | RECOMMENDED: `queue_low.trim_threshold`, `queue_med.drop_threshold`, `queue_high.drop_threshold` = Plane_BDP | No value from us for the first two. The third defaults to the second, Spec:129 |
| 447 | `TC_high` SHOULD receive priority over `TC_low` | Strict, Spec:290 before 291; D6. Ex. 11 |
| 594, 598, 515 | fair queueing, WDRR with 25%, 2:1, or 75% for trimmed packets | Left out, D6 |
| 598 | "cut payload": one class | D18 |
| 597 | several instances of the transport | D18 |
| 594 | "packets with a DSCP_TRIMMABLE codepoint may be subject to ECN marking" | Spec:274, the ramp of Queue:171. Ex. 10 |
| 594 | "SHOULD NOT perform ECN marking on trimmed packets", trimmed here or before | Spec:270, 277. Ex. 7, 10 |
| 594 | they "carry the ECN bits of the original data packet" | Spec:219; fact Spec:396. Ex. 2 |
| 515 | "ECN SHOULD be disabled for queue_med and queue_high" | Spec:270 |
| 68, 441, 477 | marks "when dequeuing [...] rather than enqueuing"; "Switches SHOULD" | An option of the switch: `Proof/Queue/MarkAtDeparture.lean`, D16. With it, `arrive` marks nothing (`m`, Spec:272), and `leave` decides after `serve`. Ex. 25, 26 |
| 594 | "the network will carry just headers, and no useful data" | Possible with a fixed rate, D6 |
| 444, 445 | "PFC SHOULD NOT be used anywhere in a best-effort network"; the same for CBFC | Refusal, Spec:177. Ex. 24 |
| 448–450 | lossless networks: other classes, no trimmed packets | The same refusal |

## The receiver (§3.5.8.2, §3.5.12.7, §3.5.15.1, §3.6.12.4)

| Page | Source | Here |
|---|---|---|
| 377 | "MUST be identified by the value of its ip.dscp field"; lengths MUST NOT be verified | By its kind. The size is no input, Spec:313 |
| 313, step 2a | "Send a NACK with [...] UET_TRIMMED or UET_TRIMMED_LASTHOP"; Table 3-66 (368) MUST; Table 3-71 (377), RUD Request: Yes | Spec:353–357. Ex. 13 |
| 476 | `lastHopTrim = (pkt.ip.dscp == DSCP_TRIMMED_LASTHOP)` | Spec:355. Ex. 14 |
| 371 | codes 0x01, 0x02 | Spec:308. Ex. 13, 14 |
| 313, step 2c | "Drop the received trimmed packet" | `state := r`, `frontierAdvance := 0`, Spec:349; fact Spec:444 |
| 312, 313 (step 2b) | trimmed packets do not establish a connection | A pair needs no set-up |
| 377 | headers "are not used for any purpose beyond generating a NACK" | No look at `received`: a packet that is there gets a NACK too, Spec:352. Ex. 15 |
| 368 | outside the window: MUST NOT; 314, step 4d: NACK `UET_PSN_OOR_WINDOW` | No NACK, Spec:347, 352; D12. Ex. 16 |
| 376 | shorter than `MIN_TRIM_SIZE` and intact: "can be accepted" | Not used, D5 |
| 377 | ROD and RODL Request: NACK, then Go-back-N | Never trimmed, D10 |
| 377 | trimmed ACK: send the request again. Trimmed control packet or NACK: dropped | Cannot happen, D10 |
| 367 | "the NACK MUST set the pds.flags.retx flag" | Spec:356. Ex. 14 |
| 367 | "NACKs MUST use the EV from the packet that triggered the NACK" | `choice`, Spec:357; its own route D11. Ex. 13 |
| 351 | `m` "MUST be set if and only if the packet that triggered the response was ECN-marked" | `ceEcho := x.ce`, Spec:354. Ex. 14 |
| 368 | a limited rate of NACKs is possible | D11 |
| 373 | "NACKs MUST NOT be marked as trimmable" | They are `control`, Spec:200 |

## The sender (§3.5.12.7, §3.5.15, §3.6.12.3, §3.6.10.5)

| Page | Source | Here |
|---|---|---|
| 376 | NACK: "process associated PSN as lost"; 371: Retransmit; 373: "the original packet associated with the PSN" | `applyNack`, R25:628, by Spec:384. Ex. 17, 18 |
| 373 | `nack_psn` below CACK or above the highest sent: no change of state | Below: unchanged. Never sent: refused (`none`), cannot happen. R25:631, 633. Ex. 19 |
| 470 | acknowledged before: "CMS takes no further action" | `outstanding`, Spec:366. Ex. 19 |
| 473 | order in `OnNACK`: `process_ev`, NSCC, `mark_packet_for_rtx` | Text before Spec:365. No controller reads a trim yet, DCQCN is refused, D15 |
| 473 | `reason == TRIM_NACK` → `process_ev(Entropy, NACK)` | Spec:372. Ex. 22, 23 |
| 473 | `else if M_Flag == 1` → `process_ev(Entropy, ECN)` | Spec:372, the same block. Ex. 22 |
| 473 | `else` → `process_ev(Entropy, NO_ECN)`; 444: no input to load balancing | Spec:372, 379. Ex. 22, 23 |
| 511 | "SHOULD ensure that the indicated Entropy is not reused for at least one round-trip time", unless most are congested | `onMarkedFeedback` with `hold_ns`, Spray:462; saturation Spray:455 |
| 373 | "may be retransmitted immediately (within the constraints of the window/credit [...])"; 304: `NACK_Retx_Time` | At its next turn, repairs first, not held by the window of new packets, R25:444, 463; D14. Ex. 17 |
| 373 | "If an ACK arrives for a packet before it is retransmitted, retransmission is not done" | R25:601. Ex. 20 |
| 370, 378 | "Reset the RTO_TIMER", "without exponential increase" | R25:639, 644; one timer per pair, D13. Ex. 17 |
| 370 | "optionally, set retry_count to zero" | Not done: the count of timeouts stays, D13. Ex. 21 |
| 370, 304 | `Max_NACK_Retx_Cnt` (default 5) is optional: "If omitted, NACK retransmissions are included in the RTO counter" | At its largest value, "infinite retry": a NACK is no retry, D13. Ex. 21 |
| 412, 6a | limit exceeded: "PDS declares an error" | Never: this limit is infinite, D13. Only timeouts end a pair, R25:659 |
| 412, 6b | the NACK is lost: the timer | R25:657 |
| 469 | trims "will elicit a congestion response" | Not at a fixed rate, D6. DCQCN has none: refusal `dcqcnPair`, Spec:180, D15. Ex. 24 |
| 470, 485 | NSCC: `inflight`, `trigger_qa`, window | Row R42 reads `Nack.reason`. A trim at the last hop counts there, unless RCCC runs (444) |
| 510 | with oblivious spraying the repair takes another path "with high probability" | The repair chooses a path like every packet, Spray |

## Initial values

An empty port, all counts 0 (Spec:236). `size_bytes` 64 (D7). `control_capacity_bytes` = `trimmed_capacity_bytes`. No other state.
