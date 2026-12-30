# NSCC: every branch of the source and where our rule is

Source: *Ultra Ethernet Specification* 1.1 (12 October 2026); page numbers are the printed ones. `L` is a line of `Spec.lean`, `D` a
difference in its header. The last column names the place in `uec.cpp` (`ultraethernet/uet-htsim` at `65ea315b`, `htsim/sim/`) where
that simulator does something else than UE; an empty cell means that it does the same or that it has no such rule.

## 1. Parameters (Table 3-97, pp. 480-481; §3.6.13.3, pp. 481-482)

| Source | Ours | `uec.cpp` |
|---|---|---|
| `config_base_rtt`: "longest path across the fabric of an MTU-sized packet" (p. 480) | `Config` L110, required, D9, D18 | |
| `sender.linkspeed`, `Receiver.linkspeed` (p. 480) | one `linkBps`, D8 | uses the sender's link only (97-99) |
| `MTU`: "Payload MTU + Transport Overhead + 40" (p. 480) | `mtuBytes`, D7 | takes `_mss`, without header, in `alpha`, `fi`, `eta` (124-126) |
| `BDP = min(sender.linkspeed, receiver.linkspeed) * config_base_rtt` (p. 481) | `Config.bdp` L132 | |
| `MaxWnd = 1.5 * BDP` (p. 480) | `Config.maxWndAt` L152, D11 | |
| `target_qdelay`: 0.75 of the base round trip "when trimming is used", else 1.0 (p. 482) | `Config.default` L127, D9 | |
| `Gamma = 0.8` (p. 480) | `decreased` L265 | |
| `alpha = 4.0 * scaling_a * scaling_b * MTU / target_qdelay` (p. 481) | `Config.alphaQ16` L139, D10 | floating point |
| `fi = 5 * MTU * scaling_a` (p. 480) | `Config.fi` L135, D10 | floating point |
| `fi_scale = 0.25 * scaling_a` (p. 480) | L246 | floating point |
| `max_md_jump = 0.5` (p. 480) | `decreased` L265 | |
| `base_BDP = 150000`, `scaling_a = BDP/base_BDP` (p. 480) | in the constants of `fi`, `alphaQ16`, `eta` | |
| `scaling_b = target_qdelay / 0.000012` (p. 481) | cancels in `alpha`, `Config.alphaQ16` L139 | |
| `eta = 0.15 * MTU * scaling_a` (p. 481) | `Config.eta` L142, D10 | |
| `qa_threshold`: "(drop threshold/Plane_BDP -1)*configure_base_RTT", "4*target_qdelay" (p. 482) | `Config.default` L127, D9 | always 4 times the target (119) |
| "set to a high value to disable it when trimming is used" (p. 482) | `none`, `Config.veryLate` L277 | is not disabled |
| `adjust_bytes_threshold = 8 * MTU` (p. 481) | `Config.adjustBytes` L145 | |
| `adjust_period_threshold = config_base_rtt` (p. 481) | `Config.adjustPeriodNs` L148 | |
| `qa_gate = 3` (p. 481) | L290 | |
| `csig_maxdelay_enable = FALSE`, `csig_missing_threshold = 0` (p. 481) | left out, D3 | |
| "SHOULD allow the configuration of all parameters" (p. 481) | three of them, D9 | |
| "Any valid floating-point rounding mode may be selected" (p. 481) | integers, D10 | |

## 2. First values (Table 3-98, pp. 482-483)

All are set in `init` L192.

| Source | Ours | `uec.cpp` |
|---|---|---|
| `cwnd = MaxWnd`, `max_wnd = MaxWnd`, `base_rtt = config_base_rtt`; "start at line rate, using a window around MaxWnd" (§3.6.5.4, p. 454) | the same | the round trip can be given for each path |
| `inflight`, `achieved_bytes`, `received_bytes`, `fi_count`, `qa_endtime`, `bytes_to_ignore`, `bytes_ignored`, `inc_bytes`: 0 | the same | |
| `trigger_qa`, `increase_mode`: FALSE | the same | |
| `last_adjust_time`, `last_dec_time`: "now" (p. 483) | the start of the flow | 0 |
| `inflight` "SHOULD be stored as a signed integer" (p. 483) | `Int`, L165 | |
| `saved_cwnd`, `csig_missing_cnt` | left out, D4, D3 | |
| `pdc.prev_rcvd_bytes` (p. 468) | `prevRcvdUnits`, 0 | |
| the average delay: no first value given | 0, D13 | 0 |

## 3. Before the controller sees an ACK

| Source | Ours | `uec.cpp` |
|---|---|---|
| "if rcvd_bytes > prev_rcvd_bytes" the difference, times 256; else `newly_rcvd_bytes = 0` (p. 468) | `newlyRcvd` L319 | counts exact bytes, without units of 256 (912) |
| "modular arithmetic must be used" (p. 469) | does not wrap, D19, `newlyRcvd_wrapped` L540 | |
| `pkt_tx_state = pdc.find_packet(ACK_PSN)` (p. 469) | `Sender.record` L428 | |
| the packet is not found: open for an ACK | no round trip, D17 | goes on with the average delay (1003) |
| "foreach newly acked packet: unmark_packet_for_rtx", before `NSCC.OnACK` (p. 472) | `controlAck` L489, `onUnmark` L404, D15 | adds the bytes back (675, 755) |
| "If the ACKed data packet had the ip.ecn.ce bit set" the ACK has the m bit (p. 469) | `marked` of `Ack` L324 | |
| `process_ev(Entropy, ...)` (pp. 468, 473) | load balancing, not part of this file | |
| Service time: "ACK.transmit time - PDS_request.arrival time" (p. 441), units of 128 ns (p. 462) | `serviceNs` in ns, D18 | has none |
| service time "0x0 ... MUST be ignored" (p. 463) | subtracting 0 is the same | |
| "0xFFFF indicates service time exceeded 8.38848 ms" (p. 462) | D18 | |

## 4. `NSCC.OnACK` (pp. 483-484): `onAck` L338

| Source | Ours | `uec.cpp` |
|---|---|---|
| the four counters move first, for each ACK | L341 and the four lines after it | |
| `apply_cwnd_penalty(...)`, `rcv_limit_mode` | nothing, D4 | scale 255 and not 127 (933) |
| `!csig_maxdelay_enable`: use the round trip | always, D3 | |
| `rtt_sample != INVALID_RTT`: `update_base_rtt`, then `delay = rtt_sample - base_rtt`, then `update_delay` | L349 and the two lines after it, in this order | |
| invalid sample: "return", so no quick adapt, no case, no fulfilment | L347 | goes on with the average delay (1003) |
| `quick_adapt(is_loss=FALSE, M_Flag, delay)` true: "return" | L353 | |
| `M_Flag == 0 and delay >= target_qdelay`: `fair_increase` | L357 | |
| `M_Flag == 0 and delay < target_qdelay`: `proportional_increase` | L358 | |
| `M_Flag == 1 and delay >= target_qdelay`: `multiplicative_decrease` | L359 | |
| `M_Flag == 1 and delay < target_qdelay`: "No increase or decrease needed" (p. 477) | L360 | |
| tie `delay == target_qdelay` counts as above | `c.targetNs ≤ delayNs` | |
| `(now - last_adjust_time) >= adjust_period_threshold` | L361 | `>` (1341) |
| `or received_bytes > adjust_bytes_threshold` | the same line | |

## 5. `NSCC.OnNACK` (pp. 484-485): `onNack` L384

| Source | Ours | `uec.cpp` |
|---|---|---|
| "this state lookup will fail. CMS takes no further action" (p. 470) | `controlNack` L498 | |
| the packet already waits to be sent again: `OnNACK` runs a second time | nothing, D23 | nothing, the record is gone |
| `inflight -= nominal_pktsize`, first of all | L385 | after quick adapt (1591), so `bytes_to_ignore` is one packet more |
| `calculate_rtt(..., service_time=0, Retx_Flag)`, `update_base_rtt` if valid | L387 | without the test for retransmissions (1568) |
| trimmed: `update_delay(config_base_rtt)` | L390 | the same (1369) |
| trimmed: `bytes_ignored += nominal_pktsize` | L391 | |
| `UET_TRIMMED`, or `UET_TRIMMED_LASTHOP` with `rccc == FALSE`: `trigger_qa = TRUE` | the same line; both reasons, `TrimReason` L365 | |
| `quick_adapt(is_loss=TRUE, M_Flag=1, delay=0)` | L392 | |
| it ran: "don't adjust cwnd again" | L393 | |
| else `cwnd = max(cwnd - nominal_pktsize, MTU)` | the same line, `lessOne` L381 | |
| any other reason: `inflight` and `base_rtt` only; "will elicit a congestion response" only for trimming (p. 469) | does not occur, D20 | |

## 6. `NSCC.OnInferredLoss`, `OnSend`, `CanSend`, `AckRequest`

| Source | Ours | `uec.cpp` |
|---|---|---|
| `cwnd = max(cwnd - nominal_pktsize, MTU)`, `bytes_ignored +=`, `inflight -=` (p. 484) | `onInferredLoss` L396 | without `bytes_ignored` (1297-1301) |
| no `trigger_qa` and no `quick_adapt` here, although "when loss is detected" (p. 478) | as the pseudocode | |
| when a loss is inferred: timeout, SACK bitmap "or in other implementation-defined ways" (p. 470) | the timeout only, D14, `controlTimeout` L507 | the oldest packet at its timeout (2319); more with `sleek` |
| `OnSend`: `inflight += nominal_pktsize`, also if `is_rtx` (pp. 474, 485) | `onSend` L407, `frame` L471 | |
| `CanSend`: `inflight + MTU <= cwnd` (p. 485); "cwnd > (inflight + MTU)" (p. 476) | `canSend` L410, D16 | the size of the packet instead of `MTU` (1133) |
| "MAY be precise and consider inflight+pktsize" (p. 485) | not used | used |
| retransmissions need `CanSend` too (`update_state`, p. 475) | `need` L445 | |
| states IDLE, PENDING, ACTIVE, READY (pp. 458-460, 475) | the pacer, D21, `settle` L454 | |
| `AckRequest` (p. 486) | no effect, D6 | |

## 7. `calculate_rtt` (p. 486), §3.6.13.1 (p. 479), `update_base_rtt` (p. 488)

| Source | Ours | `uec.cpp` |
|---|---|---|
| `rtx_count == 0 and Retx_Flag == FALSE`: valid | `calculateRtt` L223 | |
| `rtx_count == 1 and Retx_Flag == TRUE`: valid | the same | |
| every other combination: `INVALID_RTT` | the same | |
| "a two-bit rtx_count": never, once, more than once (p. 479) | `SendRecord.sentAgain` L467 | |
| "update this timestamp each time the packet is retransmitted" (p. 479) | the same | |
| `ack_arrival_time - (tx_timestamp + Service_Time)` | L225 | |
| `base_rtt > raw_rtt`: new `base_rtt` and `max_wnd = 1.5 * sender.linkspeed * base_rtt`; `cwnd` stays | `updateBaseRtt` L229, D8 | lowers `cwnd` to `max_wnd` with the next ACK (1338, 1353) |
| "SHOULD send a Probe CP" (p. 489) | none, D5 | only with `sleek` |

## 8. `quick_adapt` (pp. 487-488): `quickAdapt` L284

| Source | Ours | `uec.cpp` |
|---|---|---|
| `disable_quick_adapt == TRUE` | left out, D3 | |
| `bytes_ignored < bytes_to_ignore and M_Flag == 1`: true, nothing else | L285 | |
| `else if now >= qa_endtime` | L287 | `>` (1159) |
| `qa_endtime != 0`: the first call only starts the interval | L290 | |
| `trigger_qa or is_loss or qdelay > qa_threshold` (strict) | the same line, `Config.veryLate` L277 | |
| "Average queuing delay" in the table (p. 481), but `delay` of this ACK in the call (p. 484) | the delay of this ACK | |
| `achieved_bytes < (max_wnd >> qa_gate)` (strict) | L290 | |
| `cwnd = max(achieved_bytes, MTU)` | L292 | |
| `bytes_to_ignore = inflight`, `bytes_ignored = 0`, `trigger_qa = FALSE` | the four lines after it | |
| each time the interval is over, also if the window was not set: `achieved_bytes = 0`, `qa_endtime = now + base_rtt + target_qdelay` | L288 | |
| if true: `inc_bytes = 0`, `received_bytes = 0` | both true branches | |
| too early: false, `trigger_qa` stays | L300 | |

## 9. The reactions (pp. 486-489)

| Source | Ours | `uec.cpp` |
|---|---|---|
| `fair_increase`: `inc_bytes += fi * newly_rcvd_bytes` | `fairIncrease` L260 | |
| `proportional_increase`: first `fast_increase`; "if increase_mode: return" | `proportionalIncrease` L254 | |
| `inc_bytes += alpha * newly_rcvd_bytes*(target_qdelay - delay)` | L257 | |
| `fast_increase`: `delay ~= 0` | L243, D12 | |
| `fi_count > cwnd or increase_mode`: `cwnd += newly_rcvd_bytes * fi_scale`, not above `max_wnd`, `increase_mode = TRUE` | L245 | limit applied at the end of the ACK (1353) |
| no delay, but not yet enough bytes: `increase_mode = FALSE`, `fi_count` stays | L250 | |
| delay: `fi_count = 0`, `increase_mode = FALSE` | L251 | |
| "terminated by any sign of incipient congestion" (p. 478), but `fair_increase` and the case without action do not reset `increase_mode` | as the pseudocode | |
| `multiplicative_decrease`: `increase_mode = FALSE`, `fi_count = 0`, in any case | L271 | |
| `avg_delay > target_qdelay` (strict) | L272 | |
| `(now - last_dec_time) > base_rtt` (strict) | the same line | |
| `cwnd *= max(1-gamma*(avg_delay-target_qdelay)/avg_delay, max_md_jump)` | `decreased` L265 | |
| `cwnd = max(cwnd, MTU)`, `last_dec_time = now` | the line after the test | |
| `fulfill_adjustment`: `cwnd += inc_bytes/cwnd` | L304 | |
| `(now - last_adjust_time) >= adjust_period_threshold`: `last_adjust_time = now`, `cwnd += eta` | L305 | |
| `cwnd > max_wnd`: `cwnd = max_wnd` | L307 | |
| `inc_bytes = 0`, `received_bytes = 0` | the last two lines | |
| `apply_cwnd_penalty`: all three branches (pp. 488-489) | left out, D4 | |
| `update_delay`: "add this sample"; `get_avg_delay`: "average delay over the last base_rtt" (p. 489) | `updateDelay` L233, D13 | another sample if there is no mark and the delay is above the target (1406) |

## 10. The receiver (§3.6.13.8-9, pp. 489-490) and the switch

| Source | Ours | `uec.cpp` |
|---|---|---|
| "contains data and pkt is not trimmed and pkt is not a duplicate": `rcvd_bytes += nominal_pktsize` | `countRcvd` L532 | |
| `(pdc.rcvd_bytes + 255) >> 8` | `rcvdUnits` L316 | exact bytes |
| `pds.flags.retx` "is echoed in the ACK message" (p. 479) | `retx` of `AckPacket` L480 | |
| `rcv_cwnd_pend`, `rc`: "may be set to 0 if it is not supported" (p. 480) | 0, D4 | |
| `ooo_count`: "not used by the congestion management algorithms" (p. 463) | not carried, D19 | |
| "ECN-CE flag is set when a packet is dequeued" (p. 441) | D1 | at the end of service (`compositequeue.cpp:94`) |
| ECN thresholds 0.2 and 0.8 `Plane_BDP`, or 0.5 with one threshold; trimming at `Plane_BDP` (pp. 514-515) | in the scenario | |
| "drop threshold ... at least 2 * Plane_BDP and at most 5 * Plane_BDP" (p. 515) | in the scenario | |
| acknowledgements in a traffic class of higher priority (p. 441) | in the scenario | |

## 11. What is not covered

The receiver-credit controller (§3.6.14), both controllers together, TFC (§3.6.15), CSIG (§3.6.13.10, p. 490): D3. One controller for
several connections (§3.6.6, p. 456): D2. `OnNewData` (p. 474) calls nothing in NSCC. `GetEagerEstimate` (p. 460): D22. A flow without traffic for some
time: UE has no rule, D22.

## 12. MRC 1.0 (§8.2-8.4, pp. 54-57)

| Source | Ours |
|---|---|
| "SHOULD implement the NSCC algorithm as defined in the UltraEthernet Specification" (p. 54), version 1.0.1 | UE 1.1 |
| Table 8-1: four cases, with "Request RTT" compared to `target_Qdelay` | the delay is compared, as in UE |
| Table 8-2: SACK `OnACK()`, NACK `OnNACK()`, timer or inferred loss `OnInferredLoss()`, `OnSend()` | `controlAck` L489, `controlNack` L498, `controlTimeout` L507, `frame` L471 |
| Table 8-2: `OnNewData()` | UE: calls nothing in NSCC (p. 474) |
| "can only send when cwnd > inflight" (p. 57) | UE: `inflight + MTU <= cwnd`, D16 |
