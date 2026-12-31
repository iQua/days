# BBR version 3: every branch of the source

Each row quotes a rule, trigger, constant or initial value of draft-ietf-ccwg-bbr-07, and names the line of `Spec.lean` that
states it, or the number of the entry in "Differences from the source" at the head of that file. Pages are those printed in
the draft. A number in parentheses is the line of the text file of the draft.

## §2, constants and definitions

| Source | Where | Here | Note |
|---|---|---|---|
| Volumes in bytes, times in seconds, rates in bytes per second; other units MAY be used | §2, p. 7 (341) | "Units and ranges" | times in nanoseconds |
| C.SMSS: for TCP the payload (SHOULD) | §2.2, p. 7 (365) | `Spec.lean:378` | difference 33 |
| C.has_selective_acks | §2.2, p. 7 (382) | difference 6 |  |
| C.InitialCwnd | §2.2, p. 8 (397) | `Spec.lean:399` | RFC 6928 |
| C.delivered "SHOULD include spurious retransmissions" | §2.2, p. 8 (400) | `Spec.lean:518` | difference 26 |
| C.lost | §2.2, p. 8 (405) | `Spec.lean:563` |  |
| C.inflight: "sent and have not been acknowledged or marked as lost since their last transmission" | §2.2, p. 8 (408) | `Spec.lean:258` | difference 23 |
| C.is_cwnd_limited | §2.2, p. 8 (415) | `Spec.lean:429`, `Spec.lean:905` | difference 30 |
| C.next_send_time | §2.2, p. 8 (418) | `Spec.lean:274` | in 1/1024 ns |
| RS.delivered, RS.delivery_rate, RS.rtt, RS.newly_acked, RS.tx_in_flight, RS.lost | §2.3, p. 8 (421) | `Spec.lean:355` | difference 11 |
| C.cwnd: "C.inflight does not exceed C.cwnd" | §2.4, p. 9 (455) | `Spec.lean:857` | for a whole segment, difference 24 |
| StartupPacingGain 2.77, DrainPacingGain 0.5 | §2.5, p. 9 (471) | `Spec.lean:215` |  |
| PacingMarginPercent 1 | §2.5, p. 9 (484) | `Spec.lean:179` |  |
| DefaultCwndGain 2 | §2.6, p. 9 (492) | `Spec.lean:219` |  |
| LossThresh 2% | §2.8, p. 10 (525) | `Spec.lean:541` |  |
| Beta 0.7 | §2.8, p. 10 (529) | `Spec.lean:551`, `Spec.lean:614` |  |
| Headroom 0.15 | §2.8, p. 10 (533) | `Spec.lean:424` |  |
| MinPipeCwnd 4 * C.SMSS | §2.8, p. 10 (539) | `Spec.lean:396` |  |
| MaxBwFilterLen 2 cycles | §2.11, p. 12 (642) | `Spec.lean:183` |  |
| ExtraAckedFilterLen 10 round trips | §2.12, p. 12 (664) | `Spec.lean:185` |  |
| StartupFullLossCnt 6 | §2.13, p. 13 (693) | `Spec.lean:181` |  |
| undo_state, undo_bw_shortterm, undo_inflight_shortterm, undo_inflight_longterm | §2.15, p. 14 (750) | difference 2 |  |
| MinRTTFilterLen 10 s; "MUST use the standard" value | §2.16.1, p. 14 (778); §5.3.4.2, p. 57 (3184) | `Spec.lean:187` | so it is no key |
| ProbeRTTCwndGain 0.5 | §2.16.2, p. 15 (791) | `Spec.lean:219`, `Spec.lean:730` |  |
| ProbeRTTDuration 200 ms | §2.16.2, p. 15 (795) | `Spec.lean:189` |  |

## §3.7, ECN

| Source | Where | Here | Note |
|---|---|---|---|
| "does not specify a specific response" | p. 19 (1034) | difference 4 | `Ack.ece` is not read |
| "if the connection claims ECN support ... MUST treat any CE marks as congestion" | p. 19 (1036) | difference 4 | it claims none |

## §4.1, the rate sample

| Source | Where | Here | Note |
|---|---|---|---|
| `delivery_rate = data_acked / max(ack_elapsed, send_elapsed)` | §4.1.1.2.4, p. 23 (1275) | `Spec.lean:533` |  |
| State of the connection | §4.1.2.1.1, p. 25 (1364) | `Spec.lean:261` |  |
| C.pending_transmissions | p. 25 (1386) | difference 6 |  |
| C.lost_out, C.retrans_out | p. 25 (1390) | `Spec.lean:440` | "no packet marked as lost waits to be sent again" |
| C.min_rtt "over the lifetime" | p. 26 (1405) | `Spec.lean:963` | updated before the test of the interval |
| C.srtt | p. 26 (1408) | `Spec.lean:916` | difference 1; later the estimator of `Proof/Sack` |
| State of a packet | §4.1.2.1.2, p. 26 (1411) | `Spec.lean:236` | P.packet_id is `stop` |
| Per aggregate (RECOMMENDED with offload) | p. 26 (1414); §4.1.3.1, p. 31 (1713) | difference 28 | each packet has its own state |
| Fields of RS | §4.1.2.1.3, p. 26 (1443) | `Spec.lean:355` |  |
| OnPacketSent: `C.inflight == 0`: both clocks start at P.send_time | §4.1.2.2, p. 28 (1518) | `Spec.lean:890` | difference 8 |
| Else they stay | p. 28 (1518) | `Spec.lean:890` |  |
| P.first_send_time, P.delivered_time, P.delivered, P.is_app_limited, P.tx_in_flight, P.lost | p. 28 (1521) | `Spec.lean:893` |  |
| InitRateSample | §4.1.2.3, p. 28 (1535) | `Spec.lean:355` | RS.rtt = -1 is `none` |
| UpdateRateSample for each newly acknowledged packet | p. 28 (1542) | `Spec.lean:960` |  |
| `P.delivered_time == 0`: already acknowledged | p. 29 (1575) | `Spec.lean:959` | difference 18 |
| `C.delivered += P.data_length`, `C.delivered_time = Now()` | p. 29 (1578) | `Spec.lean:518` |  |
| `!RS.has_data or IsNewestPacket(P)`: the fields of RS, and C.first_send_time | p. 29 (1582) | `Spec.lean:520` |  |
| Neither: only C.delivered and C.delivered_time | p. 29 (1582) | `Spec.lean:525` |  |
| IsNewestPacket: later send time, or the same and a higher id | p. 29 (1597) | `Spec.lean:516` |  |
| `P.delivered_time = 0` | p. 29 (1593) | `Spec.lean:965` |  |
| `C.app_limited and C.delivered > C.app_limited`: clear | p. 30 (1632) | `Spec.lean:530` |  |
| `RS.prior_time == 0`: nothing delivered | p. 30 (1635) | `Spec.lean:531` | difference 18 |
| RS.interval, RS.delivered | p. 30 (1639) | `Spec.lean:533` |  |
| `RS.interval < C.min_rtt`: no rate | p. 30 (1650) | `Spec.lean:535` | RS.delivered stays |
| `RS.interval != 0`: the rate | p. 30 (1653) | `Spec.lean:536` | rounded down |
| CheckIfApplicationLimited at each write, before the data is added | §4.1.2.4, p. 30 (1670) | difference 6 | a flow is written once |
| At the beginning of ACK processing | p. 31 (1685) | `Spec.lean:951` |  |
| At the beginning of a timer | p. 31 (1689) | `Spec.lean:988` |  |
| Its four conditions | p. 31 (1700) | `Spec.lean:439` |  |
| MarkConnectionAppLimited: `max(C.delivered + C.inflight, 1)` | p. 31 (1706) | `Spec.lean:434` |  |
| Lost ACKs | §4.1.3.2, p. 31 (1722) | no rule | the next ACK delivers more |
| ACK frequency (SHOULD, MAY), receive timestamps (MAY) | §4.1.3.3, p. 32 (1741) | difference 5 |  |
| Retransmissions: discard samples shorter than the minimum RTT (MAY) | §4.1.3.5, p. 34 (1862) | `Spec.lean:535` | taken |
| Skip the samples of retransmissions (MAY) | §4.1.3.5, p. 34 (1867) | not taken | the pseudocode does not |
| SACK and timestamps SHOULD be used | §4.1.3.5.1, p. 34 (1872) | needs `sack = true` | each ACK echoes the send time |
| `RS.rtt = Now() - P.send_time`, for an ACK that newly acknowledges data | §4.2, p. 34 (1890) | `Spec.lean:962` | from the segment that caused the ACK; at least 1 ns |
| No ambiguity by retransmission (MUST) | §4.2, p. 34 (1892) | `Spec.lean:961` | the echo |

## §5.2, the order

| Source | Where | Here | Note |
|---|---|---|---|
| OnInit, with each initial value | §5.2.1, p. 38 (2077) | `Spec.lean:282`, `Spec.lean:916` | what it leaves out: difference 19 |
| `BBR.min_rtt = C.srtt ? C.srtt : Infinity` | p. 38 (2079) | `Spec.lean:921` | difference 1 |
| OnTransmit | §5.2.2, p. 38 (2117) | `Spec.lean:888` |  |
| UpdateOnACK: sample, model, control | §5.2.3, p. 39 (2140) | `Spec.lean:831` |  |
| UpdateModelAndState: 11 steps | p. 39 (2145) | `Spec.lean:782` |  |
| UpdateControlParameters: 3 steps | p. 39 (2158) | `Spec.lean:838` |  |
| HandleLostPacket at each packet marked as lost | §5.2.4, p. 39 (2165) | `Spec.lean:573` | difference 22 |
| HandleSpuriousLossDetection | §5.2.5, p. 39 (2171) | difference 2 |  |

## §5.3.1 and §5.3.2, Startup and Drain

| Source | Where | Here | Note |
|---|---|---|---|
| EnterStartup | §5.3.1.1, p. 40 (2208) | `Spec.lean:283`, `Spec.lean:742` | gains: difference 7 |
| CheckStartupDone: `state == Startup and full_bw_reached` | p. 40 (2226) | `Spec.lean:660` |  |
| ResetFullBW | §5.3.1.2, p. 41 (2271) | `Spec.lean:460` |  |
| CheckFullBWReached returns: full_bw_now, no round start, app-limited | p. 41 (2282) | `Spec.lean:645` |  |
| `RS.delivery_rate >= full_bw * 1.25`: reset, new baseline | p. 41 (2284) | `Spec.lean:646` |  |
| Else count; at 3 full_bw_now and full_bw_reached | p. 41 (2288) | `Spec.lean:648` | a round whose sample has no rate counts too |
| CheckStartupHighLoss returns: full_bw_reached, no loss_round_start, no recovery | §5.3.1.3, p. 43 (2358) | `Spec.lean:654` |  |
| "in fast recovery for at least one full packet-timed round trip" | p. 42 (2317) | `Spec.lean:654` | as in the pseudocode: in a recovery at the end of a loss round, a timeout included |
| Less than 6 loss events | p. 43 (2360) | `Spec.lean:655` | each packet marked is one event |
| Loss of at most 2% | p. 43 (2363) | `Spec.lean:656` |  |
| full_bw_reached, `inflight_longterm = max(bdp, inflight_latest)` | p. 43 (2366) | `Spec.lean:657` |  |
| No selective ACKs: any loss | p. 42 (2326) | difference 6 |  |
| EnterDrain | §5.3.2, p. 43 (2385) | `Spec.lean:482` |  |
| CheckDrainDone: `C.inflight <= Inflight(1.0)` | p. 44 (2413) | `Spec.lean:667` |  |
| `round_count > drain_start_round + 3` | p. 44 (2416) | `Spec.lean:667` | difference 15 |

## §5.3.3, ProbeBW

| Source | Where | Here | Note |
|---|---|---|---|
| T_bbr "uniformly randomly distributed between 2 and 3 secs" | §5.3.3.8.2, p. 49 (2735) | `Spec.lean:478` | difference 32 |
| T_reno: 62 or 63 round trips | p. 49 (2739) | `Spec.lean:477`, `Spec.lean:193` | the count starts at 0 or 1 |
| `reno_bdp = min(BBR.bdp, C.cwnd)` | p. 50 (2749) | `Spec.lean:421` |  |
| IsTimeToProbeBW: elapsed, or Reno rounds | §5.3.3.8.3, p. 52 (2862) | `Spec.lean:695` |  |
| PickProbeWait | p. 52 (2872) | `Spec.lean:474` |  |
| IsRenoCoexistenceProbeTime | p. 52 (2880) | `Spec.lean:697` | difference 9 |
| TargetInflight | p. 52 (2887) | `Spec.lean:421` |  |
| EnterProbeBW | §5.3.3.9, p. 52 (2896) | `Spec.lean:668` |  |
| StartProbeBW_DOWN: 7 assignments | p. 53 (2917) | `Spec.lean:485` |  |
| StartProbeBW_CRUISE | p. 53 (2926) | `Spec.lean:492` |  |
| StartProbeBW_REFILL: 7 assignments | p. 53 (2929) | `Spec.lean:495` |  |
| StartProbeBW_UP | p. 53 (2938) | `Spec.lean:508` |  |
| UpdateProbeBWCyclePhase: not full_bw_reached | p. 54 (2975) | `Spec.lean:713` | also for an ACK without data: difference 20 |
| AdaptLongTermModel decided | p. 54 (2977) | `Spec.lean:716` |  |
| Not in a ProbeBW state | p. 54 (2979) | `Spec.lean:724` |  |
| DOWN: time to probe; else time to cruise | p. 54 (2984) | `Spec.lean:718` |  |
| CRUISE: time to probe | p. 54 (2990) | `Spec.lean:719` |  |
| REFILL: at a round start, check_probe_loss and UP | p. 54 (2994) | `Spec.lean:720` |  |
| UP: time to go down, prev_probe_too_high = false, DOWN | p. 54 (3000) | `Spec.lean:721` |  |
| IsInAProbeBWState | p. 54 (3007) | `Spec.lean:223` |  |
| IsTimeToCruise: headroom, then BDP | p. 54 (3015) | `Spec.lean:700` | difference 13 |
| IsTimeToGoDown: precaution | p. 55 (3032) | `Spec.lean:706` | difference 10 |
| Window limited by inflight_longterm: reset the detector | p. 55 (3035) | `Spec.lean:708` |  |
| full_bw_now | p. 55 (3038) | `Spec.lean:709` |  |
| IsProbingBW | p. 55 (3042) | `Spec.lean:228` |  |
| HasElapsedInPhase: `>` | p. 55 (3047) | `Spec.lean:696` |  |
| InflightWithHeadroom: infinite; else at least 1 segment of headroom, at least MinPipeCwnd | p. 55 (3054) | `Spec.lean:424` |  |
| RaiseInflightLongtermSlope | p. 55 (3062) | `Spec.lean:502` |  |
| ProbeInflightLongtermUpward: not limited, or below inflight_longterm | p. 55 (3069) | `Spec.lean:673` |  |
| Raise by `delta * C.SMSS` | p. 55 (3071) | `Spec.lean:676` | delta 0 changes nothing |
| At a round start: new slope | p. 55 (3076) | `Spec.lean:679` |  |
| AdaptLongTermModel: `is_bw_probe_stopping and round_start` | p. 56 (3091) | `Spec.lean:683` |  |
| In ProbeBW and not app-limited: AdvanceMaxBwFilter | p. 56 (3095) | `Spec.lean:685` |  |
| After a precaution without loss: REFILL | p. 56 (3098) | `Spec.lean:686` |  |
| Loss rate too high, or no limit: nothing | p. 56 (3104) | `Spec.lean:688` |  |
| `RS.tx_in_flight > inflight_longterm`: raise | p. 56 (3108) | `Spec.lean:690` |  |
| In UP: ProbeInflightLongtermUpward | p. 56 (3110) | `Spec.lean:691` |  |

## §5.3.4 and §5.4, ProbeRTT and idle

| Source | Where | Here | Note |
|---|---|---|---|
| UpdateMinRTT: min_rtt_expired | §5.3.4.3, p. 58 (3231) | `Spec.lean:728` |  |
| Expired: probe_rtt_cwnd from the old min_rtt | p. 58 (3233) | `Spec.lean:730` |  |
| `RS.rtt >= 0 and (RS.rtt < min_rtt or expired)` | p. 58 (3235) | `Spec.lean:732` | an equal sample does not renew the stamp |
| CheckProbeRTT: entry | p. 59 (3257) | `Spec.lean:765` |  |
| In ProbeRTT: HandleProbeRTT | p. 59 (3265) | `Spec.lean:769` | also at the ACK of the entry |
| `RS.delivered > 0`: idle_restart = false | p. 59 (3267) | `Spec.lean:770` |  |
| HandleProbeRTT: MarkConnectionAppLimited | p. 59 (3277) | `Spec.lean:752` |  |
| No stamp and `C.inflight <= ProbeRTTCwnd()`: start the 200 ms | p. 59 (3278) | `Spec.lean:755` |  |
| Stamp: round done, then CheckProbeRTTDone | p. 59 (3286) | `Spec.lean:759` |  |
| CheckProbeRTTDone: `>` | p. 59 (3292) | `Spec.lean:745` |  |
| ExitProbeRTT: DOWN and CRUISE, or Startup | §5.3.4.4, p. 60 (3328) | `Spec.lean:740` |  |
| HandleRestartFromIdle: `C.inflight == 0 and C.app_limited` | §5.4.1, p. 61 (3366) | `Spec.lean:868` |  |
| idle_restart, extra_acked_interval_start | p. 61 (3367) | `Spec.lean:869` | extra_acked_delivered stays |
| ProbeBW: pace at BBR.bw | p. 61 (3369) | `Spec.lean:870` | difference 17 |
| ProbeRTT: CheckProbeRTTDone | p. 61 (3371) | `Spec.lean:871` |  |

## §5.5.1 to §5.5.9, the model

| Source | Where | Here | Note |
|---|---|---|---|
| InitRoundCounting | §5.5.1, p. 62 (3429) | `Spec.lean:284` |  |
| UpdateRound: `P.delivered >= next_round_delivered` | p. 62 (3450) | `Spec.lean:590` | difference 20 |
| StartRound | p. 62 (3459) | `Spec.lean:457` |  |
| UpdateMaxBw: `rate > 0 and (rate >= max_bw or not app-limited)` | §5.5.5, p. 64 (3564) | `Spec.lean:599` |  |
| The filter; Nichols (can) | p. 64 (3568) | `Spec.lean:600` | difference 31 |
| AdvanceMaxBwFilter | §5.5.6, p. 65 (3602) | `Spec.lean:605` |  |
| One RTT for each ACK: the packet with the latest transmission | §5.5.7.1, p. 65 (3623) | `Spec.lean:961` | one packet causes each ACK |
| Generic min filter (MAY) | §5.5.7.2, p. 67 (3701) | not taken |  |
| UpdateOffloadBudget of TCP: 3 quanta | §5.5.8.1, p. 67 (3721) | `Spec.lean:414` | difference 28 |
| Of QUIC | §5.5.8.2, p. 67 (3733) | not applicable |  |
| UpdateACKAggregation: expected_delivered with the bw of the ACK before | §5.5.9, p. 69 (3815) | `Spec.lean:632` |  |
| `extra_acked_delivered <= expected_delivered`: a new interval | p. 69 (3818) | `Spec.lean:633` |  |
| `extra = min(extra, C.cwnd)` | p. 69 (3823) | `Spec.lean:637` |  |
| Window of 10 rounds, or 1 before the pipe was full | p. 69 (3825) | `Spec.lean:639` | difference 31 |

## §5.5.10 and §5.5.11, loss

| Source | Where | Here | Note |
|---|---|---|---|
| IsInflightTooHigh: `RS.lost > RS.tx_in_flight * LossThresh` | §5.5.10.2, p. 70 (3872) | `Spec.lean:541` |  |
| HandleInflightTooHigh: both flags | p. 70 (3876) | `Spec.lean:549` |  |
| Not app-limited: `max(RS.tx_in_flight, TargetInflight() * Beta)` | p. 70 (3879) | `Spec.lean:551` | this can raise a limit that was lower |
| In UP: DOWN | p. 70 (3882) | `Spec.lean:552` |  |
| NoteLoss: first loss in the round | p. 71 (3932) | `Spec.lean:557` |  |
| is_loss_in_round, loss_events_in_round | p. 71 (3936) | `Spec.lean:558` |  |
| HandleLostPacket: not check_probe_loss | p. 71 (3941) | `Spec.lean:565` |  |
| RS.tx_in_flight, RS.lost, RS.is_app_limited from P | p. 71 (3943) | `Spec.lean:567` | difference 11 |
| Too high: InflightAtLoss, HandleInflightTooHigh | p. 71 (3946) | `Spec.lean:569` |  |
| InflightAtLoss | p. 71 (3955) | `Spec.lean:545` | lost_prefix may be negative, as in the text |
| UpdateLatestDeliverySignals: maxima; end of the loss round | §5.5.10.3, p. 72 (4017) | `Spec.lean:582` |  |
| AdvanceLatestDeliverySignals | p. 72 (4026) | `Spec.lean:773` |  |
| ResetCongestionSignals | p. 73 (4040) | `Spec.lean:464` |  |
| UpdateCongestionSignals | p. 73 (4047) | `Spec.lean:618` |  |
| AdaptLowerBoundsFromCongestion: probing, or no loss: nothing | p. 73 (4055) | `Spec.lean:610` |  |
| InitLowerBounds: each from infinite | p. 73 (4063) | `Spec.lean:612`, `Spec.lean:613` | difference 27 |
| LossLowerBounds | p. 73 (4070) | `Spec.lean:614` |  |
| ResetShortTermModel | p. 73 (4076) | `Spec.lean:468` |  |
| BoundBWForModel | p. 73 (4080) | `Spec.lean:779` |  |
| SaveStateUponLoss | §5.5.11.1, p. 74 (4119) | `Spec.lean:557` | only SaveCwnd: difference 2 |
| HandleSpuriousLossDetection | §5.5.11.2, p. 75 (4150) | difference 2 |  |

## §5.6, pacing rate, quantum and window

| Source | Where | Here | Note |
|---|---|---|---|
| Table of the gains | §5.6.1, p. 76 (4215) | `Spec.lean:215`, `Spec.lean:219` | difference 7 |
| Table of the rate caps | p. 76 (4215) | `Spec.lean:779` | bw_shortterm is infinite in REFILL, UP and, normally, Startup |
| Table of the volume caps | p. 76 (4215) | `Spec.lean:812` | difference 12 |
| `next_send_time = max(Now(), next_send_time)`, `P.send_time`, delay = size / rate | §5.6.2, p. 77 (4261) | `Spec.lean:877`, `Spec.lean:860` | a packet is sent at that time, not planned earlier; difference 29 |
| InitPacingRate, C.srtt or 1 ms | p. 77 (4276) | `Spec.lean:798`, `Spec.lean:836` | differences 1 and 14 |
| SetPacingRateWithGain: full_bw_reached, or a higher rate | p. 77 (4291) | `Spec.lean:803` |  |
| SetSendQuantum: 1 ms, at most 64 KB, at least 2 segments | §5.6.3, p. 78 (4341) | `Spec.lean:808` |  |
| Other quanta (MAY), the smallest feasible (SHOULD) | p. 78 (4346) | difference 28 |  |
| Initial window of the transport | §5.6.4.1, p. 79 (4388) | `Spec.lean:399` | RFC 6928 |
| BDPMultiple: InitialCwnd if there is no RTT sample | §5.6.4.2, p. 80 (4429) | `Spec.lean:410` | BBR.bdp is computed when read |
| QuantizationBudget: offload budget, MinPipeCwnd, 2 segments in UP | p. 80 (4435) | `Spec.lean:414` |  |
| Inflight, UpdateMaxInflight | p. 80 (4443) | `Spec.lean:418`, `Spec.lean:821` |  |
| OnEnterRTO | §5.6.4.4, p. 81 (4510) | `Spec.lean:991` | difference 16 |
| OnEnterFastRecovery | p. 81 (4517) | `Spec.lean:933` |  |
| Exit of a recovery: RestoreCwnd | p. 81 (4521) | `Spec.lean:970` |  |
| SaveCwnd: outside a recovery and ProbeRTT; else the larger | p. 82 (4545) | `Spec.lean:447` |  |
| RestoreCwnd | p. 82 (4551) | `Spec.lean:452` |  |
| ProbeRTTCwnd, BoundCwndForProbeRTT | §5.6.4.5, p. 82 (4564) | `Spec.lean:736`, `Spec.lean:827` |  |
| SetCwnd: full_bw_reached | §5.6.4.6, p. 83 (4599) | `Spec.lean:823` |  |
| Else below max_inflight, or C.delivered < C.InitialCwnd | p. 83 (4601) | `Spec.lean:824` |  |
| Else unchanged | p. 83 (4601) | `Spec.lean:825` |  |
| At least MinPipeCwnd | p. 83 (4603) | `Spec.lean:826` |  |
| BoundCwndForModel | §5.6.4.7, p. 83 (4627) | `Spec.lean:812` |  |

## Appendix A, tests that differ from the pseudocode

| Source | Where | Here | Note |
|---|---|---|---|
| A.2: a loss that ends Startup sets full_bw_now too | A.2, p. 93 (5157) | difference 34 |  |
| A.6: inflight_longterm changes "regardless of the application-limited state" | A.6, p. 94 (5226) | difference 35 |  |

## What RFC 6675 decides (`Proof/Sack`)

| Rule | Here | Note |
|---|---|---|
| Update, IsLost, NextSeg | `Spec.lean:956`, `Spec.lean:846` | difference 24 for the rescue segment |
| Start of a recovery: DupAcks or IsLost, never within one, only at new SACKed octets | `Spec.lean:973` | difference 25 |
| RecoveryPoint, HighRxt, RescueRxt at the start | `Spec.lean:933` |  |
| The first segment goes out at once (4.3) | difference 21 |  |
| End of a recovery | `Spec.lean:969` |  |
| A lost retransmission | difference 22 | only by the timer |
| A timeout: scoreboard, RecoveryPoint, backoff | `Spec.lean:993` |  |
| Restart of the timer | `Spec.lean:908` | `SackSpec.Sender.setTimer` |
