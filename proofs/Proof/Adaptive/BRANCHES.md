# DRILL: every branch of the source and where it is

Source: S. Ghorbani et al., "DRILL: Micro Load Balancing for Low-latency Data
Center Networks", SIGCOMM 2017, pages 225–238. The whole paper was searched,
not only §3.2.2. "Difference n" is number n in the list at the top of
`Spec.lean`. Lines are lines of `Spec.lean`. "Case n" is in `Examples.lean`.

## The rule

| Source | Quote | Here | Case |
|---|---|---|---|
| §3.2.2, p. 228: trigger | "Upon each packet arrival" | `Switch.step`, `.arrival` (244): the choice comes first, then admission | 8 |
| §3.3, p. 230: unit of choice | "for each packet, independent of other packets of the same flow" | No flow state. A retransmission is a new packet | 8 |
| §3.2.2, p. 228: which packets | "Upon each packet arrival"; "whenever more than one next hop is available for the destination of a packet". No kind is exempt: the paper names ACKs only as TCP's duplicates (§3.3) | `Switch.route` (212) knows only the destination, so ACKs and other feedback choose as data does. PFC and credit frames end at the port. Difference 3 | 14, 14b, 14c |
| §3.2.2, p. 228: condition | "whenever more than one next hop is available for the destination of a packet" | `Switch.select` (191): no candidate, one, several | 13 |
| §3.2.2, p. 228: candidates | "a set of candidate next-hops for each destination … such as the shortest paths used by ECMP" | `nextHops` (122) | 7 |
| §3.2.2, p. 228: samples | "randomly chooses d out of N possible output ports" | `samples` (145). Difference 4 | 6 |
| §3.2.4, p. 229: distinct samples | "the probability that it chooses I as a sample is d/N" | `samples_valid` (301). Difference 4 | 6 |
| §3.2.4, p. 230: d = N | "nullifies the benefit of randomization" | With two candidates both are sampled. No special rule | 6 |
| §3.2.2, p. 228: comparison | "finds the one with the current minimum queue occupancy between these d samples and m least loaded samples from previous time slots" | `choose` (158), `choose_least` (310) | 1, 2, 3 |
| the same sentence: "current" | the length of a remembered port is read now | `Switch.load` (184) reads the state at each decision; the memory holds no length | 3b |
| Ties | silent. Footnote 3 (p. 230) treats equal lengths only as a bound | `lighter` (153): strictly fewer bytes. Difference 7 | 4, 4b |
| §3.2.2, p. 228: route | "routes its packet to that port" | `Switch.step` (242). A queued packet keeps its port | 9b |
| §3.2.2, p. 228: update of the memory | "Finally, the engine updates its m memory units with the identities of the least loaded output queues among the samples" | `Switch.select` (200): the chosen port. Another reading compares again after the packet has joined. Difference 9 | 8, 12 |
| Full port | silent | `QueueSpec.arrival` drops at the chosen port, and the decision counts. Difference 10 | 11 |

## State and initial values

| Source | Quote | Here | Case |
|---|---|---|---|
| §3.2.1, p. 228: engines | "one centralized engine" or several, "parallel and independent" | One. Difference 1 | |
| §3.2.2, p. 228: memory of an engine | "the engine updates its m memory units" | `memory` (171). `nextHops_choice` (323): all destinations with a choice share one set of candidates at a switch, so per engine and per set are the same | 7, 8 |
| Initial memory | silent | none (179). Difference 8 | 5 |
| State of the random choice | "randomly" | `decisions` (173), initially 0 | 6, 8 |
| §3.1, p. 228: state per flow | "independent of the number of flows" | none | |

## The queue length

| Source | Quote | Here | Case |
|---|---|---|---|
| Unit | silent; §3.2.3, p. 229: "balance out the packet size variances" | bytes. Difference 5 | 4b |
| §3.2.1, p. 228: the arriving packet | "does not include the packets that are just entering the queue" | The choice reads the queues before admission | 8 |
| §3.2.1, p. 228: when it starts to count | "until after they are being fully enqueued. Our simulator models this behavior" | At once, for the next event. Difference 11 | 8, 10 |
| The packet in service | silent. The plotted lengths (§3.2.3, p. 229) exclude it, but they are not the compared ones. Figure 2 (p. 229) speaks against a choice that ignores it | counted with its whole size until its completion, `Switch.load` (184). Difference 6 | 9, 9b, 9c |
| §3.2.1, p. 228: extent | "on a per-port basis" | The whole port, all classes (184) | |
| §3.2.4, p. 229: service | "FIFO queues" | `QueueSpec.Port`; other disciplines change only which packet leaves | 9b |
| §3.2.1, p. 228: delayed or less precise lengths | "we leave a study of such switches to future work" | not modelled | |

## Constants

| Source | Quote | Here |
|---|---|---|
| d = 2, m = 1 (§1, p. 226) | "two random ports plus the previously least-loaded port" | `samples`, `memory`. Difference 2 |
| d = 2, m = 1, one engine (§4, p. 232) | "unless stated otherwise, we use single engine switches under DRILL(2,1)" | Differences 1 and 2 |
| Other d and m (§3.2.3, p. 229) | "Too much memory and too many choices may degrade performance" | not offered. Difference 2 |
| Hash tags | none in the source | `tagFirst` (137), `tagSecond` (140). Difference 4 |

## Reordering, asymmetry and failures

| Source | Quote | Here | Case |
|---|---|---|---|
| §1, p. 226 and §3.3, p. 230: shim at the receiver | "optionally deploy a buffer in the host GRO layer" | none. Difference 13 | |
| §3.3, p. 230: transport | "the actual TCP implementations taken from Linux 2.6", without the shim | `accept` (291): the transports that spraying admits, TCP among them. Go-back-N is refused | 15 |
| §3.4.1, p. 231: symmetric paths | "the same number of hops", and links "traversed by the same set of source-destination pairs" | True on the admitted fabrics, whose links do not fail | 7 |
| §3.4.1, p. 231: a host without a link | "flow to and from h is removed equally from all links" | Leaves may have different numbers of hosts | |
| §3.4.1, p. 231: Quiver, components, weights | "largest subsets that contain only paths that are symmetric with each other" | none. Difference 12 | |
| §3.4.2, p. 232: flow classification | "By hashing the 5-tuple header of each packet like ECMP, DRILL assigns it to a component" | One component, so nothing to choose. Difference 12 | |
| §3.4.3, p. 232: links of different rates | "same stage links with different capacities" | `uniform` (277), refusal `unequalRates` (283) | 15 |
| §3.4.3, p. 232: several cables between two switches | "imbalanced striping" | Does not occur: the fabrics have one cable per pair | |
| §3.4.1, p. 231 and §4: failed links | "purge the failed entries from forwarding tables" | none. Difference 12 | |
| §4, p. 232: a variant for comparison | "per-flow DRILL", which pins a flow to its first choice | not offered | |

# PFC beside DRILL

Lines are lines of `PfcSpec.lean`, cases are in `PfcExamples.lean`. The PFC rules themselves are
those of `Proof/Pfc/`. IEEE Std 802.1Qbb-2011 is quoted from the text in days-gpu
`evidence/proof/coverage/C5c/citations/ieee8021q/`.

## The rule

| Point | Source | Here | Case |
|---|---|---|---|
| Does the choice see a pause? | **Open in the source.** DRILL compares "the current minimum queue occupancy" (§3.2.2) and has no lossless network. Spectrum-X §4.1 scores "every egress port in the ECMP group by its current queue depth". htsim compares pauses only with `-ar_method pause`, `pq`, `pb` or `pqb`; its default is `compare_queuesize` | No. `choice_blind` (782) | 1a, 2a |
| Who counts | 802.1Qbb §36.2.1: "when appropriate (e.g., when an input buffer reaches a certain threshold)" | Each port, for each incoming link and class: `State.monitor` (132). Days' own choice, as without this policy | 1 |
| Who holds a pause | **Open in the source.** The standard has one `Priority_Paused[n]` per port (§36.1.3.2), since a link has two stations (§36.1.2). It does not divide a station | The switch, one holder for all its ports. It is the origin of the frame: `step_frame` (1063) | 1b |
| When a frame goes out | the same | The first PAUSE and the last RESUME: `State.others` (174), `State.send` (179), `step_tells` (875) | 1b–1e |
| When the neighbour goes on | the same | When no port of the switch asks for the class: `run_told` (1121), `neighbour_open` (1156) | 1c, 1d |
| Incoming link of a packet | none: Days' own books | Recorded by the arrival (219), read by the start (256). `State.Ok` (437), `step_ok` (579) | 1, 4 |
| Place in the queue | the disciplines' own specifications, and `PfcControl.Port`: "in physical order" | The arrival names it, as the answer of the discipline: `join` (192). `Switch` keeps the same packets in the order of arrival (`State.Ok`) | 3f, 3g |
| Packet in service | 802.1Qbb §8.6.8 restricts what "is not available for transmission". It stops no transmission | It finishes: `.complete` (266) | 2b |
| Service of a paused port | §8.6.8: "a frame of priority n is not available for transmission if that priority is paused … on that port" | `State.contenders` (137), then the discipline | 3a–3e |
| Request to start after an arrival, a completion or a RESUME | `SwitchRole.arrival`, `SwitchRole.completion`, `PfcControl.wake`: an arrival names its own packet, the other two the first open packet in physical order | The same, under FIFO, SP, DRR, WRR and WFQ: `arrival_is_pfc` (700), `complete_is_pfc` (734), `control_is_pfc` (326) | 2b, 3f |
| A frame at a port | `PfcControl.step` | `.control` (234), `control_is_pfc` (326) | 1, 2b |
| Headroom | §O.1: "sufficient receive buffer to absorb the data that can continue to be received" | The reserve of the link at **every** port: `Room` (1196), `arrival_fits` (1349), `lossless` (2166) | 4 |
| What the neighbour may send | §8.6.8 for the class; one packet at a time from the busy port | Derived: `switch_talks` (1658), `card_talks` (1769), `Net.Good.obeys` (1927). Assumed: order and times of events, and the numbers of the link (`Net.Next` (1849), `Built` (1907)) | 4 |
| Room in the queue of the port | none: Days counts in the queue too | `port_holds` (1515). No check demands it, under any policy (`l2.mdx`) | |
| Deadlock | Dally and Seitz, as in `Proof/Pfc/Scope.lean` | `choosable_rises` (2328), `no_deadlock` (2376) | 5 |

## What stays refused beside PFC and Adaptive

| Combination | Reason |
|---|---|
| Link credits | One link has one flow control. Credits under Adaptive are not specified |
| Trimming | It exists for networks that lose packets. PFC refuses it under every policy |
| Go-back-N, and with it Swift and HPCC; Falcon; BBR; PLB | They are refused under Adaptive without PFC: reordering, or paths of their own |
| Unequal rates or delays in one stage | As under Adaptive without PFC |
| Partitioned runs, the viewer, serving grafts, the ECMP manifest | They need one path per flow or one port per process |
| WFQ on GPUs | No GPU runs WFQ |

Without `policy = "Adaptive"` nothing changes: a port is a process, and it holds its own pauses.
