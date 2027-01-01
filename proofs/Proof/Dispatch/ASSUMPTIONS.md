# Scalar dispatch and the scheduling model

**Proved** for a run that returns without an error, under the premises below: two theorems
bind all nine handler bodies for a whole run. They build on [Production.lean](Production.lean),
which proves that a successful return of the extracted Scalar driver has a canonical execution
through the requested cut. The public statement [ExecutionSpec.lean](ExecutionSpec.lean) covers
the callback batches and the ordered pending suffix.

## The two theorems about a whole run

A run is one run of the shipped Scalar driver, from the state that `new` returned to the return
of the loop. Both theorems say that it is an execution of the model with lawful bodies, so F1 to F5
hold for it, and that the engine has recorded what the model has (`Ledger.Sees`): the summary counters
in every mode and, in Full observation, the recorded packets, the departures and the arrivals.

- *`first_run`* ([Complete.lean](Complete.lean)) covers runs without Swift, including constant sources, TCP with and without SACK,
  RoCE (Go-back-N and selective repeat), NSCC, DCQCN and HPCC on queue pairs, collectives, the five disciplines,
  PFC and credits, packet trimming with the mark at departure, and per-packet spraying without HPCC.
- *`first_swift_run`* ([SwiftComplete.lean](SwiftComplete.lean)) covers runs with Swift or Falcon, also together with
  the others and with a path table (`SPRAY`), without HPCC. The validator refuses HPCC with either. Swift and Falcon can have paths only
  through the labels of PLB.
- *`whole_run`* ([WholeRun.lean](WholeRun.lean)) joins the two in one statement, for the four flags of the
  driver. It covers what they cover, and no more.
- *`Screened.residents`* ([Residents.lean](Residents.lean)) is about the end of such a run: the packets
  that a successful call of `resumable_packets` returns, which a later run needs, are those that the model lists.
- *`run_on_spec`* ([Run.lean](OnSpec/Run.lean)) and *`swift_run_on_spec`* ([SwiftRun.lean](OnSpec/SwiftRun.lean)) are about
  the protocols. Each step of a run without Swift has a row of `OnSpec` ([OnSpec.lean](OnSpec.lean)), and each step of a run with
  Swift a row of `SwiftOnSpec`. There is no list of exceptions. The row of a protocol says that the step is one of its specification. Each row
  names its event and what must hold before the step, and it fixes the result: the state of the LP, the events that the step sends, and the
  timer that it cancels. These things a row leaves free, and the rows of Swift and the rows with stages have more exceptions (below):
  - The packet references, the departures, the arrivals and the records of a step: `whole_run`.
  - The look-up table of the stages (`index`) in the rows for data at a receiver and in the rows with stages. It is not a part of a protocol.
    In each state of a run it agrees with the stages of the host (`Still.indexed` in [Facts.lean](Facts.lean)).
  - The deadline of a queue pair that has no timer running. The specification does not read it then. `SendersStand`
    ([HostStands.lean](OnSpec/HostStands.lean)) fixes the status, the tick and the counters of open bytes of each queue pair in each state of
    a run.
  - The words of the bitmaps of a sender or a receiver with selective repeat, of which a row reads the bits inside the window.
- *`Falcon.whole_on_spec`* ([FalconWhole.lean](OnSpec/FalconWhole.lean)) follows one Falcon pair in the Swift
  dispatcher. A `Whole` contains a single trace and a `Numbered` step for every frame. Each step gives the ordinary
  `SwiftOnSpec` row, the synchronized cuts on either side, the pair's actions at that call, and the change in its
  [book](OnSpec/FalconBook.lean). This includes switch frames and calls to other hosts.
  - `History.follow` carries the book over `Through`. The sender is either waiting for its stage or running with
    `Known`, a bound on the time of its last action, and the occupancy of the card. At release the stage supplies
    the start time. A turn at the card gives the end of serialization and the time of the next possible frame.
  - The receiver carries `Hears` and the status of its ACK timer. The pulse can be idle. A duplicate packet can
    create a debt after the sender has finished. Transport completion places no requirement that the peer be idle.
  - The history relates packets in flight to the transmissions that produced them. An extended ACK travels
    with its bitmap. Its timestamp, label and reply row are used together. The sender obtains any PLB
    parameters from the flow's own entry. The checked delay and serialization give a positive round trip.
  - The timer proof uses the pending queue at each cut. It distinguishes a stale expiry from a live one,
    accounts for removal of a superseded timer, and keeps an equal-time replacement at its original key.
  - [The prefix for the handlers](OnSpec/Prefix.lean) starts at the image with no frames. The dispatcher
    reconstructs it within this run to use the checked timer, packet and table invariants. This is independent
    of the pair history at a saved cut. Only the pair theorem for a continuation takes that earlier history.
    [Accept](../Accept/ASSUMPTIONS.md) lists what the validator supplies for any image and what a saved pair needs.
- *`Nscc.whole_on_spec`* ([NsccWhole.lean](OnSpec/NsccWhole.lean)) follows one selective pair with an NSCC controller.
  It combines the ordinary or Swift row at each frame with the precise controller and receiver laws. The same history
  appears at both sides of each cut. [History.lean](OnSpec/History.lean) carries packets in flight and the states of
  all other hosts. [Through.lean](OnSpec/Through.lean) reconstructs the synchronized cuts using the driver tables,
  operations and other premises of `whole_run`. The machine and execution definitions are unchanged.
  - `PlacedPair` fixes the source LP, slot and flow of the generator. The driver has unique state ownership and the
    validator checks one sender per flow. A selected sender has a selective table, so `selectiveOn` holds.
  - For a fresh pair (`high_ord = 0`), the validator's sender, receiver, packet and time checks supply the initial
    history and the bound `stop_time_ns ≤ NsccProof.maxTimeNs`. A blocked pair waits for its stage. The real start
    writes the NSCC controller at the time of the release. `HostsStart.nsccRows` uses the validator's recovery
    invariant only where a control entry exists.
  - At a saved cut after a send, the caller supplies the history at that cut. This includes `Known` with its
    `Holds`, `Story` and `Limits`, the sender clock, `Hears` for the receiver, and the origins of packets in queues
    and on links. The validator alone cannot reconstruct which transmitted copy a packet names.
  - [NsccOutputs.lean](OnSpec/NsccOutputs.lean) fixes the sender update, packet and timers. Only a frame adds
    a copy. An ACK waits in the receiver's queue until service stamps it. A switch may mark a packet or replace
    data with a trimmed header. The header and its NACK still name the same copy. No proof requires FIFO delivery
    or eventual delivery.
  - `SwitchArm.Facts.nscc` remembers whether a packet is an NSCC ACK. The packet keeps this bit
    through both header writes. The model image still gives it the feedback lane. For a new NSCC ACK,
    `Edges.Fits` names a selective receiver in the original image. The receiver arm proves this from
    the table that it updates, using `Still.records`. The other reply arms rule out the NSCC tag.
- *`Bbr.whole_on_spec`* ([BbrWhole.lean](OnSpec/BbrWhole.lean)) follows one TCP flow with BBR in the same way: each ACK, timeout and departure
  event of the flow is the step of the specification with this name.
  - `Placed` says where the sender of the flow is, that no other sender has this flow, and that the token of its departure events is a packet of the
    image that belongs to no other sender. [RunBbr.lean](../Accept/RunBbr.lean) proves it for an accepted image.
  - `initial` is the history at the first cut. For a flow that has sent nothing, `Found.initial` proves it.
  - `Leaves` lists the limits at which the history ends. [Accept](../Accept/ASSUMPTIONS.md) gives them in numbers.
- *The general rows* hold only if no protocol has a step due. `hostIdle` takes a timer only if it is not one of a queue pair and no TCP
  sender waits for it, and a wake-up only if the card takes nobody. In a run
  without HPCC each row of a switch that sends or takes a packet names the kind of the port. With HPCC, `SwitchStep` fixes the step.
  [WrongSteps.lean](OnSpec/WrongSteps.lean) rules out steps such as a due timeout that the host ignores,
  a packet that never joins the queue, or a credit return after which the telemetry of HPCC is lost.
  Some theorems rule out every row. Others rule out the row of a particular protocol.
- *What no protocol specifies.* For the wake-ups, times and events of a switch (`SwitchStep`), and for the records and references of a
  step (`whole_run`), the theorems say that the step is as the model of the shipped handlers has it. That is no statement about a specification.
- *At least one row, not exactly one.* The theorems say that each step has a row. The kind of the event, the kind of its packet and the state
  before the step say which rows can hold (`timeout_rows`, `ready_rows` and `arrival_rows`). We did not prove that only one is left.
- *Rows without a condition on stages.* The rows for data and acknowledgments of TCP and for data of RoCE and selective repeat come in pairs,
  for an image with and without stages, because these steps may count for a stage. The others need no such condition:
  - `tcpFirst`, `pairTick` and the timeouts: a stage counts the end of a flow at its source, which comes with an
    acknowledgment and not with a send. These rows fix the whole state, so a step that counted for a stage would not have one.
  - `hostIdle` for data that arrives: the inbound flows of a stage are flows of other stages, so none of them sends plain data.
  - `pairReply` and `hpccData` cover both cases in one row.
- *A sender that can go is called again.* `OccursAt.called` ([Called.lean](OnSpec/Called.lean)) says for each state of a run: a queue pair
  that has a packet to send waits at the card, or it has a tick, or its next turn comes after the end of the run. `OccursAt.swift_called` says
  the same of a Swift sender that has data left and nothing on its way. Such a sender has no timeout. `accepted_called` and
  `accepted_swift_called` ([CalledRun.lean](OnSpec/CalledRun.lean)) state both for a run from an accepted image. `waits_one_round` in
  [Card/Laws.lean](../Card/Laws.lean) says that the card then serves it after at most one service of each other sender, as long as its class
  is not paused.
- *A port that is idle has nobody to serve.* `accepted_idle` and `accepted_swift_idle` ([Idle.lean](OnSpec/Idle.lean)) say for the state after
  each step of a run from an accepted image: if no packet is in service at a host, then its card takes nobody, or a token of the host (the
  event `TxReady`) waits in the queue of events. They have one more premise about the image, `Unhindered`: at the start no token is pending,
  and the card of a host without a packet in service takes nobody. The validator checks it (`validate_card` and `placement::port`), but
  `validate_card` is not in the extracted code. We read there that it asks `card::sends` for each host and did not prove it. `Unhindered` is a
  finite check over the tables of an image, and `image_unhindered` makes it for one image.
- *The byte counter of HPCC* is defined for switch ports on a forward HPCC route. At any other port the shipped code leaves
  the counter as it is; the row (`Counts`) proves this, and that no HPCC data packet leaves there. It is a statement about the code
  and not a step of `HpccSpec`.
- *The rows of Swift and the rows with stages* fix the whole result of a step, except four things. In a run with Swift, a shared row
  holds only if the event is none that only a run with Swift has (`Foreign`, [SwiftCalls.lean](OnSpec/SwiftCalls.lean)). Five wrong steps of a
  run with Swift and one of a run with stages are proved to have no row
  ([SwiftWrongSteps.lean](OnSpec/SwiftWrongSteps.lean), [StagedWrongSteps.lean](OnSpec/StagedWrongSteps.lean)). The four
  exceptions are these. The byte `ncwnd_direction` of a sender is fixed only as the direction that `SwiftSpec` reads from it. The place in the
  ring where the reservations of a receiver begin, and the unused places, are free: `receiverStateOf` reads the reservations in their
  order, and `Ringed` fixes the length of the ring in each state of a run.
  If an event moves no counter of a stage, a stage that was ready before may start or wait (`Feeds`).
  The look-up table of the stages is free, and `Still.indexed` says that it agrees with the stages in each state of a run.
- *Adaptive routing.* [AdaptiveWhole.lean](OnSpec/AdaptiveWhole.lean) gives the paths, the origins of ranks,
  the individual choices and the effects of the calls in the same log. A switch arrival first runs
  `adaptive_choice`. For a comparison, `Rule` relates the selected port and resulting memory to
  `AdaptiveSpec.Switch.step` using the packet bytes waiting and in service before admission. The
  port row of `SwitchStep` is available only if the switch does not have exactly one port.
  `RoutedAt` identifies the extracted choice there. The queue policy, discipline, wire marks and
  unchanged neighbours follow from the step row itself. The rank refinement for a packet already
  in the image takes `AtCut`, while new packets have it by `AtCut.fresh`.
- *Spraying.* `spraying_on_spec` ([SprayModes.lean](OnSpec/SprayModes.lean)) covers all modes, including PLB and Adaptive.
  `ChoiceOf` records image entries, draws, labels, copies for replies, adaptive restarts and refinements at
  switches. In a synchronized state the path decoded for a stored packet is the path of its current
  choice. Outside Adaptive it also equals the path selected for the whole run. In Adaptive a later
  switch may still choose the suffix. `spray_paths` locates the run's selected path in a state
  of the log or the initial state, with the corresponding packet, choice and direction.
  A path number or an entropy value has one rank, for the original pair of hosts. Decoding uses that rank with the hosts in the packet's
  direction. A label of PLB has a rank for each direction, with the key of that direction (`Routes`, [SprayRoutes.lean](OnSpec/SprayRoutes.lean)). `chosen_active` excludes a choice found only in the departure log. `Copied.return_path`
  proves that the receiver's read and the reply writer's store give the answer its return path.
  The draws of a call are exactly those for the data packets that the call sends for the first time, one for each and in the order in which the call makes
  them (`SprayCall.order`, [SprayOrder.lean](OnSpec/SprayOrder.lean)). These packets are the data packets that the model records for the event
  (`observedPackets`), without the packet that the event brings from a link or takes to one. For a flow that is not sprayed the call draws nothing. The
  proof of each handler gives this to the run (`Execution.told`). In the modes `random`, `permute` and `ecmp` each packet has the choice of its own place: the
  one for the ordinal of its flow before the call, plus the number of earlier packets of this flow. In the mode `feedback` each value drawn is one of the
  specification at the time of the event, and the number and the order of the draws are fixed, but not that each packet gets the value of its own place.
  A flow with PLB counts no ordinal. Each packet that it sends gets its label at that time (`PlbSpec.labelOf`), and an acknowledgment event of a Swift reply is one
  step of `PlbSpec.computePlb` (`SprayStep.follows`). The mode `static` sprays only such flows.
  `injections_selected` and `injected_paths` say the same of one call from the premise `DrawsAll`. If a packet that tells of congestion arrives and the host acts on it, the
  call notes the congestion. A reply to sprayed data copies its choice in the ordinary modes and starts at rank zero in Adaptive. The
  replies of Go-back-N and HPCC get no choice: the validator refuses HPCC with spraying, and gives a Go-back-N flow beside sprayed flows a
  fixed path, so its data packets have no choice to copy. `Drew` says of each call that a reply gets a choice only if the packet of the event
  has one, and that this packet and the reply belong to the same flow. A choice goes away only when its packet
  is no longer stored, but the statement does not say that this is the packet of the event. It ties copies and notes to the packet of the
  event, but not to the kind of the event.
- *Sources and choices.* A packet that arrives at a constant source has one step only
  (`other_constant_refused`, [SourceWrongSteps.lean](OnSpec/SourceWrongSteps.lean)).
  [SprayWrongSteps.lean](OnSpec/SprayWrongSteps.lean) has fourteen wrong uses of a choice. Eleven theorems refuse the whole call:
  `data_not_copied`, `undrawn_packet_refused`, `other_choice_refused`, `other_reply_refused`, `idle_entry_refused`, `ignored_note_refused`, `uncopied_reply_refused`,
  `extra_draw_refused`, `second_draw_refused`, `free_choice_refused` and `other_place_refused`. `other_choice_refused` and `other_reply_refused` speak of calls that send no data packet for the first time, and the last one does
  not speak of the mode `feedback`. Those that read the count of the draws (`data_not_copied`, `other_choice_refused`, `other_reply_refused`, `idle_entry_refused`,
  `second_draw_refused` and `other_place_refused`) speak only of flows without PLB. The first five also require
  a mode other than Adaptive. In Adaptive, injection and replies start at zero without advancing the ordinal.
  `undrawn_packet_refused` speaks of every sprayed flow. The other three theorems refuse one step, a note, or a choice before the first call.
- *Not covered:* a driver that returns an error, whether it returns, the step from the final
  state to the `RunResult`, the rows of the schedulers, the ECN queues and the transports, and the
  CPU, Metal and CUDA backends.

**Their premises.** *Validator, extracted* means that the premise is about the shipped check in Lean.
*Validator* means that the shipped code checks it, but only review joins the two. *Compiler* means that the
validator accepts more, and that the scenario compiler makes no image that breaks the premise, as far as
we know. *Contract* is an assumption about a library container or the memory.

| Premise | Guaranteed by | Checked on |
|---|---|---|
| `Passed`: `owners`, `services`, `slots`, `places` (each packet has one place) | Validator, extracted | - |
| `Passed`: `flowIds`, `packetIds`, `nodeIds`, `linkIds`, `scan` (the ids of each table, the targets of the events) | Validator, extracted | A, only the ids |
| `Passed`: `routed`, `homed` (two valid classes and only switches as relays for each flow; the link of each switch port) | Validator, extracted | A, the facts that follow |
| `Passed`: `carried` (no bytes in a timer token, some in a TCP segment; each packet has a flow) | Validator, extracted, except for the flow of a compute token | A, the facts that follow |
| `Passed`: `few` (at most 2^30 stored path choices) | Validator, extracted (`plan_fits`) | - |
| `Passed`, the rest: tables, ids, senders, receivers, tokens | Validator | A, not `tables`; `claims` in a weaker form |
| `bound`, `separate`: TCP segments, receivers and DCTCP; the state of RoCE pairs; the pairs with selective records | Validator | A, only the TCP segments and DCTCP, and `separate` |
| `ranked`: the order of static-priority queues | Validator, extracted | A |
| `flag`: `HPCC` is the result of `image_has_hpcc` (so without HPCC no port has telemetry) | The extracted `scalar::handlers` calls it; for Swift the validator, which refuses HPCC with it | - |
| `paced`: WFQ clocks and tags | Validator, extracted (`wfq::classes`, `defined`, `tagged`, `count`, `follows`, `overtaken`) | A |
| `apart`: HPCC without selective records | Validator, extracted (`hpcc::alone`) | A |
| `spraying` except `Seated.back`, the spray plan, fabric, hosts and stored choices | Extracted validator checks (`switch_link`, `host_links`, `validate_flow_spray_state`, `seated`, `choice`) | B |
| `Seated.back`, the rank-zero return route for each routed flow | The second call of `rank_zero` in the extracted `seated`, with the host slots exchanged (`SprayRows.back`) | B |
| `finite`, the stop time is below the largest 64-bit time | The outer validator in `validate.rs`. A deadline stored at the largest time cannot fire during the run | A, B |
| `alone`: no HPCC state in a sprayed image | Validator, extracted (`spray::plan`) | A |
| `Walks`: the validator notes each hop that a packet of the image can take | Validator | A, B |
| `Fanned.room`, in `Walks`: the hops of all paths fit into memory | Contract | - |
| `Optioned.choosing`: all ports trim to one positive size or none trims, a port that trims has neither WFQ nor credits, and without the flag of the driver no port trims, marks at departure or has a SACK table (`Choosing.plain`; the last part is `Accepted.untuned_sacks`) | Validator (`validate::trim`, `validate::sack`); the flag is the one that the driver takes from the image | D |
| `Optioned.cutting`: each packet that the image has already cut stands at a place that a cut packet can reach, and has the size of its cut attempt | Validator (`trim::held`, `trim::arrives`, `selective::packet`, `validate_events`) | D |
| `Optioned.selecting`: an image whose ports trim has a pair with selective recovery | Validator (`TrimRefusal::NoSelectivePair`) | D |
| `Optioned.pairs`, `given`: a selective flow has a RoCE sender with an MTU below 2^32, and each data packet of the image is a whole attempt of its sender | Validator | D |
| `bound.ranged`: each receiver with SACK holds a state of `SackSpec` inside the bytes of its flow, and each flow has one row | Validator, extracted (`senders::ascends`, `sack::receiver`). `Sacked.ranged` proves it | The image of `configs/tcp_sack.toml`, in Lean |
| `Passed.boarded`: the scoreboard of each SACK sender agrees with the sender, and twice its bytes fit into a machine word | Validator (`validate::sack`) | D |
| `Shortened` (`short` of `covered_run`), only in an image with trimming: a hop behind the first link of a selective RoCE sender has at most the delay of a cut packet | Validator (last loop of `validate_packets_and_derive_delays`) | - |
| `headed` of `covered_run`: a packet that the image has already cut is at most as long as a cut packet and as its whole packet | Validator | - |
| `Used`: each noted hop has a channel, with the right delay | Validator | - |
| `Watching`: `watched` (the lane check met each monitor) | Validator | - |
| `Watching`: `policy` (drop and mark policy of a switch port) | Validator | A |
| `Staging`: compute stages and stage messages | Validator | A |
| `Starts`: the state is the one that `new` returned | Proved (`new_starts`) | - |
| `Driven`, the tables `t` and `channels`: the tables of nodes, links, routes and channels are those of the checks | Validator, extracted; only review joins the calls | - |
| `Driven`, the rest, `ops`, `moded`: the driver runs this image to its stop time, with the shipped dispatcher and the flags of the image (for the Scalar driver those of the extracted `scalar::handlers`) | Review of the driver | - |
| `Startup`: the shipped loader returned the event queue with the initial events | Contract: it fits into memory | - |
| `Calls`: the calls of the loop | Proved (`recover`, and `driven_log` for any marks) for a driver that returns without an error | - |
| `Orders`, only in `Screened.residents`: the sort returns the same packets in the order of their ids | Contract | - |
| `Containers`, `StorageOK`: map, heap and bins work; the event queue fits into memory | Contract | - |
| `Screened.separatePackets` excludes foreign data or feedback for a Falcon sender | [Accepted.separate_packets](../Accept/FalconPackets.lean) from the packet and sender checks | [Falcon](../Accept/Falcon.lean) |
| *Only `first_run`* uses `plainPackets` and `ticks`. There are no Falcon packets. A pacing token is for RoCE, for HPCC in a run with HPCC, or for the departure events of BBR | Validator and the dispatcher's choice of handlers | A |
| *Only `first_swift_run`*: `unpaced` (no timer token of HPCC) | Validator, which refuses HPCC with Swift or Falcon | - |
| *Only `first_swift_run`* uses `acked`, `pacing`, `sources` for the timer owners and the source of every Falcon pair | [FalconRows](../Accept/FalconRows.lean), including the validator's endpoint counts and timer checks | [Falcon](../Accept/Falcon.lean) |
| *Only `first_swift_run`* uses `boot` when a Falcon generator occurs. It supplies the initial rows, windows, card status, deadline and packet checks for the handlers | [FalconBoot](../Accept/FalconBoot.lean) from [the accepted checks](../Accept/ASSUMPTIONS.md) | [Falcon](../Accept/Falcon.lean) |
| *Only `first_swift_run`*: `sided`, `drained` (no host sends the flow of its own Swift receiver; each drain timer has its packet) | Validator | A, C |
| *Only `run_on_spec` and `swift_run_on_spec`*: `Checked` ([Checked.lean](OnSpec/Checked.lean)), the next ten rows. `Accepted.checked` ([Checked.lean](../Accept/Checked.lean)) proves it from what the validator returned | | The 20 images of [Accept](../Accept/ASSUMPTIONS.md), in Lean |
| `Checked.senders` (`SendersStand`): each sender of the image is in a state that its specification allows. A pair whose stage has not started has sent nothing | Validator, extracted: the checks of each kind of sender. `senders_of` proves it from their results | [SenderStates.lean](../Accept/SenderStates.lean) |
| `Checked.receivers` (`ReceiversFit`): each receiver with selective records passed the check against the sender of its flow | Validator, extracted (`selective::receiver`) | [Selective.lean](../Accept/Selective.lean) |
| `Checked.hpcc` (`HpccChecked`), only in a run with HPCC: no Go-back-N receiver has a state outside of its specification | Validator: `validate_hpcc_state` calls the extracted `wrong_receiver` for the receivers of each host | [Hpcc.lean](../Accept/Hpcc.lean) |
| `Checked.rings`: each Swift receiver of the image starts in a state that its specification allows | Validator, extracted (`validate_receiver_state`). `Vetted.rings` proves it from the results | [Swift.lean](../Accept/Swift.lean) |
| `Checked.constants` (`ConstantsAll`): each constant source without a stage passed its checks | Validator, extracted (`constant_shape`, `constant_remaining`, `constant_emission`); only review joins these calls to the validation of the image | [SourceWitness.lean](OnSpec/SourceWitness.lean), the compiled image of `Constant.toml`; [StageSourceWitness.lean](OnSpec/StageSourceWitness.lean), a compiled image with a constant source and a compute stage at one host |
| `Checked.constants.whole`: each data packet of the image has the size of its constant source. The run gives the same for the later packets (`ConstantsAll.size`) | Validator, extracted (`full_packet`); joined by review | The same |
| `Checked.uncut` (`Uncut`): no packet that a switch has already cut belongs to the flow of a constant source | Validator, extracted: `selective::packet` checks a cut packet against the sender of its flow and refuses any other than a queue pair. `Accepted.uncut` proves it | The same images as `Checked.senders`. None of them has a cut packet at the start |
| `Checked.numbered` (`PacketsApart`): at the start, a packet that arrives at its source has a number of its host below the counter, the host does not give the number of a timer packet of a stage again, and no packet is both | It follows from the checks of the validator (`Accepted.apart`) | The same |
| `Checked.stages` (`Startable`): a stage lists each predecessor once, and its local predecessors are stages of the same host; a compute stage has a timer as its sender; no stage has counted more ends than it waits for; a pair whose stage has not started has sent nothing, and no packet of it is in the image | It follows from the checks of the validator (`Accepted.startable`) | The same 20 images. Two of them have pairs that wait for a stage |
| `Checked.silent`: a stage notice of the image belongs to a flow of its stages. It follows from `Staging` | Validator | [SourceWitness.lean](OnSpec/SourceWitness.lean), the image of `Constant.toml` |
| *Only `injections_selected` and `injected_paths`*: `DrawsAll x y ps`, the call injects the packets `ps` in this order; each has no choice before, and no two have the same number | The proofs of the handlers (`Left.draws` in [HostInjected.lean](HostInjected.lean), `injects` in [TcpRows.lean](TcpRows.lean), [TcpAckStep.lean](TcpAckStep.lean) and [StageArrival.lean](StageArrival.lean)). `spraying_on_spec` does not need it: it gets the packets of each call from the run (`run_in_order`) | - |
| *Only the choice in `injections_selected` and `injected_paths`* (`Fixes`): the mode is not `feedback`, or the flow has PLB | The configuration | [SprayWitness.lean](OnSpec/SprayWitness.lean), the compiled image of `Spray.toml`, mode `permute`, and [PlbWitness.lean](OnSpec/PlbWitness.lean), an image with PLB |
| *Only `spraying_on_spec`, in the mode `feedback`*: `spray.config_valid plan.config` returned `true` | Validator: `validate/spray.rs` calls the extracted `config_valid` and refuses the image on `false`. Only review joins this call to the validation of the image | The compiled image in [SprayFeedback.lean](../Accept/Images/SprayFeedback.lean), in Lean (`feedback_applies`) |
| *Only `spraying_on_spec`, in the mode `feedback`*: `starts`, each pending event of the start is one of the image, so no event comes before the time that the check of the blocked values took | `InitialMachine`, which `accepted_run` gives | The same image |
| *Only `spraying_on_spec`*: `TransitionState.new` returned the first state. `Starts` does not compare the penalties of a flow | The driver, by review | - |

*A* is 122 compiled configurations and 854 checkpoints of their runs. *B* is nine sprayed
configurations and 460 checkpoints. *C* is three configurations with Swift. The check
evaluated the premise on each image, and none broke it. A dash marks a premise outside the check.
*D* is the two images of [ImageWitness.lean](ImageWitness.lean) and [SwiftImageWitness.lean](SwiftImageWitness.lean), in Lean.
Neither has a port that trims or a flow with SACK, so they show only that these premises do not refuse other images.

## What the proof constructs

- [Handler.lean](Handler.lean) builds the transition graph from the
  concrete target, role, result of the extracted `resolve_transition`,
  role state, returned result, timer request and checked M3 batch.
  The existing Time proofs give support, phase, strict key advance,
  owner and distinct child keys. The cursor bound on every allocated
  key separates new keys even from previously consumed keys.
- [Host.lean](Host.lean) composes unpaused, non-credit FIFO host
  completion with issue after successful departure. It uses the queue
  head contract, matching payloads, committed payload, phase one, a
  representable departure increment and room for one emission. The
  service theorem uses the selected link and target, an actual service
  channel, payload size, delivery lane and any preceding certified
  control emission. It gives the ordered batch, serialization,
  propagation and the channel supporting both coverage and delay.
  The completion and arrival have the same selected CE snapshot. M3
  supplies their times and raw events, including the unmarked local
  completion in the time certificate.
- [Inventory.lean](Inventory.lean) transfers the PS results for the
  shipped store to successful Scalar starts and finishes. These count
  physical transmitters. They do not count the proof's queue, wire and
  pending-event ownership tags. The host ready theorem uses the actual
  selected head and the byte count returned by the store. A wake may
  name a different packet. [Switch.lean](Switch.lean) treats the
  ordinary nonempty head-service branch. It relates the selected
  descriptor to the queue, byte debit, in-service slot, store start,
  publication without control and service decision test. Both require
  a successful lookup of the link and descriptor, word bounds, a
  nonzero link rate and size, and the supplied target. The switch
  also needs the scheduler's check to accept the selected packet.
- [Egress.lean](Egress.lean) checks the release of the pending event
  and queue hold at selection, acquisition of the in-service hold,
  release on completion and the local CE updates. Completion removes
  its mark locally while retaining it in the observed descriptor.
  These use a distinct remaining queue, a legal mark list, a local
  snapshot and, on completion, absence of the departing ID from the
  queue.
- [Requests.lean](Requests.lean) uses the TCP, Stage and Credit
  results on actual emission paths. TCP issue on an empty vector
  emits an optional later timeout then an optional same-time wake
  (phase below two). A firing notification timer advances its generator
  and emits its token at the supplied lane delay before any further
  successor activation. Credit publication issues the return first,
  then the completion and arrival. These theorems need clock and buffer
  room. Notification needs a matching schedule and positive lane.
  Credit needs a valid plan index, positive delay, successful insertion,
  and the actual arrival calculation and departure subtraction. These
  results identify the vectors consumed by dispatch. The caller must
  still connect generator lookup, arbitration and any remaining requests.
- [State.lean](State.lean) proves that committing the returned cursor
  gives exactly `materializeScalarResult`. The model's owner/store
  preservation proof supplies held releases, coherent source and
  destination inventories and the next machine invariant.
- [Queue.lean](Queue.lean) uses the actual peek and hot pop, then zero
  or one extracted timer removal and one extracted insertion for each
  value in the drained vector. A requested retirement is strictly after
  the dispatched key. Lookup after the pop therefore agrees with
  `dispatchResidue`. The radix floor is unchanged by removal and can
  only decrease on insertion. The loop uses the scatter theorem when
  a bucket must move.
- [Run.lean](Run.lean) starts from a related machine and queue. The
  loader theorem constructs this relation for an initial machine.
  `dispatch` proves existence of successful queue updates after a
  valid handler return. `iteration` identifies the actual calls by
  determinism. `run` inducts over an arbitrary finite log and uses
  the last failed guard to prove absence of eligible events. It
  retains the pending suffix, callback edge order and the four
  accumulated observation fields. `through_stop` removes only the
  optional cut. `resume` joins two successful logs at increasing cuts,
  allowing the second queue to use a different representation.
  `reload` proves the extracted event loader restores the queue from
  any permutation of the saved marked events. The remaining machine
  must be the same at the boundary.
- [Records.lean](Records.lean) and [Trace.lean](Trace.lean) relate
  Full-mode `record::sourced`, `departure` and `arrival` to the twelve
  summary fields, payload lookup with CE merging, and ordered keyed
  traces. `observed` transports this relation through the loop,
  including multiple records within one activation. It requires the
  Q sink contract and initial agreement, a packet-kind projection,
  correspondence of raw calls to returned records, and unchanged
  observation fields between those calls. `provenance` derives the
  event-key premise from such calls on every branch. Sorting and
  normalized agreement are conclusions.

  **The records of one call** ([Ledger.lean](Ledger.lean),
  [Recording.lean](Recording.lean)). Each of the four shipped functions
  `sourced`, `departure`, `arrival` and `decided` writes exactly one `Entry`
  (`sourced_wrote`, `departure_wrote`, `arrival_wrote`, `decided_wrote`).
  `Sees` says that the engine has recorded what the model has: the summary
  counters in every mode and, in Full observation, the packets, the arrivals
  and the departures. If the entries of a call are those of its event in the
  model (`Booked`), `Sees` holds after the call too (`Booked.sees`). It holds
  when a run starts, with nothing recorded (`Starts.reports`). The rows of
  the schedulers, of the ECN queues and of the transports are left out, because
  the model has none.

  A packet in `Booked` may have a newer CE bit than in the model
  ([RecordedMark.lean](RecordedMark.lean)). On a link without propagation
  delay, the next switch can mark a packet before the sender's completion
  runs, at the same instant. The completion then records the packet from
  the one packet table, with the new bit. The model's completion records
  the bit with which the packet left the queue (`observedMark` in
  `lean/DaysExecutor/WireEffects.lean`). If an earlier event has recorded the
  bit, both give the same records (`Later.same`).
- [Agreement.lean](Agreement.lean) proves uniqueness for completed
  canonical executions on the declared nodes. This identifies the
  scheduler's existential serial witness with this very loop, even
  when functions differ on descriptors outside the image.
  [Scheduling.lean](Scheduling.lean) applies run composition to the graph.

- [Drive.lean](Drive.lean) recovers the raw calls from a return of
  `scalar.drive` by fixed point induction. This includes ordinary and
  hot pop, the inclusive stop, optional exclusive horizon, callback
  state and exact borrowed slice. [Drains.lean](Drains.lean) recovers
  every timer removal and insertion, in that order, for arbitrary
  batch lengths. [Target.lean](Target.lean) proves that the fast lookup
  and every fallback select a matching declared entry on success.
- [Arena.lean](Arena.lean) derives the initial machine from static
  image and role checks. It proves slot lookup for the unpartitioned
  Scalar run and that an update preserves all other declared slots.
  [Binding.lean](Binding.lean) converts a local handler publication to
  the checked protocol call. [Production.lean](Production.lean) derives
  the initial queue relation from the extracted loader and obtains
  the log for `run`. Space at publication follows from the bound on
  physically resident entries and the actual vector length.
- [Export.lean](Export.lean) identifies every remaining event in the
  heap, timers or one of the 64 radix bins. `Execution.completed`
  establishes the specified ordered suffix under the export contract.
  [Results.lean](Results.lean) connects the callback batches to run
  composition, and [Lawful.lean](Lawful.lean) has F1–F5.

- D1e factors four premises into smaller contracts, stated first in
  [Contracts.lean](Contracts.lean). [Sorted.lean](Sorted.lean) derives
  `Export` for the extracted export. `into_sorted` proves that it returns `Ok` with a
  permutation of the drained heap, timer map and occupied bins, sorted by
  nondecreasing key. Its only premise about the export is the library sort (`Sorts`).
  Strict order is not assumed. It follows from the unique keys of the modeled pending
  list, so the search for a repeated key never fires
  on a modeled queue. Bins with a clear occupancy bit are empty by the
  cache invariant, so the mask loop misses no stored event.
  `production_sorted` composes this with `production`.
  [Space.lean](Space.lean) restates `StorageOK.fits` on the physical
  containers, with no logical layout. [Adapter.lean](Adapter.lean)
  derives `Implements` from `Handles`, which ends at the handler's return.
  `take_timers_into` clears the driver's vector and appends the state's
  own buffer. That buffer is empty at construction and after every
  hand-over. A handler that pushes exactly `req.toList` (zero or one
  `SupersededTimer`) therefore hands the loop exactly the one optional
  retirement it performs before inserting children. On a driver whose
  hand-over is idle, `handles_of_implements` gives the converse.
  [TcpTimer.lean](TcpTimer.lean) gives the `pushed` shape on extracted
  `scalar::tcp::commit`: an ACK appends exactly the optional request
  naming this node, the disarmed attempt and its deadline. The RoCE
  pacing push and the exclusion of the two in one call remain unbound.
  [Local.lean](Local.lean) proves that the extracted `state_slot` maps only
  the local node of `new_local` to slot zero and rejects every other
  descriptor with `UnknownNode`, even one with the same kind and slot.
  The Scalar `production` path uses only `state_slot none`.

- D1g states the per-arm and initial-cursor obligations first in
  [ArmSpec.lean](ArmSpec.lean). [Arms.lean](Arms.lean) proves that
  `Handles` of the union `Dispatched` follows from one `HandlesAt` per
  arm (`Handles.dispatched`). `Arms.binding` builds D1c's `Binding`
  from one `Arm` (the arm's `Protocol` and `HandlesAt`) per handler,
  with slot ownership taken from `StaticImageWellFormed`.
  `production_arms` runs D1d's `production_pinned` from these, with the
  `valid` premise replaced by the empty timer buffer. In
  [Initial.lean](Initial.lean), a `Decoded` view reads each declared
  LP's cursor from its stored role state, as Rust keeps
  `next_origin_seq` in each `HostState` and `SwitchState`; a node ID
  outside the image keeps the image's initial value. `Decoded.initial`
  derives the `cursor` premise of `production` from its `arena` premise
  and `OriginsStored`. `Implements.pinned_decoded` pins the cursor
  without D1d's separate `CursorLinked` invariant. `Decoded.step`
  derives a handler's `cursor` field from its `write` field and
  `Advances` (the written role state carries the advanced cursor). It is
  a standalone lemma: `Arm` still asks for the `cursor` field, and using
  `Decoded.step` there needs `Decoded` at the post-call state, which
  `valid` does not give while a timer request is held.
  `production_decoded` composes the rest.

- D1n binds `HostRetransmissionTimeout` for Go-back-N, selective repeat,
  HPCC, Swift and TCP. [TimeoutRoute.lean](TimeoutRoute.lean) starts at the
  shipped `dispatch_host_retransmission_timeout`: `token_timeouts` covers
  runs without Swift and TCP, for both values of `HPCC` and `SPRAY`.
  `swift_host_timeouts` in [SwiftTimeoutArm.lean](SwiftTimeoutArm.lean) covers
  runs with Swift, also with TCP. [Alarm.lean](Alarm.lean) is the
  body of an event that only sends timers, and at most one token for the card of the host. A stale timeout changes nothing. `anyQp` is the
  step of a live one, in the shipped functions of the four transports. `SendersStand.expires` ([PairTimers.lean](OnSpec/PairTimers.lean)) says
  that it is the timeout of the specification of its protocol (`PairExpires`). After a timeout the pair has its new place at the card, and the
  host asks the card.
  The premises about the run are `tokens` (a pending timeout names a stored
  token), `Listed` (a stored packet has its fixed flow) and `apart` (no image
  has both HPCC and selective RoCE; admission refuses it). The Swift theorem
  also assumes how the run loop routes its tokens (`swiftly`, `others`).
  `Still` says that the flag `has_selective_roce` tells whether the image has a
  selective record, and that a sender with status `Finished` has all its data
  acknowledged (`Counted`). So the timeout of a finished selective pair is
  stale (`selectiveQp_live`), and finished senders stay finished. A live
  timeout keeps the fixed parts of the sender and the counters of every sender
  of the host (`any_spares`, [PairSpares.lean](PairSpares.lean); selective
  repeat is in [SelectiveSpares.lean](SelectiveSpares.lean)). `timeouts_lawful` gives what F1 to F5 ask of the four arms.
  `host_timeouts` ([TcpTimeoutArm.lean](TcpTimeoutArm.lean)) covers RoCE, HPCC and
  TCP timers in one run, stale or due, through the same dispatcher. A due TCP
  timer sends the oldest unacknowledged segment again, puts it into the host's
  queue at its place, arms the timer and wakes an idle transmitter.
  `Timeouts.refines` says that this is the timeout of the TCP specification.
  [Split.lean](Split.lean) makes one arm from two that serve different events.
  The TCP half asks of the image that each flow has one sender (`OneSender`). The
  run says the rest (`ready_of`): each controller is valid, the ledger is
  sorted, a sender whose timer is due has data in flight (`flying_of`), and a new
  packet has no HPCC record. The counters and the clock need no premise, because
  the handler returns an error if one overflows (`roomy`). `starts` says that the
  data of a flow starts at its sender's host.
  `Assembly.retransmission` ([TimeoutOpen.lean](TimeoutOpen.lean)) is this arm in the
  form of `Open.timeout`. `Timing` lists what it still needs.
  It is proved for runs without Swift, with or without HPCC and spraying. A run with HPCC has no selective records (`apart`;
  `validate_hpcc_state` refuses such an image). Each timer token is loaded at the start
  (`Loaded`, [Loaded.lean](Loaded.lean), from `Launch.loaded`). The hosts are in one table in every run (`has_table`), with two more
  lists in a run with Swift. This is a fact of the run (`Still.form`): each write of a host keeps the
  form of the store together with the stage indices (`layout`).
  *With spraying* the segment that is sent again has a new id, and the sprayer chooses a new path for it.
  About the image `host_timeouts` then asks for a sprayer whose choices lead to paths (`Sprayer`,
  [Injection.lean](Injection.lean)).
  Runs with Swift are in `swift_host_timeouts` ([SwiftTimeoutArm.lean](SwiftTimeoutArm.lean)),
  also with RoCE and TCP in the same image.

## Hypotheses and remaining boundaries

1. The [FEL contracts](../Fel/ASSUMPTIONS.md) include heap, map,
   iterator, allocation, bit scan and single calls on vectors.
   The radix pull, the event loader and the sorted export are extracted and
   proved. After retirement, the physical records of the residual queue plus the
   child vector must fit `usize` (`Resident`). The export needs only
   the contract of the library sort. `Startup` has the event slice, the
   allocation and the successful return of the loader. The bound on physical memory
   (`StorageOK.fits`) and the allocation choices are premises.
2. The supplied image satisfies `StaticImageWellFormed` and
   `InitialEventsRoleCorrect`. The loader slice, node table, stop,
   arena and cursors project to that image. The view has an initial
   invariant for any further private fields; with a `TimerBuffer` this is
   the empty buffer that `TransitionState::new` constructs and the
   remaining invariant (`TimerBuffer.initial`). [Admitted.lean](Admitted.lean)
   derives five of the eighteen static conjuncts (`UniqueNodeIds`,
   `UniqueEventKeys`, `InitialEventsOrdered`, `InitialTargetsDeclared`,
   `InitialKeysCanonical`) and all of `InitialEventsRoleCorrect` from
   successful returns of the extracted `validate::structure::node_ids`
   on the driver's node slice and `validate::structure::initial_events`
   on the loader's event slice (`Validated`). It derives seven more from
   the successful checks of the link and channel tables that the image
   decodes (`Tables`). `UniqueLinkIds`, `PositiveLinkRates` and
   `DeclaredLinkEndpoints` follow from `validate::structure::link_ids`
   and `validate::structure::links`. `UniqueChannelRoutes`,
   `PositiveChannelBounds`, `DeclaredChannelEndpoints` and
   `ChannelsReferenceDirectedLinks` follow from `ChannelTable`, described
   below. `production_validated` and
   `production_pinned_validated` take
   `Validated` and `Tables` in place of those premises. Two facts are
   reviewed glue, not extracted: `validate_passes` calls
   `validate_node_ids`, `validate_link_ids`, `validate_links`,
   `validate_flow_ids`, `validate_flows`, `validate_pfc`,
   `validate_notify_lanes`, `validate_channels` and
   `validate_events`, which return these helpers' refusals with `?`
   (`executor/src/validate.rs`); the CLI lowers through
   `compile_config_with_source` with `Backend::Scalar`
   (`src/bin/days.rs` around 694), which returns a `ValidatedImage`
   built only by `ValidatedImage::new` and hence `validate`
   (`src/scenario/compile.rs` around 1576), and runs Scalar on that
   same image, whose
   `image.nodes` `run_scalar_event_loop` passes to `drive` and whose
   `image.initial_events` the loader reads. `ExactStateOwnership` is
   the premise `Binding.slots`; `Projects.owned` ([Slots.lean](Slots.lean))
   proves it for the state that `new` returns. The other five conjuncts are named in
   `Residual` and remain premises: committed-service uniqueness, the
   descriptor oracle, packet stores, origin reservations and initial
   marks. Their validators take the whole
   `SimulationImage` or need the production state family.

   [ChannelTable.lean](ChannelTable.lean) lists what the channel
   conditions take from the validators, and
   [Channel.lean](Channel.lean) derives them. The channel scan
   (`validate::channel::check`), the lane search
   (`validate::channel::notify_lanes`), the check of a flow's ends and
   each monitor's `pfc::lane` or `credit::lane` are extracted. Their
   callers are not, so these are premises. The scan's `out_of_band` set
   holds the channels that the monitors and the lane search claimed. Its
   `claim` and the monitors' two sets are set inserts (`SetWrite`), and
   `slot` finds a pair in the sorted list of notify pairs. The monitors
   of all switches ran in turn on the same sets, and every flow passed
   `ends`. A key of the derived delays or declared routes is a hop
   (`Hop`): a step of a route that `route::check` accepted, or a sprayed
   hop, which `validate_fabric_links` lets enter only a switch or its
   target host.

   The model has no credit lane. `ChannelTable` decodes a channel that a
   credit monitor claimed as `.pfc` of its controlled link, because both
   lanes obey the same rules: a switch claims the channel, which returns
   over the reverse link to the source of the controlled link after the
   delay of a 64-byte frame. Only the endpoint and latency conditions
   above use this reading. No statement about credit frames follows from
   it.

   [Reserved.lean](Reserved.lean) proves the two facts behind
   `InitialOriginSequencesReserved` and `SwitchPayloadsReserved` in terms
   of the Rust tables: each initial event lies below the cursor of its
   origin node (`events_below`), and each initial packet that a switch
   owns lies below that switch's cursor (`payloads_below`). Its input
   `Reserved` records that `validate::pfc::reserve::origin` accepted each
   node with the outputs of `reserve::latest` and `reserve::owned`.

   Mapping the rest of Rust validation to those inputs remains open.

   **The initial engine state.** [Start.lean](Start.lean) states what the
   two constructors return, on the image alone.
   [Started.lean](Started.lean) proves it for the extracted
   `TransitionState::new` (`new_starts`) and `new_local`
   (`new_local_starts`), for every successful return: the image's own
   role states, one fresh packet for each imported descriptor with one
   transmission in progress per port that sends it, no held timer, and no
   observation. [Genesis.lean](Genesis.lean) projects the image
   (`Projects`) and proves that the arena of the returned state is the
   model image's, that each LP's stored cursor is the image's
   (`OriginsStored`), and that the state satisfies `Real`.
   `production_new` is `production_decoded` without its premises on the
   initial engine state. It assumes:

   - `Projects`: the model image has the Rust image's nodes, arena and
     cursors, read from the image's own tables.
   - `OneQueue` uses [PortInventory.lean](PortInventory.lean). For Adaptive the LP
     has one queue for each outgoing link, in link order. In other modes
     `OneQueue.single` gives the former one-queue condition.
   - `Ticking`, `Lining` and `reached` for the prepared machine, and `good`
     for the switch queues. These are facts of the image.
   - `Sound`, `OnCourse` and `Issued` for the prepared machine.
     [Positions.lean](Positions.lean) proves them from a successful
     `unique_payloads` and `Positions`, which lists what the validator checks
     of the initial service slots, events and packet ids. The first three
     parts of `Positions` follow from a successful `service_events` and
     `positions` (`completions_match`, `completes_once`). The part on a
     completion and an arrival of one packet follows from `one_transmission`
     (`arrives_ahead`). It assumes that the course of the packet is the path
     that the validator reads for it, and that no LP is on it twice. The
     parts on routes and packet ids remain premises.

   [Imported.lean](Imported.lean) says what else the model image reads from the
   Rust image (`Imports`): the initial events with the CE bits of their packets,
   the packets that `new` stores, the packets that a host pins, and the owners of
   each packet. It leaves the identity of the packets that the run creates to
   the run. From
   `Imports`, `unique_payloads` and the CE rule of the validator (`Marking`,
   whose part on packet kinds follows from `may_mark`)
   it proves four of the conditions in `Residual`: `services`, `oracle`,
   `stores` and `marks`.

   **The model image of a run is a definition**, `runImage`
   ([RunImage.lean](RunImage.lean)), so no theorem assumes that one exists. It
   takes the identity of a packet from the run's log, if the packet is loaded
   at the start or fits (`identified`, [InRun.lean](InRun.lean)). No timer
   token fits, so each timer token of the model is loaded, and this needs no
   proof about a handler. `Sides` holds what the channel table and the
   monitors choose. The hosts of the image pin the packets that stay in the store for
   the whole run: the timer tokens, and each packet that no queue, no arrival and no
   compute or notify timer of the image names (`Loose`). `Passed.pins`
   ([Pins.lean](Pins.lean)) proves that these are the packets that `Residing` keeps
   apart (`Spare`). `tcpSegments` is the table of sent segments of the host, in the order
   in which `resumable_packets` reads it. `tcpAttempt` holds the first octet of each
   data packet of a flow with BBR, and nothing for any other packet: the theorems do
   not cover the timer ownership of other TCP attempts. A departure event of BBR can
   withdraw the resend timer of its flow. The rule for this (`TickTimerEffect`) does not
   say that the event comes from the host itself, nor that the timers of the senders of
   the host name different packets. The rule for an ACK of a TCP sender
   (`FeedbackTimerEffect`) does not say this either.
   [RunStart.lean](RunStart.lean) proves for the state that `new` returns that
   this image satisfies `Imports` (`Starts.imports`), that its origin counters
   are reserved (`runImage_reserved`) and that it is well formed
   (`Imports.static`).

   **The first state of a run.** `Passed.run` ([Launch.lean](Launch.lean))
   joins all facts of the start: the state that `new` returns is the first
   state of the run of this model image (`Stage`), and the image is well
   formed. It takes the calls of the run, the event queue with its model, and
   the tables of routes and links. All its premises about the image are the
   fields of `Passed`. Some fields are extracted checks that did not refuse;
   the others are facts that the text of `validate.rs` checks and that is not
   extracted.
   Nine checks are named with their returns, in `Passed` or in `Screened`, and
   [Returned.lean](Returned.lean) and [Launch.lean](Launch.lean) prove the facts from them:

   - `flowIds`, `packetIds`, `nodeIds` and `linkIds` (`structure::flow_ids`
     and so on): the ids of each table are different, and the id of a node or a link is its place.
   - `scan` (`structure::initial_events`): the target of each event is a node.
   - `routed` (`flows::check`): each flow has two classes below 8, and only
     switches relay packets on its routes.
   - `homed` (`ports::check`): the link of each switch port starts at its LP.
   - `carried` (`packets::check`): only a timer token has no bytes, and each packet has
     a flow. The second fact needs one thing of a callback that is not extracted: a packet that it takes
     for the token of a compute stage belongs to a flow with a sender.
   - `flag` (`image_has_hpcc`): a run without HPCC has no port with telemetry. It says as well that
     no host has HPCC state. The theorem with Swift leaves out no image for this:
     `validate_hpcc_state` refuses HPCC state on a host together with Swift.

   The run with a driver already had the premises `nodeIds` and `scan` (`Driven.valid`); here they
   replace a second statement of the same facts. The other callbacks of these checks may be any
   functions. Of the second kind, and not in the list below, are:

   - `lanes`: a `PacketArrival` is data at the source of its flow, a stage
     notice arrives at the target of its flow, which `validate.channel.off_fabric`
     accepted, a PFC or credit frame arrives at
     the LP that sends on the controlled link, and no token arrives
     (`validate_events`; [Lanes.lean](Lanes.lean)). `Accepted.arrivals` has the
     returns of the extracted checks, and `Arrivals.lanes` proves the field
     ([ArrivalRows.lean](../Accept/ArrivalRows.lean)).
   - `claims` restricts a pending pacing timer to a queue-pair token, a compute packet or a stage notice.
     The checks are in `validate_events` and `validate_generators`, including
     `validate.senders.tick`, `validate.senders.compute_token` and `validate.senders.stage_notice`.
   - `issued`: the host issued the ids that its TCP senders hold
     (`HostArm.IdsIssued`). A scheduled TCP sender has a packet id below the
     counter of its host (`validate.senders.scheduled`). An active timer
     has the id of an attempt below the counter, and so has the last attempt of a
     sender with data in flight (`validate.tcp.attempts`). A sender with an
     active timer is not scheduled (`validate.tcp.status`). `Accepted` has the
     returns of the three calls. The arms keep these facts in the run (`Still.issued`).

   **One run, ready for its arms.** `Launch.setting` ([Setup.lean](Setup.lean))
   is the `Setting` of a real run, and `Passed.whole` proves `Whole` for it:
   the state that `new` returns has every fact that the arms keep. With
   `Passed.machine`, `Passed.accepted`, `Decoding.mapped` and `Launch.listed`,
   the theorem `assembled` needs no other fact about the start. Beside `Passed`
   the premises are:

   - `Driven`: the driver runs this image with the shipped dispatcher (`ops`), its
     queue has the marks of the run,
     and the tables of routes and links are those that the validator accepted.
     What the proofs need of the paths of sprayed packets (`Decoding`) follows from
     the image (`Launch.decoding`).
   - `Paced` ([Ticked.lean](Ticked.lean)): the calls of `validate.wfq` for each
     WFQ port returned without a refusal (`Stamped` in
     [Stamps.lean](Stamps.lean)). `classes` checks the weights and the lengths
     of the class tables, `count` counts the packets of the port in their
     classes, and `follows` compares the finish tags of neighbours in the
     queue. These functions are extracted. The text of
     `validate_scheduler_state`, which calls them and also checks that each tag
     is a valid fraction and that no clock is ahead of a pending event, is not.
   - `Flowing` ([StartLanes.lean](StartLanes.lean)): each packet has a flow,
     and each flow has two classes below 8. `Screened.flowing` proves both from `routed` and `carried`.
     The premise that is left is `Ranked`: each static-priority queue passed `validate.sp.ordered`, which is extracted.
     With `Flowing` and `Paced`, `Starts.lining` proves that each switch queue
     is in the service order of its discipline, and that its class order
     agrees with it.
   - `Linking` ([StartPorts.lean](StartPorts.lean)):
     the ECN policy of each switch port is admitted, its link starts at the LP
     of the port, only a run with HPCC has ports with telemetry (the driver
     takes its flag from `image_has_hpcc`), and each PFC or credit monitor is one
     of those for which the validator ran its lane check. `Screened.linking` proves the link
     and the telemetry from `homed` and `flag`. The premise that is left is
     `Watching`: `policy` and `watched`. `watched` is about the
     channel table of the driver, which the theorem takes as given.
     `paused` and `credited` ([MonitorLanes.lean](MonitorLanes.lean)) build the
     control lanes (`Wiring.Control`) from the return of `monitors::pause` or
     `monitors::grants`, and `pauses_watched` and `grants_watched` say that
     the check met each monitor of each port. They ask that no port has
     credits in an image with PFC, and the reverse. The ECN policy is checked in
     `validate_owned_service_state`, which is not extracted. The lane check
     refuses a monitor of a link that starts at its own LP (`Control.away`). The table of
     channels is that of the image. With it `Passed.ported` proves the fact
     `ported` about each port, with HPCC on or off.
   - `one` and `placed`: no two senders have one flow, and each sender is at the
     source of its flow. `Passed.single` and `Passed.placed`
     ([StartArms.lean](StartArms.lean)) prove both from the results of
     `validate.senders.sender_flow`.

   **What the arms ask of the image.** [StartArms.lean](StartArms.lean) gives
   premises of `Open` for this setting. `Launch.covered` gives the
   declared channels, with and without spraying, from the walks of
   the validator (`Walks`) and their use in
   `validate_channels` (`Used`). `walks_of` ([PacketWalks.lean](PacketWalks.lean))
   proves `Walks` from the returns of `packets::check` and
   `packets::senders`, which `validate_packets_and_derive_delays` calls one
   after the other with one table of delays. For an image with a spray plan it
   also takes `Spreading`, which gives the hops of `route_hops` for a flow and direction and the checks of
   the plan. `Noting` lists what the
   callbacks of the two loops read, and is a premise: the kind of a packet decides
   whether the image has data of its flow, a sprayed packet takes its stored path or any
   path of its flow, each receiver has the reply size that the walk of its sender used, and the
   validator counts a cut packet as data of its flow (`Noting.resident`). The two run theorems keep `Walks` as
   their premise. For an accepted image `Accepted.walks`
   ([Accepted.lean](../Accept/Accepted.lean)) proves it. `Passed.nonempty` and `Bound.controlled` use
   `Bound`: the data packets of a TCP flow are TCP segments, and both ends of
   the flow agree on DCTCP. For an accepted image `Accepted.bounds` proves the
   first from the checks of each packet, and the second is a call of
   `validate.tcp.dctcp`. `Launch.loaded` (with HPCC on or off) and `Passed.steady`
   give the timer tokens of the queue pairs. `Launch.rooted` gives the link
   of each switch port from `Linking`.

   **The start of a sprayed run.** Outside Adaptive the source chooses the data
   packet's path at injection and the receiver copies the choice for a reply.
   In Adaptive each starts at rank zero. `imagePath`
   ([SprayPaths.lean](SprayPaths.lean)) decodes the choices in the image, and
   `Approved` states `Passed` for those paths. [StartSpray.lean](StartSpray.lean)
   relates them to the paths of the run. Each path connects the endpoints of
   its flow (`Launch.decoded`). `Passed.along` preserves the incoming link of
   an event and the outgoing link of a packet already held by a port, including
   one in service. Outside Adaptive the entire stored path agrees. The fields of
   `Sprayable` give the following checks.
   - `woven`: each entry of a link table of the fabric joins the two places that
     its index names (`Joined`), and the
     extracted `validate_flow_spray_state` accepted each flow. It got the flag "Go-back-N"
     for the pairs of `GoBackN`, and it refuses each of them (`Woven.selective`). `GoBackN` is the
     text of `validate_spray_image` that sets the flag.
   - `seated`: the slots in the entry of a sprayed flow are those of its two hosts,
     and both fixed routes have rank zero. The return equality (`Seated.back`)
     comes from the same check as the forward equality. It covers an id for which the run has no observed
     choice and the path lookup falls back to `reverse_route`.
   - `lively`: each sprayed packet at an LP or on a link has a stored path, and each
     stored choice belongs to such a packet of a sprayed flow.
   - `labelled` requires a Swift or Falcon sender for a PLB entry.

   [Accepted.spraying](../Accept/Validated.lean) supplies the validator results to
   [Sprayed.sprayable](../Accept/SprayRows.lean).

   `Walks` says of a sprayed flow that the validator noted the hops of all paths that
   the shipped `collect_pair_forward_hops` lists. The proof uses it on the ordered
   pair for data (`fans`) and on the reversed pair with the receiver's reply size
   (`answers`). These are the hops of every rank
   (`collect_pair_forward_hops_covers_all_ranks`). The packet check uses
   `settledPath`. For a packet with no settled path, `packets::packet` notes
   every path of its flow (`Way::Any`). This includes adaptive packets already
   in flight in a saved image, even when the image stores a rank.
   Without a spray plan `Sprayable` holds, and `fans` and `early` have no case
   (`Sprayable.off`). All predicates hold for the nine sprayed configurations of the
   probe and for 460 checkpoints of their runs. The validator refuses their changed
   images. `Selecting` follows from `woven`.

   **The start of a run with Swift.** [StartSwift.lean](StartSwift.lean) proves
   what the Swift arms of a host ask of the first state.
   - *The tables of the store.* `HostStore::tables` lists the Swift pairs of each
     host and computes their delay tables. `built_lists`
     ([SwiftStore.lean](SwiftStore.lean)) proves what the store then answers, and
     `Starts.lists` says it with the hosts of the image. No call writes the tables or
     changes the window limits and the flow scale of a pair, so `Still.placed` and
     `Still.scaled` give `Placed` and `Scaled` in each state of a run.
   - *Tokens.* `Passed.drain_tokens` has
     the premise `Drained`: the packet of each drain timer is in the image and is a
     `SwiftDrainTimer` (`validate_receiver_drain`). No call changes that packet.
   - *Timer packets.* `Launch.swift_loaded`: each is loaded, and is one of RoCE or
     Swift. `plain` says that the image has no HPCC token; `validate_hpcc_state`
     refuses an image with HPCC and Swift.

   **The run with Swift.** `first_swift_run` ([SwiftComplete.lean](SwiftComplete.lean)) is
   `first_run` for a driver with Swift on and HPCC off. The image may
   have Swift together with every other transport except HPCC. For a Swift flow
   with PLB, the reply copies the label. [Routes](OnSpec/SprayRoutes.lean) uses
   the forward key for data and the feedback key for the return path.
   - *The common calls.* The dispatcher of Swift sends most calls to the common one
     (`Into.Common`). On these calls the driver is a `Worker`
     ([Assembly.lean](Assembly.lean)), and each arm of a run without Swift holds for them
     (`Shares`). Five arms have only such calls.
   - *The other four arms* ([SwiftOpen.lean](SwiftOpen.lean)): the transmitter of a host,
     which stamps a Swift packet; the arrival at a host (`swift_arrivals`), with Swift data and
     feedback; the timeout; and the pacing timer.
   - *The premises about the image* are those of `first_run` without `ticks`, for an image without a spray plan, and three more:
     `unpaced` (no HPCC token), `sided` (no host sends the flow of its own Swift
     receiver) and `drained` (see above). The validator checks them. They are not extracted, so they are premises.
     That each LP inside a route is a switch (`relays`) follows from `routed`.

   **The stages of a collective.** [StartStages.lean](StartStages.lean) uses
   `Staging`, what the validator checks of a stage with a constant source:
   `validate.senders.compute_timer` accepted the timer of each compute stage,
   and the source of a stage without a transport keeps the delay of the channel
   between its two hosts, which `validate.senders.notice_timer` compares.
   `Durations.staging` proves `Staging` from the returns in `Accepted`
   ([NoticeRows.lean](../Accept/NoticeRows.lean)). The text of `validate_compute_stage`, which makes
   that call, `validate_notify_timer` and
   `FlowIndex::notify_lane` is not extracted. `validate.channel.notify_lanes`
   is, and with it `Launch.ways` proves the way of each notice. `made`, an
   argument, says that a notice made in the run belongs to a stage of a
   collective.

   The lane checks refuse a PFC or credit monitor of a link that starts at its own
   LP (`Linking.away`). `packets::check` notes the hops of every packet of the
   image, also of one that is in no queue, in no service and in no event
   (`Walks.given`).

   `Starts.tokens` has the premise `plain`, which says what timer tokens the
   image has. Without HPCC and Swift each token is a RoCE one, because its sender
   owns it. With HPCC it is a RoCE or an HPCC one: the validator refuses an HPCC
   token whose flow has no HPCC sender, an HPCC sender at a host without HPCC
   state, and an image with both HPCC and Swift (`validate_hpcc_state`).

   The byte counters, class orders, stage indices, spraying state and TCP
   ledger that `new` derives belong to the private state. `Starts` says that
   the ledger is the return of `seed_image`, that each host's index is the
   return of `HostStageSlot::build` for that host, and, for at most `2^30`
   path choices, that the spraying state holds the image's choices, its
   table of sprayed flows and empty caches.
   [Restored.lean](Restored.lean) proves that each byte counter is the count of
   its queue by `restore_queue`, and that each class order is the one that
   `class_order` builds from its queue, which then starts with a paused class.
   For `new_local`, the packets that `build_owned_lps` (`cpu/start.rs`)
   hands each LP are an input.

   **The facts of a run at its start.** [Opening.lean](Opening.lean) proves
   `HostArm.Still` for the state that `new` returns (`Starts.still`): the
   index finds the senders, the ledger is in order, no path was chosen for a
   packet that needs none, and the counters of the senders and receivers
   agree. The counters come from the validator
   ([Counters.lean](Counters.lean)). [Slots.lean](Slots.lean) proves
   `ExactStateOwnership`, and [Senders.lean](Senders.lean) proves that no two
   senders have one flow and that a timer token is no data packet.

   The checks are extracted, and their callers in `validate.rs` are not. So
   these premises say that a caller ran the check and that it did not refuse:

   - `Asked`: the counter checks of each sender. `validate_generators` skips
     them for the timers of compute and notify stages. These are `Constant`
     senders, for which `Asked` claims nothing. For a TCP sender `Asked` has
     two more facts, `0 < mss_bytes` and `Control.Valid`. For an accepted image
     `Questioned.asked` proves them from `tcp::positive_sizes`, `tcp::one_mss` and
     `tcp::controller`. For a selective pair `Asked` names two checks of
     `selective::validate_sender`: `state`, and `timeout` with the count of the
     pair's timer events.
   - `Heard`: the check of each RoCE receiver against the sender of its flow.
     The validator refuses such a receiver if the sender is not RoCE without
     selective repeat, or HPCC.
   - `Sends` and `Tokened`: `sender_flow` for each sender, and the token check
     with a packet of the image that has the token's id.
   - `Moded`: `tcp::dctcp` for each TCP sender, with the flow of that sender.
   - `Fit`: the check of each RoCE and HPCC packet against the sender of its
     flow, `selective::packet` if the sender has a selective record.
   - `Sequenced`: `tcp::sequences` for each TCP sender, with an iterator that
     gives all packets of its flow. `validate_generators` refuses a TCP packet
     without a TCP sender. So a TCP segment of the image ends within its flow,
     and so does each recorded segment (`Starts.segments` in
     [Segments.lean](Segments.lean)). For that the segment must not be empty:
     `validate_packets_and_derive_delays` refuses `size_bytes == 0`, which is
     the premise `full`.
   - `unreleased`, a premise of `Starts.still`: a TCP sender whose stage is not
     released is `Blocked` and has sent nothing. `tcp::unreleased` checks it, and
     `Accepted` has its return.
   - `Stands`: `validate_payload_egress` for each held packet and
     `validate_events` for each arrival. A PFC or credit frame of the image has
     one arrival event, and `validate_events` refuses a completion of one.
     `Arrivals.stands` proves the field from the returns in `Accepted`.
   - `Siblings`: `same_transmission_siblings` calls `one_transmission` with the
     packet's route or its decoded path (`Way`).
   - `Decodes`: `validate_live_packet_choices` decoded the choice of each
     packet of a sprayed flow that waits or arrives over a link at the start.
     It refuses a choice of any other packet, so the packet of an initial
     arrival or pacing timer has none (`Starts.noted`), and neither has a
     packet of a flow with a fixed path.
   - `Tabled`: `live_int_is_sorted`, `live_int_matches` and the length check of
     each table of HPCC telemetry records.
   - `Asked` finds the recovery row together with its optional controller using
     `find_sender_mut`. [PairLookup.lean](PairLookup.lean) relates it to the
     read-only search. [Recorded.lean](Recorded.lean) proves that a write
     preserves every other sender and its controller, and all receiver counts.
3. `Implements` is a local contract for an eligible minimum, its
   actual role, selected node and readable slot. `implements_of_handles`
   reduces it to `Handles` and the reviewed `TimerBuffer` contract for
   `take_timers_into` (clear then `Vec::append`, leaving the state's
   buffer empty and the decoded arena, cursor and other invariant
   unchanged). `Handles` relates `dispatch_into` to the protocol
   operation, exact emitted vector and marks, the push of zero or one
   timer request onto the empty buffer, arena write, cursor and private
   invariant. `drive` runs on `ScalarRun<HPCC, SPRAY>`, a transparent wrapper of
   `TransitionState` that fixes the HPCC and spraying handlers for the whole
   run and forwards both calls. The child-vector clearing in `dispatch_into`, the nine-arm
   `dispatch_selected`, route and hop selection, mixed emissions, the
   RoCE pacing push (`scalar/host.rs` around 1498) alongside the proved
   TCP push (`TcpProof.Host.commit`), stage wiring and the credit-return
   model still require bindings to `Handles`. By `Handles.dispatched`
   each arm owes only its own `HandlesAt`. Four of the nine arms are
   bound under the premises below: `switch_tx_complete`,
   `host_tx_complete`, `host_tx_ready` and `switch_tx_ready`. The other five call the extracted row functions from
   unextracted `TransitionState` methods. One arm
   serves several rows. The pacing-timer arm selects a queue pair, a stage
   notification or a compute stage by the kind of the packet.
   `Protocol` requires M3 batch correctness and the protocol's
   `Effects` and `Laws`. These include inventory changes, next
   owners, timers, wire copies, channels, target roles and descriptor
   coherence.
   An arm that releases a retransmission timer names it
   (`Protocol.timers`). It does not prove that the timer is pending. A
   successful run proves this: Rust's removal fails if no pending timer
   matches (`released` in [Queue.lean](Queue.lean), then
   `Called.effects` for the loop and `InRun.released` for an arm). So the
   proofs do not exclude that a run ends with the error
   `SupersededTimerMissing`.

   **The arm `switch_tx_complete`.** [SwitchState.lean](SwitchState.lean)
   gives the production `Storage` over the extracted `TransitionState`.
   [SwitchArm.lean](SwitchArm.lean) proves `HandlesAt` for the whole
   extracted arm (`handles`), and `Arm` for every switch queue
   (`ports_arm`): all five disciplines, with PFC, with credits or with
   neither, with and without HPCC's telemetry. Both hold for either value
   of the arm's `SPRAY` parameter.

   **The arm `host_tx_complete`.** [HostComplete.lean](HostComplete.lean)
   proves `Arm` for every host port (`finishing_arm`): with PFC, with
   credits or with neither, with and without HPCC and spraying. A host's
   wake carries the completed payload and names no choice, because
   `host_tx_ready` chooses again. `follows` specifies when the port wakes
   ([HostChoice.lean](HostChoice.lean)): under PFC if any waiting packet's
   class is not paused, with credits if they pay for the head, and
   otherwise if a packet waits. `completed` proves it of the extracted
   `pfc::host::complete`. The two completion arms share
   [CompletionArm.lean](CompletionArm.lean): `Released` states what a
   completion does to one row, and `Released.shown` derives the rest of the
   obligation once.

   `Inv` is the invariant that all nine arms share. It
   has eight parts, and both arms keep each of them:

   - `Real`: the Rust state (`Effect.real`).
   - `Good`: a condition on the configuration of the switch queues.
     `ports_arm` works with any that a completion keeps. Other arms need more.
   - `Sound`: facts of the whole machine ([Sound.lean](Sound.lean)). A
     pending completion names a packet in service here, with its CE bit.
     An LP holds a packet at most once. An arriving packet is not there
     yet. `Sound.step` proves, once for all arms, that `Effects` and the
     per-arm obligation `Keeps` preserve it. `Completes.keeps` proves
     `Keeps` for both completion bodies.
   - `OnCourse`: a queued or arriving packet is ahead of its other copies
     on its route ([Course.lean](Course.lean)). So a packet never returns
     to an LP. `OnCourse.step` proves this once for all arms from the
     per-arm obligation `Travels`. A course is a list of different LPs per
     payload. `Route.distinct` proves that the LPs of every route that the
     extracted `validate::route::check` accepts are different.
     `SprayRoute.decoded_distinct` proves it for the physical nodes of a
     decoded sprayed path, under the spray row's `FabricWired`. Still open:
     the course of each packet in the image, that is, which route its flow
     and kind select, and that each port LP lies at the physical switch
     that `FabricWired` names.
     PFC frames and credit returns have no flow route: they cross one
     control lane from the queue that sends them to the owner of the
     controlled link. Their course is that lane, so a proof that takes
     courses from the flow routes alone does not cover them.
   - `Ticking`: every WFQ clock is valid, tags each held packet and counts
     it once in its class, and is not ahead of an event that has yet to
     run ([Clock.lean](Clock.lean)). `Ticking.step` proves this once for
     all arms from the per-arm obligation `Ticks`.
   - `Issued`: every packet id that an LP holds or that is in flight is
     below the counter of the node that made it ([Fresh.lean](Fresh.lean)).
     So a new id is unused (`Issued.unused`). `Issued.step` proves this
     once for all arms from the per-arm obligation `Issues`. Node ids must
     be below the number of nodes, which `validate::structure::node_ids`
     checks.
   - `Lining`: each switch queue is in the service order of its discipline
     (`InOrder`, [SwitchOrder.lean](SwitchOrder.lean)): by priority under static
     priority, and by finish tag under WFQ. With PFC, the class order in
     `switch_pfc_orders` lists the queued packets with their classes in
     queue order, and every queued packet has a flow with valid classes
     (`Lines`, [PfcChoice.lean](PfcChoice.lean)). [SwitchOrdered.lean](SwitchOrdered.lean)
     proves that a join, a start and a completion keep the service order, and that
     the first packet that may leave is the choice of `SpSpec.select` or
     `WfqSpec.winner` (`InOrder.served`). `Lining.step` proves `Lining` once for
     all arms from the per-arm obligation `LinedAt`. The extracted code has
     debug assertions on. It stops if a paused FIFO queue has no class
     order, where a release build scans the queue, and it compares each
     choice with a scan. The proof does not use that comparison.
   - `reached`: a fact of the run that a state alone does not determine.
     Each arm takes one premise about it, `InRun` ([InRun.lean](InRun.lean)).
     The record `Fixed` collects observations from the log. These include event
     and departure CE bits, packet identity, content, the HPCC record and
     the path selected for the run. `InRun.observe` ties the receiver's label
     and the physical queue slot to the event's input state. In Adaptive the
     selected path must agree with every link already used. The state after
     the call occurs in the run too. For this fact the arm owes `Stores` and `Moves`.
     `Moves`: the arm's `Travels`, a part of its `Keeps`, the invariant
     before and after the call, and where new packets come from. A packet
     that starts at the LP has a new id, or the event was the pacing timer
     that carried it. `Stores`: the call changes no stored identity, makes
     new ids with its own counter and with a size that `fits`, and keeps
     the image. For each stored packet the committed part of the route is preserved.
     A switch can refine the remaining part in Adaptive. A packet that
     gains a choice must join the queue or leave at once (`noted`). A packet that
     joins a queue may use links and has its path. What a call sends over a
     link waited in its queue, or it is a stage message or a control frame.
     So a data or feedback packet that arrives over a link has its path
     (`InRun.arrived`), also with spraying. Records change only at
     this LP or where the call sends. [Facts.lean](Facts.lean) says what
     is read from a Rust state (`reads`) and proves `Stores` for a call
     that creates no packet and queues none (`stores`).

     `Stage.inRun` proves `InRun` for every successful run of the driver,
     for any protocol. The values are read from the run's log
     (`valuesOf`), which holds Rust values only and exists before any arm
     is proved (`Drive.recover`, `Calls.remark`). A value per packet and
     LP is well defined because a packet is served at an LP, and arrives
     there, at most once. [Once.lean](Once.lean) proves this once for all
     arms from `Moves` (`Ahead.step`). `Reuses` is a premise of
     `Stage.inRun` about the driver: `dispatch_into` clears its children
     buffer and `take_timers_into` empties the timer buffer.
     [Into.lean](Into.lean) proves it (`Into.reuses`) from `Enters` and
     `Takes` below. [Passed.stage](Launch.lean) applies `Stage.start`
     with the initial positions and decoded routes, including the link
     commitments of packets already in the image.
     The condition `fits` on a new packet is a parameter. No proof here
     uses it yet. It is for the channel check of the validator. A packet
     of the image does not owe it, because the validator takes such a
     packet with the size that it has: `Stage.start` asks only that it
     ends at a packet boundary (`given`).
     That check requires channels only on the routes of senders that can
     still send. So the run also keeps `Resting`: a sender that was
     `Finished` at admission stays `Finished`. The validator accepts that
     status only when all data is acknowledged. `Stopped` does not
     suffice: an ACK can let a stopped Swift sender send again.

     `Still` ([Facts.lean](Facts.lean)) holds every fact about one state of
     the run that is not in a row. It has three kinds of field. Some parts
     of the state are never changed: the image, the flow, the transport,
     the timer packet, the packet size and the total bytes of each sender
     (`fixedOf`), the flows with a selective record, the flow and the reply
     size of each receiver, the table that finds a sender by its flow, the
     stage records without their progress and release (`planned`), whether
     the run has a table of path choices (`sprays`), and
     the lengths of the tables. The senders keep `Resting` and `Counted`: a
     sender that is done has all its data acknowledged, and a sender starts
     each packet at a multiple of its packet size (`Edge`). The next
     packet of a RoCE or HPCC sender is never below the acknowledged
     data, so a sender that is done sends nothing. A selective pair with
     retries left has a timer if and only if data is in flight, and its
     timeout is not 0 (`Timed`). A TCP sender keeps a
     valid congestion controller (`TcpProof.Host.Valid`), and its kind is
     in `fixedOf`. A TCP sender whose stage is not released waits and has
     sent nothing (`Unreleased`). The RoCE and
     HPCC receivers keep the same for the byte that they expect
     (`received`). For a RoCE or HPCC packet, `Facts.edge` is the byte at
     which it ends or that it acknowledges, and for a TCP segment the byte
     at which it ends. For a packet of the image, this is a packet boundary
     of the flow, or for TCP at most the last byte (`Edged`), and `fits`
     can ask the same of a new one. The table of sent
     TCP segments is in the order of the flows, and each recorded segment
     has at least one byte and ends within its flow (`Segments`). The
     calls that write the table prove this with `Segments.logs`; every
     other call keeps the table. A call that writes no sender
     and no receiver proves all of it with one argument (`Quiet`), and a call
     that writes those of one host owes `Renewed`. The final
     theorem must supply `Still` for the initial state. The timeouts of
     the queue pairs still take their part of `Renewed` as a premise
     (`Spares`).

     The run also fixes what a packet holds when it arrives (`content`: its
     source time and its descriptor). `InRun.comes` says that every pending
     arrival finds its packet in the store, not ended, with this content
     and with the CE bit of the event. For it each arm owes one line of
     `Stores`: it changes only a packet that waits at its LP, arrives
     there, or is new. Two more fields cost the arms nothing: a packet id
     that was not yet given out has no HPCC record (`blank`), and a pending
     event has a valid mark (`valid`).

     No arm needs a premise on the number of packets. An insertion into the
     packet store that returned had room for the packet
     (`StoreProof.shipped_enter_returned`), and an insertion into the
     sprayer's choices too (`StoreProof.store_insert_room`).

     `chosen` is a value of its own because a sprayed packet is stored
     before its path is chosen. In Adaptive the initial rank is zero. At a switch
     the packet can acquire a new rank subject to the prefix already traversed.
     [RouteChoice.lean](RouteChoice.lean) selects a path seen in the trace that
     respects each prefix proved so far. [PathCommit.lean](PathCommit.lean)
     distinguishes the incoming link from the outgoing link selected at a switch.
     In the ordinary modes the whole path stays the same. A finished packet
     gives up its path, but only after it has left the packet table
     (`dropped_choice`).

   **The CE bit of a packet in service.** Scalar has one packet table for
   all LPs. On a link without propagation delay, a packet arrives at the
   next switch in phase 0 of the instant in which its transmission
   completes in phase 1. If that switch marks the packet, the table shows
   the mark before the sender's completion runs. The model's completion
   carries the bit from before the hop. So the view reads the table only
   for the packets in an LP's queue. A packet in service has the bit with
   which it left the queue (`Row.sent`), which the run fixes. The arm that
   starts the service proves that this is the bit in the table then
   (`InRun.sent`). A call may therefore change the CE bit of a packet that
   is in service at another LP (`Same`). The view is weaker in one point:
   it does not show a later change of that bit in the table. The next LP
   shows it as soon as it holds the packet.

   **HPCC's telemetry records.** Scalar writes the record of a departing
   packet into the next LP's `live_int` table during the sender's call.
   The CPU engine sends it as a message. The view treats a record as
   carried by its packet: a row shows the records of the packets in its
   own queue only (`Kept.records`), so no call changes another LP's row.
   `InRun.flying` states the rest: every arriving packet finds its record
   at its target. `InRun.hands` says that a call leaves there the record
   that the run carries on. Two limits follow from this view:

   - The record of a packet in flight is in no row. At the end of a run
     the theorem therefore does not state the record of a packet that is
     still in flight. The engine comparison does compare it: its
     fingerprint covers the whole `RunResult`, with every `live_int`
     table.
   - An arm that fails to remove a record, for example of a dropped
     packet, still satisfies its theorem, because no row shows that
     record. The HPCC row proves that `live_int_remove` takes out exactly
     this packet's record (`live_int_remove_spec`), and that
     `switch_int_drop` leaves one record less for such a packet
     (`switch_int_drop_refines`). No theorem here says that every arm calls
     them. The engine comparison finds such an error only where the
     engines differ.

   The premises are:

   - **`Routes`**: `dispatch_into` clears its buffer and calls the arm.
     It is one premise with one name for all nine arms.
     [Routed.lean](Routed.lean) proves it for each of the nine arms from
     the extracted `dispatch_selected` and from `Enters`: `dispatch_into`
     clears the buffer and calls `dispatch_selected`. `Takes` says the
     same of `take_timers_into`, whose inner function
     `take_superseded_timers` is proved in `Into.take`. `Into.enters` and
     `Into.takes` prove both from the extracted `impl` of the dispatcher.
     Their premise is that the driver uses it (`d.ops`). `Into.enters` is
     about a run without Swift and `Into.enters_swift` about a run with it.
   - `Inv` in the initial state. Outside Adaptive the validator gives a
     switch LP one queue. In Adaptive it checks the port for each outgoing
     link. Each port has its own queue, service slot and ready flag. The
     switch still has a single LP and one sequence of events.
   - `agree` (for a switch arm: the host decoding reads only the host
     store, the TCP ledger and the image) and the static image facts.

   The discipline's completion step in this `Arm` is the shipped WFQ
   step itself (`stepped`). `Clock.meets_spec` proves that in every state
   of `Inv` it is the specification's clock, over the proved arithmetic
   and tag table.

   `wakes` specifies which packet the port wakes for. Under PFC it is the
   first packet whose class is not paused (`firstOpen`, proved by
   `chosen`). With credits it is the discipline's winner, if the credits
   pay for all of it (`afforded`, proved by `paid`). DRR and WRR find the
   winner by the round-robin row's `RoundSpec.choose`, on a copy of the
   scheduler. One difference from the credit row's `CreditSpec.next`: a
   port whose credits are used up does not wake for a packet of zero
   bytes, which would cost nothing.

   **The arm `host_tx_ready`.** The host asks its card whom it takes: a sender, the queue of finished packets, or nobody. `takes`
   ([HostChoice.lean](HostChoice.lean)) is this choice, a function of the state of the host. It is `Card.sends` of the specification of the
   card ([Card/Spec.lean](../Card/Spec.lean)), and `sends_refines` proves that the shipped `card::sends` returns it. If a packet is too large
   for the credits of the link, the card takes nobody.
   - *The card takes a sender* (`sender_handles`, [HostTurn.lean](HostTurn.lean)). The sender builds its packet, the packet is the next one in
     service, and the next round starts behind this sender. The packet never waits in the queue. `Builds` ([Build.lean](Build.lean)) is the body
     of this step, and `frame_ships` ([PairFrame.lean](PairFrame.lean)) says for the four transports what the shipped `pair::frame` makes and keeps.
     `SenderTurn` ([HostTurn.lean](OnSpec/HostTurn.lean)) says that the packet and the sender after it are those of the specification.
   - *The card takes the queue or nobody* (`ready_writes`, [HostArm.lean](HostArm.lean)). [HostReady.lean](HostReady.lean) proves
     what every successful call does to the Rust state (`took`). The packet that leaves is the first one whose class is not paused.
   Both cover every host port, with and without PFC, credits and HPCC. Per-packet spraying may be on or off. With HPCC, an
   ACK or NACK takes its record to the next LP ([Handover.lean](Handover.lean)). `wake_handles` joins the two.

   *After every other step of a host* that may give the card work, the host asks it again (`ask_spec`, [HostAsk.lean](HostAsk.lean)): if the
   card is idle, has no token yet, and would take somebody, the host sends itself one ready event. So no premise on classes or
   credits is needed. `Still.attended` says for each state of a run that a sender waits at the card, in the class of its flow, exactly if it
   has a packet to send and no tick.
   [Serve.lean](Serve.lean) has the body `Serves`, which both `tx_ready`
   arms share, with its laws, effects and the obligations `Keeps`,
   `Travels` and `Issues`. The premises that remain are:

   - `Routes`: the outer dispatcher calls this arm. All arms have it.
   - `Wired`: a packet that leaves over a link of its route, or of the path
     that it was sprayed on, reaches the next LP of its course, and a
     declared channel covers each packet that the run has stored (`Known`).
     `Assembly.wired` ([Open.lean](Open.lean)) derives it from the two parts
     that follow.
     [Wired.lean](Wired.lean) proves the parts on
     links, next LPs and courses (`Wiring.wired`) from the accepted tables.
     Two inputs remain (`Tabled.routes`, `Decoded`): `validate_flows`
     accepted each route, and a sprayed packet has a decoded path that
     starts at the source of its flow. The
     arm also needs that every LP of the Rust image is declared.
     [Covered.lean](Covered.lean) proves the part on channels
     (`Wiring.covered`) for each packet whose hops the validator noted
     (`Noted`). A run with trimming can cut a packet, and a cut packet has a
     shorter delay. `Crosses` says which copies are meant: a cut copy leaves
     a switch and belongs to the flow of a selective RoCE sender, and a copy that is
     not cut has no packet of the image that is already cut. Without `Crosses` the statement is false,
     because the validator bounds the delay of a cut packet only there. The arms
     prove `Crosses` for the packet that they launch. Without trimming both parts hold at once. For an initial packet `noted` gives this from the
     validator's walk of its route with its size. For a packet that the
     run creates, [Sizes.lean](Sizes.lean) proves the size from the
     function that builds it: constant, TCP, RoCE, selective,
     HPCC and Swift data, and their replies.
     [Edges.lean](Edges.lean) connects this to the run. It defines the
     condition on a new packet (`Fits`): data comes from a sender that was
     not `Finished` at the start and has at least the size that the
     validator used, a reply has the size of its receiver, a RoCE or
     HPCC packet ends at a packet boundary, and a TCP segment ends within
     its flow. It also proves that the shipped
     functions for pacing, acknowledgments, timeouts and received data
     keep the boundaries of the sender or receiver that they write
     (`Keeps`, `Awaits`), and that a RoCE or HPCC
     sender that is done has nothing to send (`Tally.busy`). An arm gets
     `Fits` for its new packet with `fits_data` or `fits_reply`.
     [Walks.lean](Walks.lean) proves `Covered` for each packet that the
     run has stored (`covered_run`), from `Given` or `Fits` and the walks
     of the validator (`Walks`). `walks_of` proves `Walks` from the two
     loops of the validator, also for an image with a spray plan
     (`Spreading`). For a packet that the run cuts, `covered_run` also takes the last loop
     of `validate_packets_and_derive_delays` (`Shortened`), which is not extracted. A packet that is
     cut in the image is walked with its own size, and the walk leaves out the link of its
     source (`passedOver`). A sprayed
     packet may take any path of its flow, so for its flow the hops of
     all paths are noted (`Fanned`). Still
     owed: a packet of selective
     retransmission starts below the end of the transfer (`inside` in
     `selective_new`), and `Single`: a flow has one sender. The validator
     refuses a second one (`validate_generators`), but this is not proved
     yet. The validator asks for the reply channel of a sender that was
     done at the start only if the image has data of the flow. For TCP
     it counts only live data, which is less than `Fits`
     says. The course of a payload (`courseOf`) follows its kind: data
     and feedback take the route or the sprayed path (`origin` says where
     they start), a stage notice goes from the source of its flow to the
     target (`notice`), a PFC or credit frame goes to the LP that sends on
     the controlled link (`frame`), and a timer token goes nowhere
     (`roads`). The
     closures that note a hop, and the last loop of `validate_channels`,
     are stated as contracts (`Notebook.Notes`, `Used`).
   - `InRun`: the facts about the run that all arms take. `Stage.inRun`
     proves them.
   - `Listed`: the packet tables of the model image hold the identities
     that the run fixed: the flow, the size and the model's kind of each
     packet id. The model image of a run takes them from the
     run's log, so the final theorem must build it that way. It is not
     built yet.

   **The arm `host_remote_arrival`, fifteen kinds of packet.** `HandlesCase`
   is `HandlesAt` for one kind of packet, and `HandlesAt.of_cases` puts
   the kinds together. Fifteen are proved, on the shipped arm, for every host
   and for runs with and without HPCC and spraying. The body `Answers` also states the effect on the timers of the sender's host
   (`FeedbackTimerEffect`). A case proves it for each call, because it needs
   facts about the state. So `Answers.protocol` holds for data and feedback.
   [HostReplies.lean](HostReplies.lean) joins the kinds. `hostReplies` is the
   step of the whole arm: the packet and the state of the host choose its
   kind, so the step is a function (`hostReplies_once`). `arrivals` makes the
   arm from the cases. The two kinds of HPCC have a step only in a run
   with HPCC. Every packet has one of these kinds
   (`Kind.every`), except the token of a timer and a stage message at a host
   with a TCP stage. A token has no course, so none arrives.

   - *Feedback of a queue pair*, for the four transports. `pairReplies` ([ReactionArm.lean](ReactionArm.lean)) is one step for all of them: the
     pair reacts, takes or leaves its place at the card, and sets its next timers. Then the host asks its card, and the stages that wait for the end of
     the pair start. `pair_feedback` proves that the shipped engine takes this step, for each protocol whose handler does what `Heard` says. The part of a
     protocol is `roceHears` ([RoceFeedback.lean](RoceFeedback.lean)), `selectiveHears` ([SelectiveFeedback.lean](SelectiveFeedback.lean)),
     `hpccHears` ([HpccFeedback.lean](HpccFeedback.lean)) or `swiftHears` ([SwiftFeedback.lean](SwiftFeedback.lean)). HPCC reads the hops
     that the packet brought, which are those that the run fixed for it (`brought_record`). A selective pair rewrites two records, and the records
     of the other pairs stay (`records_kept`, [Recorded.lean](Recorded.lean)). `pairReplies_once` says that the state and the event fix the step, and
     `PairStands.answers` ([PairSteps.lean](OnSpec/PairSteps.lean)) that the reaction is the one of the specification of the
     protocol (`PairAnswers`). A host without selective records only counts selective feedback, as it counts plain feedback (`tallied_feedback`).
   - *Plain data* (`plain_data`, [PlainArrival.lean](PlainArrival.lean)):
     The host counts a packet of a source without a transport.
     The case also covers data that has no branch in the run: Swift data, and
     HPCC data in a run without HPCC.
   - *Plain feedback* (`plain_feedback`,
     [FeedbackArrival.lean](FeedbackArrival.lean)): the source of the flow
     counts it. If the host has no source of the flow, the host counts it.
     The case also covers feedback that has no branch in the run (`Tallied`):
     Swift feedback, HPCC feedback in a run without HPCC, and selective
     feedback at a host without selective records.
   - *RoCE data* (`roce_data`, [RoceData.lean](RoceData.lean)): the
     Go-back-N receiver runs the shipped `arrive` and `respond`, and sends the
     ACK or NACK, if there is one. The host keeps no selective receiver for
     the flow. [AnswerCase.lean](AnswerCase.lean) describes how an answer
     gets a new id, joins the queue and wakes the transmitter if the port is free.
     [ReceiverLaws.lean](ReceiverLaws.lean) shows that the state and event fix
     the step of the RoCE specification (`roce_data_spec`).
   - *HPCC data* (`hpcc_data`, [HpccData.lean](HpccData.lean)): the receiver
     runs the shipped `receive_data`. An answer takes the hops of the data
     packet with it.
     [HpccLaws.lean](HpccLaws.lean) shows that the state and the event fix this step, and `hpcc_data_spec`
     covers data that arrives in order.
   - *Selective data* (`selective_data`, [SelectiveData.lean](SelectiveData.lean)):
     RoCE data at a host that keeps a selective receiver for the flow. The
     receiver runs the shipped `arrive` and `answer`. The answer is a
     selective ACK.
     [SelectiveLaws.lean](SelectiveLaws.lean) shows that the state and the event fix this step, and that it is the one of the
     selective-repeat specification (`selective_data_spec`).
   - *TCP data* (`tcp_data`, [TcpArrival.lean](TcpArrival.lean)): the receiver
     runs the shipped `receive` and answers with one ACK. DCTCP and
     per-packet spraying may be on or off. `Acknowledges.refines`
     ([TcpReply.lean](TcpReply.lean)) says that this is the receiver of the
     TCP specification, with its CE echo. It asks that the segment lies in
     the bytes of the flow and that the receiver is in the validator's
     domain. The step keeps that domain. `tcp_data_once`: the state and the
     event fix the step. If the flow has a SACK row, the receiver also keeps the blocks that arrived out of order, and
     its answer carries them in a table beside the packet (`sack_received`, `sack_attached`).
     When the answer goes to the next LP, `SackTable.Delivered` describes the table there that the byte count of the row selects: the table of
     Falcon bitmaps for zero bytes, the table of SACK blocks otherwise. The validator refuses a row of a TCP answer with zero bytes (`sack::option`).
   - *Acknowledgments at a SACK sender* (`sack_ack_arrival`, [SackAckArrival.lean](SackAckArrival.lean)): an ACK
     with or without blocks at a sender with a SACK row. `sackAckReplies` ([SackReplies.lean](SackReplies.lean)) is one call of the
     shipped `sack::step`, then the stages that count the end of the flow and those that start. `sack_called`
     ([SackCalled.lean](SackCalled.lean)) reads the shipped call for every form of the host store. The step reads only the reply of its own
     packet (`fed_framed`, [SackAcked.lean](SackAcked.lean)), so the row of the model does not hold the replies in flight, which lie in the table of the
     receiving host. The run supplies the blocks of the packet
     (`InRun.flying`). `Written.rule` ([SackStep.lean](OnSpec/SackStep.lean)) says that the step is one of the SACK specification.
     Without a row for the flow the packet is an ordinary acknowledgment, or counts as plain feedback.
     *Premise* `Positive`: each TCP flow of the image has bytes to send. The validator checks it (`tcp::positive_sizes`).
   - *The header of a cut packet* (`header_arrival`, [HeaderArrival.lean](HeaderArrival.lean)): the selective receiver answers with a NACK if it still waits
     for the packet (`trimmed_reply`). The header is no delivery: no counter of received packets changes and no stage starts.
   - *TCP acknowledgments* (`tcp_ack`, [TcpAckArrival.lean](TcpAckArrival.lean)):
     new and duplicate acknowledgments, fast retransmission, and the release
     and the start of the sender's timer, with and without DCTCP and
     per-packet spraying. With spraying each new segment gets its path. The sender runs the shipped `feedback`, the
     ledger drops the acknowledged segments, and `prepare` plans the segments
     that the sender asks for. `Credits` ([TcpAckStep.lean](TcpAckStep.lean))
     is this step, and `tcp_ack_once` says that the state and the event fix it.
     `Credits.refines` ([TcpAckSpec.lean](TcpAckSpec.lean)) says that it is
     the step of the TCP specification: the window, the recovery, the
     retry, the new data and the timer. It assumes nothing about overflow, because a call that
     returned did not overflow (`planned_spec`,
     [TcpPrepared.lean](TcpPrepared.lean)). `tcp_ack` proves
     `FeedbackTimerEffect` itself, so it has no premise `releases`. Its own
     premises are:
     - `OneSender`: a flow has one sender in the image. The validator checks it.
     - `Controlled`: in the image, the congestion control of each TCP sender is
       the one of its flow. The validator checks it (`validate.tcp.dctcp`). That
       the sender stays in the validator's domain comes from `Counted`.
     - `armed`: the model image reads the armed timers with `armedTimers`.
     - `starts`: data starts at the host with its sender.
     - `once`: the whole relation of the arm is a function. The final theorem
       needs this as well.

   - *Credit returns and pause frames* change the link control of the host, and then the host asks its card, because a sender or a packet of
     the queue may be able to go now. `controlReplies` ([Controls.lean](Controls.lean)) is this step for both. No sender changes, because a sender
     that waits keeps its place at the card.
     - *A credit return* (`credit_return`, [CreditArrival.lean](CreditArrival.lean)) gives the credits back to the counter of the link. The host always
       asks. `credit_spec` ([CreditLaws.lean](CreditLaws.lean)) says that the counter is the one of the credit specification, in every run.
     - *A pause or resume frame* (`pause_frame`, [PauseArrival.lean](PauseArrival.lean)) enters or leaves the controller set of its class. The host asks if
       the frame releases the class. `command_spec` ([PauseLaws.lean](PauseLaws.lean)) says that the controller sets and the release are those of
       the PFC specification. It takes one fact about the set of the frame's class before the call: its members are in ascending order (the extracted
       model of `BTreeSet` is a plain list). The run supplies this (`Gates`, [HostStands.lean](OnSpec/HostStands.lean)).
     `controlReplies_once` says that the state and the event fix the step. `host_commanded` and `host_refunded`
     ([HostControl.lean](OnSpec/HostControl.lean)) prove the rows, in a run of any protocol.

   - *Stage messages* (`stage_notice`, [StageArrival.lean](StageArrival.lean)):
     the stages of the host that wait for the flow count the bytes, each
     stage that is then ready starts, and the message ends. A start is a
     compute timer, a stage message with its lead time, or a queue pair of
     Go-back-N, selective RoCE or HPCC. Their new packets wait for their timers.
     A TCP sender starts at once: the segments of its first window join the queue, and
     with spraying each of them gets its path. The number of starts has no bound
     (`Openings`, `launched`, [Releases.lean](Releases.lean)).
     [StageLaws.lean](StageLaws.lean) relates the step to the stage
     specification: the counters take one `StageSpec.advance` at each
     stage that waits (`counted_spec`), a stage starts only with all its
     inputs (`Opens.spec`), and a timer starts as `StageSpec.start`
     says (`opened_spec`).
     - *The index:* the case speaks of the stages that the index names for
       the flow (`waiters`) and of the set of ready stages in the index.
       The index agrees with the stage records in every state of a run
       (`Still.indexed`): the index that a run starts with does
       (`built_indexed`), and a delivery, a completion and the starts of an
       event keep it ([StageIndexed.lean](StageIndexed.lean)). So a message
       counts at exactly the stages that list the flow among their inputs
       (`counted_stage`, [StageNamed.lean](StageNamed.lean)), a search
       returns the first stage that can start (`ready_first`), and none is
       left after the starts (`Openings.exhausted`).
       *Open:* `counted_stage` takes as a premise that no stage lists a flow
       twice. The validator checks it, but the function that does so is not
       extracted.
     - `nodes`, `small`: the two images have the same number of nodes, and
       each node id is below it. `sized`: a packet that the call makes fits.
     - `starts`: data and stage messages start at the host that sends their
       flow. `Mapped.opener` ([StageCourse.lean](StageCourse.lean)) gives it.
     - `Tokens` and `OneSender`: facts about the image, as below.

   - *Stages in the RoCE and HPCC cases.* Data and feedback of a
     Go-back-N, a selective RoCE and an HPCC pair may finish or advance
     stages, and the stages that are then ready start in the same call.
     - *Data* (`Arrived`, [StageReceive.lean](StageReceive.lean)): the
       stages that wait for the flow count the bytes with the shipped
       `record_inbound_progress`. `received` is this case for the three
       receivers.
     - *Feedback* (`PairFollows`, [StagePair.lean](StagePair.lean)): if the
       acknowledgment ends the pair, its successors count it with the
       shipped `complete_local_successors`. `followed` is the end of the
       shipped arrivals, from `complete_pair` on.
     - *The starts* are those of a stage message (`Ensues`). `staging`
       ([StageAnswer.lean](StageAnswer.lean)) puts them after any arrival
       that queues at most one answer (`withStarts`).
     - *Premise* `Starting`: the facts `nodes`, `small`, `Tokens`,
       `OneSender` and `starts` as for stage messages. With spraying also `sprayer`:
       the image has a sprayer whose choices lead to paths. `pinned`: the image names the token of each queue
       pair (`Passed.pinned`). `opening` comes from the run (`InRun.opening`): the
       LPs issued the ids that the image names. So the id of a new segment is not
       the token of a timer.

   *Go-back-N and HPCC with spraying.* The shipped handlers of Go-back-N data and feedback and
   of HPCC data and feedback release the stages with spraying switched off
   (`activate_causes::<false>`). A TCP sender among these stages would send its first
   window without paths. So `roce_data` and `roce_feedback` take `Selecting`
   ([Selecting.lean](Selecting.lean)): a Go-back-N pair stands in an image with a path table only if that table is there for the labels of PLB, and
   then the pair and every TCP flow keep their static route. For a packet on a static route the release with spraying does nothing more than
   the release without it (`unsteered_draws`). The compiler and the validator refuse every other mixture (`Woven.neighbour`).
   `hpcc_data` and `hpcc_feedback` are for runs without spraying.

   The premises are
   `Routes`, `InRun`, `Listed`, and:

   - `Fits` ([HostCase.lean](HostCase.lean)): facts that `InRun` does
     not give. All are about the image: the state tables have the lengths of
     the model image's, the timer of a queue pair carries its token, for
     RoCE and for HPCC, and no two senders of a host have the same flow.
     What an arriving packet holds, that a finished
     pair has everything acknowledged, and that a pending event is marked
     only if it may be, all come from the run.
   - `Tokens` ([Tokens.lean](Tokens.lean)), for stage messages
     and the stages that start in an arrival: the timer
     of a queue pair carries its token (`.rocePacingTimer`). A fact about the
     image, which `Start.tokens` gives. `Fits` has it for RoCE and HPCC pairs.
   - `Separate` ([Edges.lean](Edges.lean)), for Go-back-N and HPCC data and
     for RoCE feedback: in the image, a selective pair has no feedback with a
     cumulative acknowledgment and no Go-back-N or HPCC receiver. The
     validator checks both. So a cumulative ACK or NACK never reaches a
     selective pair (`cumulative_feedback`).
   - `once` and `armed`, for the kinds of feedback. `once` says that the
     state and the event fix the step of the whole arm. Each kind has this
     theorem already; the join of the kinds gives it for the arm. `armed`
     says that the model image reads the armed timers of a host with
     `armedTimers` ([Armed.lean](Armed.lean)). With both, the cases prove
     `FeedbackTimerEffect` themselves (`feedback_effect`,
     [TimerEffect.lean](TimerEffect.lean)): the reaction releases the timer
     of its own flow or keeps it, it arms at most one new one, and it leaves
     the timers of the other flows as they were.
   - `selective_data_spec` needs a valid receiver (`ReceiverInv`), and the steps of a queue pair need a pair that stands (`PairStands`).
     `shipped_stands` and `swift_stands` ([StageRun.lean](OnSpec/StageRun.lean)) prove both in each state of a run (`HostStands`), with collectives too.
     `healthy` ([SwiftStates.lean](OnSpec/SwiftStates.lean)) adds the receivers of Swift.
   - `Returns`, for the kinds with an answer and for TCP acknowledgments: three facts about the image. The node
     tables have the same length, each node id is a position in the table,
     and a feedback packet starts at the declared target of its flow.
   - `sized`: `fits` is `Edges.Fits`, the size condition of the validator's
     channel check. An answer meets it (`Reception.answer_fits`,
     [AnswerFits.lean](AnswerFits.lean)), and so does each packet of a stage
     that starts (`start_fits`, [StageFits.lean](StageFits.lean)).
     `Segments.fits` in [TcpInside.lean](TcpInside.lean) is this for each new
     TCP segment.
   - `EmptyTimers` (a part of `Starting`): the sender of a compute stage of the
     image has packets of 0 bytes. `validate_compute_stage` checks it.

   **The arm `host_packet_arrival`.**
   [ArrivalArm.lean](ArrivalArm.lean) proves `Arm` (`spray_arrival_arm`) for a
   packet that arrives at its own source, with and without per-packet
   spraying. `arrival_arm` is the case without it.
   The packet joins the queue of its host, the source makes its next
   packets, and an idle transmitter wakes up. `Sources`
   ([HostSource.lean](HostSource.lean)) states what the source does, in terms of the shipped
   functions, for three kinds of packet:

   - *A preloaded packet* (`preloaded`): the host has no generator for its
     flow. The host only counts the packet.
   - *A packet of a constant-rate source* (`constant`): the shipped
     `source::constant` makes the next packet, if there is one, and its
     later arrival.
   - *The first segment of a TCP flow* (`tcp`): the shipped `tcp::initial`
     charges the segment, `tcp::prepare` makes the other packets of the
     window, and the sender's timer is armed if there is one.
     [TcpCounts.lean](TcpCounts.lean) proves what this does to the
     sender's counters.

   With per-packet spraying the handler also chooses a path for the packet
   that arrives and for each segment that a TCP sender adds (`Left.draws`). `DrawsAll` is the chain of
   these injections, and `DrawnAll` says that each packet of the chain has its path at the end. What the choice does is proved for all four
   modes (`injected` in [Injection.lean](Injection.lean)): the shipped
   `spray_commit_injection` gives the packet a path that the engine
   decodes, and changes the choice of no other packet. It asks that the
   packet has no choice yet, that the sprayer's table is that of the image
   (`Choosing`), and, about the image, that its link tables join the
   switches and hold both hosts of each sprayed flow (`Charted`).
   `Woven.charted` ([Fabric.lean](Fabric.lean)) proves `Charted` from two
   checks of the validator. `validate_flow_spray_state` is the extracted
   function. `validate_fabric_links` is **not extracted**: `Joined` says
   what it checks, as a predicate that can be evaluated on an image. The run
   gives the first two in every state (`Still.choosing`, `InRun.unnoted`):
   a packet of a pending arrival or pacing timer, and a packet with a new
   id, have no choice. Each arm shows for this that only a packet that it
   puts into the queue of its LP gets a choice (`Stores.noted`).

   In a run with Swift the arm holds for its calls to the common dispatcher
   (`Shares`). The premises that all arms take are `Routes`, `InRun` and `Listed`.
   The others are:

   - `tabled`: the hosts are in a table. Every run has one, also with Swift (`has_table`).
   - `lone`: one host has the generators of a flow. The validator checks that
     each sender is on the host that is the source of its flow. The
     final theorem takes it from the accepted image.
   - `filled`: the host and switch tables have the lengths of the model image's
     tables. The final theorem takes it from the image and from `Still`, because no
     call changes these lengths.
   - `comes`: what an arriving packet is (`Comes`): it is stored, it has not
     ended, it is data, its descriptor and CE bit are those that the run fixed,
     and its course starts at this host. The final theorem takes most of it
     from `InRun`.
   - `full`: no data packet of a TCP flow is empty (`Edges.Nonempty`).
     `Edges.nonempty` proves it for `Fits`, if no packet of the image is
     empty. The validator refuses such an image.
   - `made`: a packet with a new id has the identity that the run fixed for
     that id. It is `InRun.made`; the final theorem passes it on.
   - `starts`: the courses of two data packets of one flow start at the same
     LP. The static rule for courses in [Wired.lean](Wired.lean) will prove it: a course of data
     starts at the source of its flow.
   - `sized`: what meets `Edges.Fits` also `fits`. The arm proves
     `Edges.Fits` for each packet that it makes, from what the shipped
     `source::constant` and `tcp::prepare` make.
   - `nodes` and `small`: the two node tables have the same length, and each
     node id is a position in the table. Both are facts about the accepted
     image.

   **The arm `host_pacing_timer`, in runs without Swift.**
   [Paces.lean](Paces.lean) proves `Arm` (`pacing_arm`) for the shipped
   `dispatch_host_pacing_timer`, with and without spraying. The handler reads the packet of the timer
   (`paced`), and the packet says whose tick it is:

   - *A RoCE or an HPCC token* is the tick of a queue pair (`queue_pair_ticks`, [TickArm.lean](TickArm.lean)). It says that the time of the last
     frame plus its gap is over. The pair decides again what it does next: it waits at the card if it has a packet to send, and else it rests. No packet is built
     here. Go-back-N, selective repeat, HPCC and Swift have one function for it, `host_pair_tick`, and one proof
     (`pair_tick_rung`, [PairTick.lean](PairTick.lean)). `SendersStand.ticks` ([PairTimers.lean](OnSpec/PairTimers.lean)) says that the step is the one of the
     specification (`PairTicks`).
   - *A data packet of a compute stage* is the end of the compute interval.
     The packet ends, the stages of the host that wait for this flow count it,
     and each stage that is then ready starts (`compute_ended`,
     [StageDone.lean](StageDone.lean)).
   - *A stage message* is the end of its lead time. The packet goes to the
     host of the next stage over a channel of its own, and the stages here
     take the same step (`notify_ended`). `StageTicks`
     ([StageTurn.lean](StageTurn.lean)) is the policy of both ticks, and
     `stage_turn` the proof. The stages start by the loop that an arriving
     stage message uses (`Openings`).

   *With spraying* a packet gets its path when its source sends it.
   A timer that ends drops the choice of its packet. *More premises for
   a run with spraying:* the image has a sprayer, and its choices lead to paths
   (`Charted`). No run has both HPCC and spraying, because the validator refuses an image with both.

   `turn_arm` ([Turn.lean](Turn.lean)) takes the effect of a stage tick on one host
   (`Turn`) to `Arm`. Each new packet of a stage that starts meets
   `Edges.Fits`, the size condition of the validator's channel check (`start_fits`,
   [StageFits.lean](StageFits.lean)). Its sender has more to send, so it was not done when the
   run began. Besides `Routes`, `InRun`, `Listed` and the premises that the
   arrival has (`filled`, `nodes`, `small`), the arm takes:

   - `sized`: `fits` holds where `Edges.Fits` does.
   - `lone` (`OneSender`): no two senders of the image have the same flow.
   - `timers` (`EmptyTimers`): the sender of a compute stage of the image has
     packets of 0 bytes. `validate_compute_stage` checks it.
   - `tokens`: if a pending pacing timer carries the token of a queue pair,
     the token is stored. For data and stage messages the run gives this
     (`InRun.begins` and `InRun.carries`).
   - `steady`: the timer of a queue pair carries its token (`Tokens`).
     `Start.tokens` proves it from the validator's check.
   - `staffed` (`Staffed`): the sender of a compute stage is a constant source. The
     validator refuses any other.
   - `ways` (`Ways`): the target of a stage message is another LP on its
     course, the image declares a channel to it for stage messages, and the
     delay of the channel is the lead time that the sender of the message
     has. The validator checks this.
     These three are facts about the image. No call changes the kind of a
     sender, its token or its lead time (`fixedOf`), or the role of a stage.
   - `alone`: a host has one sender for a flow. The validator checks it.
   - `starts`: the course of a data packet contains the host that has the
     sender of its flow.

   **The arm `switch_tx_ready`.** `ported_arm`
   ([SwitchSelect.lean](SwitchSelect.lean)) proves `Arm` in every run: the five
   disciplines, each without link control, with PFC and with credits. HPCC and
   per-packet spraying may be on or off. The policy `controlled`
   ([SwitchPauseRound.lean](SwitchPauseRound.lean)) says what a port without
   credits does:

   - Without PFC, FIFO, static priority and WFQ serve the head of the queue
     (`head_took`). DRR and WRR serve the packet that `RoundSpec.choose`
     selects, at any position, and the scheduler goes on from the
     specification's next state (`round_took`, [SwitchRound.lean](SwitchRound.lean)).
   - With PFC, FIFO, static priority and WFQ serve the first packet whose
     class is not paused (`open_took`). DRR and WRR select among the packets
     whose class is not paused. The queue that DRR checks for a drained class
     still includes the paused packets (`turn_took`).
   - A start takes the packet's own bytes off the port's counter (`charged`).
     With PFC it also takes them off the occupancy of the incoming link and
     class, removes the oldest entry of its class from the class order, and may
     send one resume frame first (`draining`, `resumes`). The body gives these
     through the shipped functions `threshold::drain` and `PfcClassOrder::pop`,
     evaluated (`settle`, `dequeued`). The PFC row proves what they do.
     `lined_start` proves that the class order still agrees with the queue.

   The premises are those of `host_tx_ready` (`Routes`, `Wired`, `InRun` and
   `Listed`) and four more:

   - `filled`: in every state of the run each table has as many rows as the
     image declares LPs of that kind. With it the id of a new control frame,
     which is the next id of its LP, occurs in no row.
   - `roomy`: one more packet fits into the packet store. It holds while
     fewer than `2^30` packets are stored.
   - `Controls`: a control frame of 64 bytes is one of the sizes that the image
     allows, and the LP that sends on the link that a frame controls is on the
     course of the frame.
   - `moded`: the run has a spray table exactly if the arm runs with spraying. The
     credited handler asks the run for it, and the other parts of the arm use
     their constant.

   The invariant's `Good` is `Ported`, the same for all arms of a run. It says two
   things of a port. `Linked`: each monitor of a port with PFC or credits has a
   declared channel to the LP that sends on its link (`Claimed`). `Firm`: the
   validator accepted the ECN policy, only a FIFO queue with PFC has a class order,
   and a run without HPCC has no telemetry. The start of the run owes it; the arms
   and the completion keep it.
   [SwitchReadyArm.lean](SwitchReadyArm.lean) has the part of the proof that
   does not depend on the discipline (`ready_handles`). Another way to serve
   the queue owes only `Took`, `Starts` and `Frames`.

   *Ports with credits* (`credited`):

   - The discipline picks a packet as at a port without link control. The packet
     leaves if the credits of the link out pay for it (`pays`, `affords`).
     Otherwise the call only spends its token.
   - A start takes the credits, removes the packet from the monitor of the link
     over which it came, and may send one frame first that returns the freed
     credits (`credits`, `returnOf`). The link is the first one of the packet's
     route, or of its sprayed path, that leads to this LP (`cameOver`; `came`
     proves that the shipped walk finds it). The body gives the units, the release and
     the threshold for a return through the shipped `packet_units` and
     `credit::release`, evaluated. The credit row proves what they do.

   *Runs with HPCC* (`counting`, [SwitchTelemetry.lean](SwitchTelemetry.lean)). A
   port with telemetry also counts the bytes that leave. An HPCC data packet gets
   one more hop in its record: the bytes that still wait, the time, and the counter
   before the packet left (`stamp`). An ACK or NACK takes its record along
   unchanged. The record leaves the row of this port and enters the row of the next
   LP before the packet arrives there, with the hops that the run lists for that
   arrival (`handsOver`). `int_dequeued` proves that the
   shipped `switch_int_dequeue` computes `stamp`.

   **The arm `switch_remote_arrival`.** `remote_arm`
   ([SwitchRemote.lean](SwitchRemote.lean)) proves `Arm` at every port, in runs
   with and without HPCC and per-packet spraying, for every packet kind that
   visits a switch. The body is `landings`:

   - Data or feedback joins the queue or is dropped, as `QueueSpec` decides with
     tail drop or the ECN ramp. The place is that of the discipline: the end
     for FIFO, DRR and WRR, `SpSpec.rank` for static priority, and the rank by
     the stamped tag for WFQ. The byte counter grows by the packet
     (`bare_touched`, [SwitchArrive.lean](SwitchArrive.lean)).
   - With PFC the monitor of the incoming link may refuse the packet, and it
     may send one pause frame before the ready event. At a FIFO port with a class
     order the packet joins that too (`metered_touched`,
     [SwitchPfcArrival.lean](SwitchPfcArrival.lean)).
   - With credits the monitor owes the credits of the packet. An idle port
     wakes for the packet that goes next, if the credits pay for it
     (`credited_touched`, [SwitchCreditArrival.lean](SwitchCreditArrival.lean)).
   - A pause or resume frame changes the paused classes of the port that it names
     (`paused_took`, [SwitchPaused.lean](SwitchPaused.lean)), and a credit
     return gives the credits back (`repaid_took`,
     [SwitchRepaid.lean](SwitchRepaid.lean)). Both frames end here.
   - With HPCC the record of the packet is in the telemetry of the port before the
     packet arrives. A packet that joins brings it into the row
     (`Landing.bring`), as the run lists it for this arrival. When a packet is
     dropped, the records of the other packets stay (`drop_emptied`,
     [SwitchDrop.lean](SwitchDrop.lean)). No theorem says that its own record goes, as
     explained above.
   - With spraying the monitor finds the incoming link on the path that the run chose for
     the packet (`entered`, [SwitchMeter.lean](SwitchMeter.lean)). A packet that is dropped
     and leaves the table loses its choice, and no other packet does (`retired_paths`).

   The body uses the shipped functions, evaluated, for the thresholds of PFC and
   credits and for the stamp of WFQ. Their own rows prove what they do. The arm has three
   premises of its own. `classes`: both classes of a flow are below 8, which the
   validator checks. `rooted`: in the image, the link out of a port with link
   control starts at the LP of the port, which the validator checks too. No call
   changes a link (`Still.switches`, [Facts.lean](Facts.lean)), so this holds in each
   state (`Rooted.homed`). `roads`: a stage notice and a pacing token do not visit a switch
   (`Wiring.roads` proves it). A packet of the
   service lane has its path before it arrives (`InRun.arrived`).
4. **F1 to F5 hold for one successful run**, in [Lawful.lean](Lawful.lean). Each has
   the same two premises: the `Execution` of the run, which
   [Production.lean](Production.lean) builds from a call of the driver
   that returned, and `Lawful` for the body of the arms.
   - *What a whole run says about the records.* When the driver's loop returns, the
     engine has recorded what the model has (`Ledger.Sees`, the last conclusion of the
     run theorems). In every mode the twelve summary counters are equal. In
     Full observation three things more are equal: for each payload id the recorded packet
     (its id, flow, size and CE bit, and its kind as far as the model has kinds), the
     departures and the arrivals. The engine appends its departures and arrivals in the
     order of the calls and the model keeps them sorted by event key, so the theorem
     compares the engine's rows after sorting. No premise is about the records:
     each of the nine handlers proves what it records (`Shown.books`), and a run
     starts with nothing recorded (`Starts.reports`).
     An arrival at a source, a pacing timer and a timeout inject each packet that joins
     the queue once, in order, and record nothing else. A start of a transmission records
     nothing, and a completion records the departure. An arrival at a switch
     records the packet with the CE bit that the switch gave it, and whether it was
     admitted or dropped (`Landing.notes`, [SwitchLanding.lean](SwitchLanding.lean)). An
     arrival at a host records how the packet ends (`Plan.ends`), then each packet that it
     injects. A pause frame, a credit return and a stage message leave no record.
     The relation that the run keeps is `Reports` ([SwitchState.lean](SwitchState.lean)).
     Beside `Sees` it has two facts about the CE bits. On a link without propagation
     delay the next switch can set the bit before the completion runs, and Rust then
     records the packet with it. By then the record of the packet has the bit already.
   - *What the end of a run says about the packets that stay.* `resumable_packets` returns
     the packets of the store and each sent TCP segment that the store does not have. The model
     lists the packets that wait, are in service, or come with an arrival or a pacing timer,
     those that the image pins, and the sent segments. `Passed.residents`
     ([Residents.lean](Residents.lean)) proves that the two lists are equal: the same ids in the
     same order, and for each packet the same flow, size, kind (as far as the model has kinds)
     and CE bit. It uses that no pending event is due when the loop returns, and
     the facts of the run about where each stored packet is (`Residing`, [InRun.lean](InRun.lean)). A switch may
     have cut a packet, so it also uses that no sent TCP segment is a cut packet (`Stage.unlisted`).
     It is a theorem of its own, about the `Execution` that the run theorems conclude, and about a
     call of `resumable_packets` that returns. Its one new premise about the environment is
     the contract of the sort (`Orders`). That the call returns is not proved.
   - *What is not proved about the result of a run:*
     - The theorem is about the state at the return of the loop. `TransitionState::finish`
       makes the `RunResult` from it: it sorts the rows by event key and drops the keys. This
       step is reviewed, not proved. The sort has one possible result, because the keys
       of the rows are distinct: no two events have the same key, and an event writes
       at most one departure and one arrival. This last fact is read from the handlers; there is no
       lemma for it.
     - The theorem about the packets that stay does not compare the other fields of a packet's
       header. The model has only the id, flow, size, kind and CE bit. It is about the
       store at the return of the loop. That `finish` hands over this store unchanged is read, not proved.
     - The rows of the schedulers, of the ECN queues and of the transports have no
       counterpart in the model.
     - The fields of a packet's header (sequence numbers, time stamps, path) are in the
       records of the engine and not in those of the model.
     So in F2, F3 and F5, where `SameMachineResult` compares two results of the model, the
     summary, the recorded packets, the departures and the arrivals are also those that
     the engine holds when its loop returns, like the state and the pending events.
   - *`Lawful`* is one lemma per body: its result is determined, its
     observations carry the key of the event, each event for another LP
     has a declared channel, and service starts as `Starts` says.
     The bodies of all nine arms have it (`Assembly.Proves.lawful`).
   - *F1* (`lookahead`): each event that the run sends to another LP
     arrives at least its channel's delay later.
   - *F2* (`serial_round`) is about one round of the model. From a point of a run
     to the stop time, a safe-horizon round with one horizon for all LPs executes the
     next events of the run and no others, and the rest of the run leads from its end to the
     run's result. Before December 22, 2026, this theorem had premises that no round
     can meet, so it said nothing.
   - *F3* (`serial_rounds`): rounds from the image to the stop end in the
     run's result. F2 and F3 do not say that the parallel engines perform
     such rounds.
   - *The horizon* (`horizon`): the horizon that the engines take, the smaller of `S + 1`
     and `G + L`, is safe in every state of a run, so also between two rounds: no
     LP can still receive an event from another LP with a time below it. `S` is the
     stop time, `G` the least time of a pending event and `L` the least delay of a
     channel. Rounds with this horizon, from the first state to the stop, end in the
     run's result. The theorem does not assume that the horizon is safe. It needs
     positive channel delays, which an accepted image has, and it is about the rounds
     of the model, as F2 and F3 are.
   - *The rounds exist* (`rounds_exist`, [RoundExists.lean](RoundExists.lean)): from every
     point of a run to the stop there is a round with this horizon, and it executes at least one event if one is
     left up to the stop. And there are such rounds, one after the other, from the first
     state to the stop, and they end in the run's result. The run must go to the stop of the
     image: the caller sets no horizon, or one after the stop. So the premises of F2, F3 and
     `horizon` about rounds can be met for every run without a horizon of the caller. The concrete runs of
     [Accept](../Accept/ASSUMPTIONS.md) all set one, so no concrete run meets the premise
     `d.cut = none` of these three theorems yet. `accepted_rounds_exist`
     ([Run.lean](../Accept/Run.lean)) says this for the run of an accepted image. The
     theorem needs positive channel delays and that each channel carries arrivals only
     (`ChannelsReferenceDirectedLinks`), which an accepted image has: a retransmission
     timeout holds no packet, so an envelope cannot carry it. The rounds that the proof builds
     take the LPs in the order of the image. The theorem does not
     say how many rounds there are, or that another order of the LPs also gives a round, or that an
     engine executes them.
   - *F4* (`starts`) names the packet by `choice`, and it says only as much as
     that choice does. At a switch the choice of the run (`Setting.port`) is the
     specification's: `disciplined` ([SwitchSelect.lean](SwitchSelect.lean)).
     Under static priority the packet that leaves is `SpSpec.select`, under WFQ
     `WfqSpec.winner`, and under FIFO the oldest one, each among the packets whose
     class is not paused. DRR and WRR use `RoundSpec.choose`. The proof uses that
     each queue is in service order (`Lining`). At a host the choice is that
     of `hostPort`.
   - *F5* (`reordered`): an order that keeps each cause before its effect,
     and the key order at each LP, can be executed and ends in the
     run's result. It has no premise about commutation.
     `UnsoundReorderingCounterexampleShape` shows that the key order at
     an LP is needed. [EagerStart.lean](EagerStart.lean) shows that a port
     which chooses early changes the result.

   **The run theorems.** The first section of this file says what `first_run` and
   `first_swift_run` cover and lists their premises. Each gives the initial state of the
   model, the `Execution` with the bodies of the nine arms, and `Lawful` for them. That
   a TCP flow beside a Go-back-N pair keeps its static route is no premise (`Selecting`):
   `Sprayable.selecting` proves it from the shipped check.

   [ImageWitness.lean](ImageWitness.lean) proves the premises about the image
   together for one image, and [SwiftImageWitness.lean](SwiftImageWitness.lean) does
   it for `first_swift_run`. [RenoRun.lean](../Accept/RenoRun.lean) has a run of two steps
   that meets all premises, without monitors and without stages.

   **The nine arms of one run**, in [Assembly.lean](Assembly.lean). `assembled`
   takes what each arm proves (`Proves`) and gives the `Execution` of the
   shipped driver and `Lawful` for all arms together. All arms use one
   invariant, one timer buffer and one `choice`. [Open.lean](Open.lean) puts in
   all nine arms (`bodies`). `switch_tx_ready` ([SwitchOpen.lean](SwitchOpen.lean))
   and `switch_remote_arrival` hold for every run. The other host arms hold for every run
   without Swift, with HPCC or spraying on, or neither. `Open` has the
   premises that the arms still have. `Remote`
   ([RemoteOpen.lean](RemoteOpen.lean)) has those of the remote arrival at a
   host. What remains besides them:
   - *The driver:* `Enters` and `Takes`. `Into.enters` and `Into.takes` prove them
     for the shipped dispatcher (the premise `ops` of `first_run`, and `Driven.ops`). The shipped function that each
     arm calls (`Routes`) follows from `Enters` (`Routed.lean`).
   - *The image:* `StaticImageWellFormed`, `DescriptorOracleWellFormed`,
     that no packet visits an LP twice, and `Accepted`: the lengths of the
     tables, and that a flow has one sender. `Mapped` ([Mapped.lean](Mapped.lean))
     says that the course of each packet is `Wiring.courseOf` of the accepted
     routes, and that each sender is at the source of its flow
     (`validate.rs` refuses other images). From it follow the wiring of the
     links, where data of a flow starts, and where an answer starts.
   - *New packets:* the invariant keeps a condition `fits` for each stored
     packet. The packet arrival, the pacing timer and the timeout prove `Edges.Fits` for each new packet
     (a packet boundary of its flow, and a size that the validator's channel check
     covers), so there `sized` asks only that `Edges.Fits` implies `fits`. The same
     holds for the remote arrival.
   - *Arriving packets:* `Arriving` says that no data packet of a TCP flow is
     empty (`full`; `Edges.nonempty` gives it from the image). That a pending arrival at a source is data at the first LP
     of its course comes from the run (`InRun.begins`).
   - *Tokens:* the run starts with the token of each queue pair
     (`Loaded`). That it stays comes from the run (`InRun.tokens`,
     `Loaded.token`).
   - *Pacing timers:* `Clocking` ([PacingOpen.lean](PacingOpen.lean)) says
     that a stage message has a channel of its own (`ways`) and that the timer of a
     compute stage has 0 bytes (`timers`; `Staging.timers` gives it from the
     validator's check). For a run with spraying it also has three
     premises (`alone`, `recovers`, `sprayer`).
   - *Stages:* `Shared.staffed` says that a compute stage has a constant source.
   - *The model image and the run:* `Listed`, and that the marks of the
     events are those of the log. The marks can be read from the log,
     because the log is the same for any marks (`logged`). The packets of the
     model image are read from the log too: `runImage`, in the setting of a
     real run (`Launch.setting`, [Setup.lean](Setup.lean)), has both.
   - *The start:* `Synced` and `Represents` for the first state
     (`Passed.whole`).
   - *Storage:* `StorageOK` at each call of the log.

   [Determinism.lean](Determinism.lean) shows why F2 and F3 cannot use
   the cursor-free `graph body`. Its reply carries the cursor and every
   child key records it, so `pins_cursor` makes determinism force one
   cursor per role input. `Loose.nondeterministic` is an emitting body
   without the pin. [Pin.lean](Pin.lean) therefore runs the restriction
   `pinned body cursor`. Its graph is
   deterministic when the cursor-free body is `Determinate`, and its
   frames are transitions of the cursor-free body. [Pinned.lean](Pinned.lean) lifts
   `Protocol`, `Implements` and `Binding` to the pinned body given
   `CursorLinked`: the view's invariant equates the decoded cursor with
   `nextOriginSeq`. `Loose.pinned_deterministic` and
   `Loose.pinned_returns` show the pin is satisfiable. The production
   state family must decode the per-LP cursor into the private state
   and store the advanced cursor in `nextState`. `production_pinned`
   runs the pinned body from a binding of the cursor-free body.
   [Union.lean](Union.lean) assembles one body per handler arm.
   `Protocol`, `Functional`, observation keys and every other
   per-transition obligation (`Dispatched.lift`) distribute over the
   arms, so each protocol row can supply its arm separately.
5. The driver preserves the observer's call order and arguments.
   Binding specific sinks and diagnostic planes, checkpoint encoding
   and reconstruction remain separate obligations. Failed returns
   and termination are outside the theorem. CPU workers and devices
   retain complete-state comparisons.

## Executable checks

[ImageWitness.lean](ImageWitness.lean) proves that the premises of `first_run`
about the image hold together for one image that the compiler made:
`Approved`, `Watching`, `Staging` and `Walks` (`image_premises`). The image
has two hosts, a WFQ port with PFC at each switch, a TCP Reno flow and a
RoCE flow with DCQCN. Where a premise names a function of the validator,
the proof runs the extracted function on the image. The test
[image_witness.rs](../../../tests/image_witness.rs) compiles the
configuration and compares the result with the term in
[SmallImage.lean](SmallImage.lean), field for field. The image has no
stage, so `Staging` holds there without a case. The witness does not cover
`Used`, `Driven`, `Startup`, the calls of the loop and `StorageOK`.
[SwiftImageWitness.lean](SwiftImageWitness.lean) proves the same for
`first_swift_run`, with `SwiftApproved`, for an image with one Swift pair
([SmallSwiftImage.lean](SmallSwiftImage.lean), the same test). Its ports are FIFO without
PFC, so the facts about PFC and weighted fair queues hold there without a
case.

[SwitchArmWitness.lean](SwitchArmWitness.lean) replays one completion of
a Scalar run through the model's body. Packet 0 completes while packet 10
waits, and the wake names packet 10. The executor test
`a_completion_wakes_for_the_next_packet` asserts the same numbers on the
run. Every outcome that the body admits is the observed one.
[HostCompleteWitness.lean](HostCompleteWitness.lean) does the same for two
completions of a host, of which the second finds nothing waiting and emits
no wake (`a_host_completion_wakes_with_the_completed_payload`). The files
repeat the numbers by hand.

The ignored `start_witness` test takes a checkpoint of a Full Scalar run
of `tcp_loss_k4.toml` at 1,300 ns, checks that a run from it which stops
before its first event returns the same role states, and passes its
packets, placements, queues and cursors to `tests/CheckStart.lean`. That
program runs the extracted `TransitionState::new` on them, applies
`new_starts` to the result, and compares the packet table with the one the
test derives. The generators, links and flows are left out.

[Witness.lean](Witness.lean) uses the executor's projected RoCE ACK
case. It instantiates a nonempty loop with list-backed container
contracts, the probe transition and a checked timeout emission. The
in-window deadline is removed and the replacement stays beyond stop.
The public result agrees with the actual model round. This projection
does not establish the general RoCE handler.

`./proofs/mutate-fel.sh scatter` reverses the scatter destination test.
`./proofs/mutate-dispatch.sh` excludes the exact stop timestamp and
checks that the freshly extracted guard fails its refinement theorem.
Two of its mutants change the constructors: one imports the TCP
segments that no wire carries, and one gives a CPU switch LP the state in
slot zero.
