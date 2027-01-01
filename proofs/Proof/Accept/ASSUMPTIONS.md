# From the validator's checks to the premises about an image

`Accepted` ([Validated.lean](Validated.lean)) lists what `validate_passes`
([validate.rs](../../../executor/src/validate.rs)) checked of an image. `Accepted.premises`, `Accepted.watching` and `Accepted.walks`
prove from it the premises of `whole_run` about the image. `accepted_run` ([Run.lean](Run.lean)), `accepted_on_spec`
and `accepted_swift_on_spec` ([RunOnSpec.lean](RunOnSpec.lean)) and `accepted_spraying_on_spec` ([SprayOnSpec.lean](SprayOnSpec.lean)) state the theorems about a run for an accepted image.
`accepted_hole_resent` and `accepted_swift_hole_resent` add one property of TCP in a run, about an acknowledgment that uncovers a hole
below the recovery point. A sender without SACK has this hole in the queue of its host after the step, as a segment sent again (RFC 6582). A sender with
SACK may have sent it again before. It has in the queue the segments that its scoreboard selects for this acknowledgment (RFC 6675), which need
not contain the hole ([HoleResent.lean](../Dispatch/OnSpec/HoleResent.lean)). These two theorems leave out a sender with BBR, which sends a lost segment
only when its pacing rate allows it. In `accepted_on_spec` and `accepted_swift_on_spec` the steps of such a sender are those of the extracted code of BBR.
For both, `accepted_bbr_on_spec` below says which step of the specification it is. The theorems say nothing about delivery: the network may drop a segment again. `accepted_rounds_exist` says that a run of an accepted image can be
executed in rounds ([Dispatch](../Dispatch/ASSUMPTIONS.md)). The [threat model](../../THREAT_MODEL.md) applies.

## Adaptive routing over a whole run

For an adaptive plan, `Accepted.planned` includes the successful return of `validate.adaptive.refusal`.
`Accepted.adaptive` combines this with the spray checks. The switch queues are enumerated by outgoing
link. `Homed` records the call of `check_switches`, and `Services` records `switch_service_events`.
For other plans these predicates reduce to the original checks. The exclusion of PFC in this mode is
proved once by `AdaptiveProof.Initial.Passed.no_pfc`. [AdaptivePorts.lean](AdaptivePorts.lean)
uses it in `Planned.uncontrolled`. Queue ownership and service are stated for individual ports.

In `accepted_on_spec` and `accepted_swift_on_spec`, `SwitchStep.ports` names the output port of an arrival by the result
of the extracted `adaptive_choice` (`RoutedAt`). The row compares admission, service under the port's discipline,
marks on the wire and the unchanged neighbouring ports with their specifications.
[`accepted_adaptive_on_spec`](RunAdaptive.lean) also relates the port and the new switch memory to
`AdaptiveSpec.Switch.step` by `Rule`. Its inputs include the measured queue loads just before admission,
counting the packet in service. No history is required for those conclusions or for the rank refinements
of newly sent packets. Only the refinement of a rank already in the image takes a premise about the past
(`History` in `accepted_adaptive_with_history`).

In `accepted_spraying_on_spec` every successful decode still has the path of the current rank.
Only equality to the path chosen for the whole trace has a condition inside that clause,
`plan.config.mode ≠ .Adaptive`. In the adaptive case `ChoiceOf.refined` records the switch
write and its previous rank. A reply begins at rank zero (`ChoiceOf.restart`).

## Falcon over a whole run

[`accepted_falcon_on_spec`](RunFalcon.lean) takes the same driver, startup and channel tables as the other
accepted run theorems. Choose a generator in a host by its slot and its Falcon handle (`FalconSource`).
`Unsent` says that the next new packet number of the sender in the image is zero. It need not have a
timer in the queue. For example, its stage may be waiting for release. The proof finds the receiver
at the target of the same flow. It constructs one history with the actions of both endpoints through
every frame, including the frames that change neither endpoint.

[`accepted_falcon_with_history`](RunFalcon.lean) is the continuation theorem. For a saved pair that has
already sent, its caller supplies the initial `(history r (z.pair k)).At before b` for that pair and that
cut. This relates the two rows to the specification, with the time of the last action, the occupancy
of the sending card, the receiver's clock and pending ACK, and the packets and reply rows still on
their way. The saved image does not record the elapsed execution. The checks of window shape and
occupancy alone cannot recover it. A sender can finish while its peer still owes an ACK.

The following checks concern *all* accepted images, including saved ones.

- [`FalconChecks`](Validated.lean) records the actual endpoint and packet checks of
  [the validator](../../../executor/src/validate/falcon.rs). The caller of the extracted functions
  supplies the handle and the counts from its traversals. [`FalconRows`](FalconRows.lean) checks the
  endpoint counts, the status before release, the timer token and the absence of a reply before the
  first frame. Generic Feedback cannot name a Falcon generator.
- The window scan covers the ring, its two bitmaps and its tree of departure times. The current
  fabric window is bounded by the configured maximum. A clamped timer may be later than the
  computed deadline only up to the first pending time. The card and ACK timers use different
  tokens. [`FalconBoot`](FalconBoot.lean) connects these checks to the run.
- The TCP attempt map checks and the control and selective reply lookups exclude a second use
  of a live packet number by another handler. The packet delay pass includes a receiver with a
  pending ACK even when the sender has finished and no data packet remains.
- The validator reads the bitmap tables in key order during the SACK pass. The extracted check
  supplies `Accepted.bitmap_order`. The order of the old SACK tables remains a property of the
  Rust map at the representation boundary.


## NSCC over a whole run

[`accepted_nscc_on_spec`](RunNscc.lean) uses the same `Execution` as `accepted_on_spec` and `accepted_swift_on_spec`, with
the tables and choice of handlers of `accepted_run`. Pick any NSCC generator in the table of a host (`NsccSource`). If
`packets_emitted` is zero, the checks imply an empty history. The pair can be active or waiting for a stage. The theorem
gives the two rows of that generator and one history through every frame, with its last cut. An ACK in a host queue keeps
the receiver's arrival time. At service the host writes the departure stamp. A trim keeps the words identifying the copy.

For an already active pair that has sent packets before a checkpoint, `accepted_nscc_with_history` takes
`(history run pair).At before h` at the cut (decision 3002). This includes `Known` and hence `Holds` for the active
sender, the time of its last step or end of service, the receiver count and the origins of all pending or queued copies.
The saved image lacks the sequence of earlier transmissions. The validator checks the rows and the time bound, but
cannot recover the history of which copies were sent.

## BBR over a whole run

[`accepted_bbr_on_spec`](RunBbr.lean) takes the same execution and tables as `accepted_run`. Choose a TCP sender that has a
row of BBR at its host (`BbrSource`). `Unsent` says that its next sequence number in the image is zero; the stage of the flow
may still wait. The theorem gives one history through every frame. Each ACK, timeout and departure event of the flow is the step
of the specification with this name, and the segments that leave are those of this step. Any other event leaves the flow alone or
starts it. At each cut the history says what the rows of the sender and of the receiver hold, which packets of the flow are on
their way, and which departure event is pending.

**What `over` means.** The history ends in the book `over`, and says nothing after that, only if a step reaches one of these
limits (`Leaves`): the time of the event is above `2^52` ns, 52 days; the delivery rate of an ACK is above `2^40` bytes per
second, 8.8 Tbit/s; the bound of the counters passes `2^57`; the window has `2^30` packets; or one packet needs more than 52 days
at the pacing rate. The bound of the counters grows by at most three windows and a few segments with each ACK. With a window of
1,000 packets of 1,000 octets, a flow reaches it after about 48 billion ACKs, or 48 TB. The Rust does not test these limits and
does not stop there. It goes on with the same 64-bit arithmetic, and the theorem makes no statement about the steps after that.
The run of [Bbr.toml](../../../tests/accept/Bbr.toml) below does not reach them: its last book is `running`.

**A saved flow that has already sent.** `accepted_bbr_with_history` takes `(history r (e.flow row)).At before b` for this flow and this
cut (decision 3002). The image does not record how its state came about. The validator checks the rows, the departure event and
the token, and cannot recover the elapsed execution.

`BbrRows` ([BbrRows.lean](BbrRows.lean)) has the calls of the validator for BBR. Three of its facts are comparisons that stand only in
the text of the validator, so they are reviewed and not proved.

- `BbrRow.apart`: `validate_generators` refuses a blocked sender if the packet of its resend timer is a token of departure events
  (the match on `active_packet`).
- `BbrRows.silent`: before the first segment of a flow, `sack::validate` finds the two rows of the flow at its target, gives them
  to `bbr::unsent`, and tells it whether the image has an ACK of the flow (`bbr::answers`).
- `BbrRows.entering`: `validate_generators` refuses a sender with `Scheduled` as its status if the image does not have exactly one
  arrival event for its packet (`matching_events != 1`).

## Witnesses

The checks return `Ok` for 30 compiled images. The witnesses are `image_accepted` and, for the short SACK case,
`SackShort.accepts` with the exact validator notes. The 26 configurations in [tests/accept](../../../tests/accept)
are `Adaptive`, `SackShort`, `Constant`, `Reno`, `Cubic`, `Dctcp`, `GoBackN`, `Selective`, `Nscc`, `Falcon`, `Bbr`, `Hpcc`,
`Credits`, `PfcClasses`, `Spray`, `SprayTcp`, `SprayFeedback`, `Stages`, `StagesSelective`, `StagesSwift`, `StageSource`, `Notice`, `Compute`,
`Departure`, `PlbRail`, `CtsSend`. `Trim` is `configs/roce/trim.toml` and `Sack` is `configs/tcp_sack.toml`. [accept_images.rs](../../../tests/accept_images.rs) compiles them and
compares the result with `Images/<name>.lean`. `Main` and `Swift` are the images of [Dispatch](../Dispatch/ASSUMPTIONS.md).
All images are in their first state. In runs of `Trim`, `Departure`, `Sack`, `PlbRail`, `CtsSend` and `Bbr`, a test in `accept_images.rs` finds
a cut packet, a mark at departure, an acknowledgment with SACK blocks, a round of PLB, a clear-to-send grant that
leaves only after the chunk before it has arrived, and the paced segments, blocks and repair described below.

In [Adaptive.toml](../../../tests/accept/Adaptive.toml) the source sends two TCP segments to the same leaf.
[The serial trace](../Round/Adaptive/Spec.lean) gives the calls and the ten frames of `accepted_run`.
It applies both forms of the adaptive theorem to these frames. The initial rank table is empty. The
first leaf has three queues. It sends payload 0 to spine 5 and payload 6 to spine 4, with 1,000 bytes
still in service on the first uplink when it makes the second choice.
[The result proof](../Round/Adaptive/Same.lean) applies `same_result` to this run.

The [short SACK case](SackShort.lean) has a fresh scoreboard at the source and two option tables on
the return path. The [multicore witness](../Round/SackShort/Rounds.lean) runs to the stop at 499 ns,
before the first segment reaches the switch. The longer `Sack` case tests actual ACK blocks.

In [Falcon.toml](../../../tests/accept/Falcon.toml) the first ACK arrives at 5,176 ns. A second source sends a competing
frame. It fills a one-slot queue before packet 1 arrives. [FalconLoss](FalconLoss.lean) checks the drop at that
switch. Packet 2 reaches host 2 and the extended ACK carries a bitmap with bit 1 set. The sender receives it
at 11,512 ns and sends packet 1 again. The cumulative ACK advances the base to 3 at 16,688 ns.
[The replay](FalconTrace.lean) supplies the 92 driver calls, proves the event list empty there and applies
`accepted_falcon_on_spec` through [FalconRun](FalconRun.lean).

In [Bbr.toml](../../../tests/accept/Bbr.toml) flow 1 has a sender with BBR and SACK, and 4,000 octets to send. A frame of flow 0 fills the
one place of a port just before the first segment arrives, and the segment is lost at 2,200 ns. The next three segments leave at 36,102,
72,203 and 72,383 ns, at the departure events of the flow. Each of them arrives and is reported in a block of SACK. At 78,211 ns the third
report withdraws the resend timer, and the lost segment leaves again. The last ACK arrives at 83,171 ns.
[The replay](BbrTrace.lean) supplies the 119 driver calls and proves that no event is left. [`bbr_trace`](BbrCauses.lean) applies
`accepted_bbr_on_spec` to it through [BbrRun](BbrRun.lean). It also gives the last book: the flow is `running`, all octets are
acknowledged, and nothing is in flight. [BbrBooks](BbrBooks.lean) computes this book from the causes of the calls with the functions
of the specification.

In [Nscc.toml](../../../tests/accept/Nscc.toml) a plain selective sender and an NSCC sender compete for a port with room for
one full packet. Both send to host 2. [NsccChecks](NsccChecks.lean) runs the extracted sender validator with the controller
and byte count for flow 1. [NsccDelays](NsccDelays.lean) includes the shorter delays of a trimmed packet. The Scalar test
`nscc_repairs_a_trim_and_hears_both_replies` follows the PSN in a trim NACK through the retransmission, its delivery and the
return of the corresponding stamped NSCC ACK. The sender gets both ACKs before the stop at 10,000 ns.

In Lean, [`Nscc.on_spec`](NsccRun.lean) applies `accepted_nscc_on_spec` to this image at any horizon. The short
`nscc_run` checks both pacing timers and both starts of service before 1 ns. [`nscc_trace`](NsccTrace.lean) checks
**all 98 events through the image stop at 10,000 ns**. The horizon is exclusive, so it is set to 10,001 ns.
The driver uses the two-list queue of the other run witnesses and the extracted loop to retire superseded timers.

| Time (ns) | Event checked in Lean |
| ---: | --- |
| 0 | [Host 1 starts its first 4,000-byte packet](NsccRun.lean). |
| 1,640 | [The bottleneck trims it and puts it in the high queue](NsccTrim.lean). |
| 2,652 | [Host 2 gets the short packet and queues a NACK for PSN zero](NsccNack.lean). |
| 3,606 | [The ACK for the second packet leaves with expected ordinal 0 and bitmap 2](NsccAck.lean). |
| 4,676 | [The NACK reaches host 1. It retires the old timeout and sends PSN zero again](NsccResend.lean). |
| 5,630 | [Host 1 receives the first NSCC ACK](NsccHeard.lean). |
| 7,956 | [Host 2 gets the repair and sends its stamped cumulative ACK](NsccRepair.lean). |
| 9,980 | [The final ACK reaches host 1. Its recovery frontier is 2 and the peer has counted 8,000 bytes](NsccFinish.lean). |

`Nscc.empty` checks that the final queue has no next event. The delivery and timing claims here are for this image.
The general theorem covers every step of an execution, including executions with loss.

`reno_run` ([RenoRun.lean](RenoRun.lean)) is a run that meets all premises of `accepted_run` and `accepted_on_spec`: the extracted driver
takes the two steps of the image `Reno` before 500 ns, a TCP timer that admits two segments and the start of the first transmission. Its event
queue is two sorted lists that meet the contract of the queue, and not the queue of the engine. `hpcc_run` ([HpccRun.lean](HpccRun.lean)) is the
same for the image `Hpcc`, in a run with HPCC: a tick of the HPCC sender, which sends the first packet, and the start of its transmission.
`swift_run` ([StagesSwiftRun.lean](StagesSwiftRun.lean)) is such a run for `accepted_run` and `accepted_swift_on_spec`, with the same kind of queue. It has the two
steps of the image `StagesSwift` before 500 ns: the tick of the Swift sender, at a host that also has stages, and the start of its first
transmission. No step of it starts or ends a stage.

`reno_rounds` ([RenoWhole.lean](RenoWhole.lean)) is a run that meets all premises of `accepted_rounds_exist`. The other runs end before the stop
of their image, and that theorem needs a run to the stop. Its image is `Reno` with the stop at 499 ns ([RenoShort.lean](Images/RenoShort.lean)), written by hand, and
its two steps are those of `reno_run`. Both steps are at one LP, so no event goes to another LP in its rounds.

`TrimChecks`, `DepartureChecks`, `SackChecks`, `PlbChecks` and `CtsChecks` run the checks of trimming, marking at departure, SACK, PLB and
clear-to-send on five compiled images: `configs/roce/trim.toml`, [Departure.toml](../../../tests/accept/Departure.toml), `configs/tcp_sack.toml`,
`configs/roce/plb.toml` and `configs/collective_rendezvous.toml`. The last two are larger than `PlbRail` and `CtsSend`, and they do not have `image_accepted`.

## Outside of `Accepted`

One line for each fact that a theorem here takes and that no extracted function returned.

- **The calls.** That `validate_passes` makes the calls of `Accepted`, for this image, and stops at the first error. `validate.rs` is not extracted.
- **The closures.** [Readers.lean](Readers.lean) and [Notes.lean](Notes.lean) say what a closure of `validate.rs` reads and writes, and
  `routeHops` ([PacketWalks.lean](../Dispatch/PacketWalks.lean)) what `route_hops` lists for either direction. They are reviewed against the Rust.
- **`trimmed`.** That `validate_owned_service_state` calls `trim_config` and `departure` once, `trim::allow` once through `trim::check`, and `trim::alike` for each port, that
  `validate_payload_egress` calls `trim::held` for each packet at an LP, that `validate_events` calls `trim::arrives` for each arrival over a link, and that
  `validate_roce_packets` calls `selective::packet` for each cut packet of a selective pair, with the trim size. No image here has a cut packet at the start,
  so these images say nothing about the last three.
- **`arrivals.queued`.** That `trim::check_port` calls `trim::high` for each port that trims, with a closure that finds a packet by its id.
- **`sacked`.** That `sack::validate` calls `gather` and `settle` once, `sack::sender` for each scoreboard with its sender, and `sack::receiver` for each row
  of a receiver with the size of its flow, and that it refuses SACK beside credits. That `gather` starts
  with no switch to expect if no host has SACK or a Falcon table (`scan`). Both kinds of reply can need a table on the reverse path. A run without the
  fourth flag has no host with a SACK or Falcon table (`PortRows.plain`) and no switch port with a SACK table
  (`Accepted.untuned_sacks`). That `validate_generators` calls `senders::ascends` for each TCP
  receiver (`ordered`). That a table of scoreboards or of ranges has each flow once is a property of a `BTreeMap`.
  [The proof about the rows](SackOptions.lean) leaves the `ack`, `extended` and `data` closures abstract.
- **`bbrs`.** That `validate_generators` calls `bbr::sender` for each row of BBR, with the TCP sender and the scoreboard of the same flow at
  the same host, and that `bbr::sender` makes the calls of `BbrRow`, with the packet of the image that has the number of its token, and with the times of its pending departure events, at most two. That
  `validate_packets_and_derive_delays` refuses a token of departure events without a sender. That a table has each flow once is a
  property of a `BTreeMap`. The three comparisons above stand in the text only.
- **`labelled`.** That `validate_spray_image` calls `spray::labelled_row` for each row of PLB, with the bounds of the
  Swift or Falcon sender of its flow. For Falcon the handle supplies the byte count and MTU, and the sender's
  control row supplies the maximum window.
- **Clear-to-send.** `Accepted` has no premise of its own for it. A grant, its data and the copy of a chunk are stages with predecessors, and `shaped`,
  `depending` and `unstarted` are about them. The check of the slots, `rendezvous::window`, runs on the image of `CtsChecks` only.
- **`packets`.** That `validate_packets_and_derive_delays` runs three loops over one set of notes: `packets::check`, then `packets::senders`, and, if a port trims,
  `packets::shortened` once with the trim size.
- **The sizes of a queue pair.** That `qp::state` or `selective::state`, which `validate_generators` calls for each RoCE sender, calls `qp::pacing`, and that `validate_roce_packets` calls `qp::packet` or
  `selective::packet` for each packet of a RoCE pair ([AttemptRows.lean](AttemptRows.lean)).
- **The stop time.** The outer validator rejects a stop at the largest 64-bit time. Each compiled image proves `finite` directly.
- **The return route.** For every flow that uses paths, the validator passes both routes to `seated`.
  Its two calls of `rank_zero` check the length and every link against `decode_path_links`, exchanging the host
  slots for `reverse_route`. [`SprayRows.back`](SprayRows.lean) derives the return equality from this check.
  The concrete images run `seated` in `SprayRows.seats`.
- **The rows.** A field under "Rows" says that the check of one row returned `Ok` for each row. The loop and the lookup around it are not extracted.
- **`unstarted` and `attempted`.** That `validate_generators` calls `tcp::unreleased` for each TCP sender whose stage has not started, `senders::scheduled`
  for each one that has its next packet, and `tcp::attempts` for each other one that waits, with the number of LPs and the counter of the host.
  The image `CtsSend` has TCP senders whose stage has not started. No image here has another TCP sender that waits at the start, so these images say
  nothing about `tcp::attempts`.
- **`kept`.** That `validate_generators` calls `GeneratorTransport::serves` with the sender of the flow of each selective sender record, and refuses a record without a sender.
- **`recorded`, `plain` and `replied`.** That `validate_generators` calls `selective::records` for each host with selective state and refuses a
  Go-back-N receiver for which `selective::recorded` returns `true`, and that `validate_roce_packets` checks each Go-back-N reply with `qp::packet` or
  `selective::packet`. The closure of `qp::packet` reads a receiver of the flow. No image here has such a reply at the start, so these images
  say nothing about `replied`.
- **`alone`, `planned` and `paused`.** That `validate_hpcc_state` calls `hpcc::alone`, `validate_spray_image` calls `spray::plan` for the plan of
  the image, and `validate_credit` calls `image_has_credit` and then `credit::pausing` for each switch.
- **`driven`.** That `run_scalar_event_loop` calls `scalar::handlers` and `scalar::port_options` for its image and takes the four flags of `flagsOf`. The fourth
  is on for an image with trimming, marks at departure, SACK or Falcon reply tables, or PLB. The multicore driver chooses this same flag
  from the shared image before dispatching any events.
- **`metered`.** That `validate_pfc` calls `pfc::monitor` for each monitor of a port, with the packets that wait there and the link that the
  monitor controls.
- **`bound.aimed`.** That `validate_generators` compares the target of the flow with the host for each TCP receiver of a host. The loop goes over
  `&TcpReceivers`, which gives the rows with SACK as well.
- **`bound.windows`.** That `validate_hpcc_generator` makes its two calls for each HPCC sender. The second one also refuses a sender with a
  closed window that is not `Blocked`.
- **`controllers` and `acknowledgments`.** [NsccRows.lean](NsccRows.lean) spells out the lookups in `validate_roce_generator`
  and `validate_roce_packets`. The former uses the source's recovery row and controller, the target's receiver and byte count,
  the smaller of the two host link rates, the gate of the selected stage, and the image stop. `Inventory` names the token,
  first time, reverse-route test and results of the tick and timeout lookups. The extracted `selective::validate_sender`
  checks these together. The packet loop uses the same recovery and receiver rows. For a saved NSCC ACK it also supplies
  the byte count and the test of whether the header is still queued at its source. The proof of `no_copy` needs only
  the shared sender high ordinal and the tag. `Hears.location` identifies the checked receiver's host and index.
- **`carded`.** That `validate_card` calls `card::waiting` for the senders of each host, with their stages and the host's selective records,
  gives the result to `card::agrees` with the sets of the card, and calls `card::round` for the card. That it refuses a host without a card if one of its
  senders takes part in the round (`card::takes_part`). That `validate_generators` calls for each queue pair the check of its tick and its status:
  `qp::schedule`, `card::status` or `swift::validate_sender_timers`, with what the shipped `need` returns for the pair. That the sets hold exactly
  the pairs that wait for the card is proved from these results (`Carded.attended`). `selective_need` shows that
  the card asks `nscc::need` exactly when the flow has a controller. Other selective flows use `roce_selective::need`.
- **`vetted`.** That the check reaches each Swift receiver, with the sender of its flow, and that the packet given to it is the packet of the
  image with the number of its drain timer.
- **`constants`.** That the calls reach each constant source without a stage. `constants.whole`
  also says that `full_packet` accepted each packet of such a source.
- **`hpcc`.** That `validate_hpcc_state` calls `wrong_receiver` for each host with Go-back-N receivers. It checks the bytes, the count of packets and the
  notification mark of each receiver, also of one that no HPCC sender has.
- **`numbered`.** That `validate_payload_sequences` calls `reserve::owner` and `reserve::issued` for each packet of the image.
- **`shaped` and `depending`.** That `validate_stage_tables` calls `canonical_stages` for each host, and that `validate_stage_dependencies` calls for each
  stage `stages::join` for a list of predecessors, with the result of `is_sorted_by`, and `stages::locals` with what `localRead` reads of each local
  one. No image here has a stage with two or more predecessors on one
  side, so these images say nothing about `stages::join`.
- **`rested` and `awake`.** That the check of each queue pair whose stage has not started calls `unreleased`, with the selective record of its flow
  if the host has one, and that `validate_packets_and_derive_delays` calls `senders::awake` for each data packet, also a cut one, and each feedback packet with the sender of its flow and its stage.
- **`timed`.** That `validate_compute_stage` and `validate_notify_timer` check the packet of each scheduled timer, and give `senders::ticks_once` the
  number of its events at the host and time of the timer.
- **`ticked`.** That `validate_events` calls `senders::tick` for the packet of each pending pacing timer, and `senders::ticks_at` with the flow of
  that packet and the host of the event.
- **`asked`.** That `validate_generators` makes the calls of `Questioned` for each sender: for a TCP sender from `tcp::positive_sizes` to `tcp::armed`,
  for a RoCE sender `qp::state`, or `selective::state` and `selective::timeout` with the record of its flow, for an HPCC sender
  `validate_generator_state`, and for a Swift sender `validate_sender_config` and `validate_sender_state`. For ordinary pairs `senders_of` proves
  the initial specification state using these calls, `bound`, `carded` and `rested`. For NSCC it identifies the two rows.
  `Accepted.nscc_rows` proves the initial specification state for unsent pairs using `controllers` too.
- **`typed`, `streamed` and `swifts`.** That `validate_generators` calls `senders::carries` for each packet other than a timer token, with the
  transport that `GeneratorTransport::of` gives to the sender of its flow, `tcp::sequences` for each TCP sender, with an iterator over the packets
  of its flow, and that `validate_roce_packets` calls `swift::validate_packet` for each packet of Swift and refuses one whose flow has no sender.
- **`arrivals`.** That `validate_payload_egress` calls `placement::leaving` for each packet at an LP, and that `validate_events` calls `senders::input` for
  each `PacketArrival`, `senders::notice` for each stage notice, `placement::onward` for each other arrival over a link, and `senders::served` for each
  completion. The path in these calls is the route or the stored path of the packet (`Way`).
- **`arrivals.local'` and `arrivals.crossed`.** That `validate_events` compares the origin and the target of each event other than an arrival over a link, and that it
  calls `routed_arrival_link` for each other arrival of a packet with a route. That function calls `placement::leaving` with the origin and `route::direct_target` with the
  hop that it found. No image here has an arrival over a link at the start, so these images say nothing about `arrivals.crossed`.
- **`arrivals.framing` and `arrivals.lone`.** That `validate_events` calls `control::record` or `credit::returned` for each arrival of a control frame, with a
  table in which each monitor has the source of its controlled link as the target of its lane (`validate_pfc`, `validate_credit`), and that both
  functions refuse a frame whose arrivals `Origin::unique` does not count as one. No image here has a control frame at the start, so these images say
  nothing about the three functions.
- **`durations`.** That `validate_compute_stage` calls `senders::compute_timer` for each compute stage, that `validate_notify_timer` calls
  `senders::notice_timer` for each stage notify, and that `validate_generators` accepts a stage notice only if `senders::notified` returned `true` for the
  sender of its flow. The latency in the second call comes from `FlowIndex::notify_lane`. That map holds the latencies of channels for which
  `channel::direct` returned `true`, under the two hosts that each joins.
- **`clocked`.** That `validate_scheduler_state` makes its calls for each WFQ port: `wfq::classes`, `wfq::defined` for the clock and for each tag,
  `wfq::tagged` and `wfq::count` for the packets that wait and the one in service, `wfq::agrees` for the counts, `wfq::follows` for each two
  neighbours of the queue, and `wfq::overtaken` with the result of `spray::earliest` for the events of the image.
- **`sprayed`.** That `validate_fabric_links` calls `switch_link` for each entry of the link tables with the two switches that its index names, and
  `host_links` for each host, each with its number in the table. That `validate_spray_image` calls `validate_flow_spray_state` for each flow, with the flag "Go-back-N" for the pairs of
  `GoBackN`, and `seated` for each sprayed flow. That `validate_live_packet_choices` calls `choice` for each packet that waits, is in service or is on a
  link (`Underway`), and refuses a stored choice for which no such call returned `true`. That the wiring, the slots and the stored paths are right is
  proved from these results (`Sprayed.sprayable`).
- **`tables`.** That `validate_hpcc_state` calls `live_int_is_sorted` and `live_int_is` for the telemetry of each host and each port, with a list of
  the HPCC packets that are there, each once.
- **`heard`, `received`, `hears` and `answered`.** That `validate_generators` calls `senders::ascends` and `senders::hears` for each receiver of the
  Go-back-N, selective and Swift tables, with the flow of the receiver before it, and `GeneratorTransport::serves` for each receiver and the sender
  of its flow. Also that this pair passes its check: `qp::receiver` or `hpcc::validate_receiver`, `selective::receiver`, `tcp::acked_by`,
  and `swift::validate_receiver_state` for each Swift sender and the receiver of its flow. That a flow
  has one receiver, and that `packets::reply` counts with its size, is proved from these results (`answered_of`).
- **The order of a set.** That a `BTreeSet` of the image is in ascending order. It is a property of the type, and no check reads it.
- **`sprayed.flows`.** That `validate_spray_image` calls `earliest` for the events of the image and gives its result to the check of each flow. So a value can be
  blocked at the start, as in a checkpoint, but not for longer than the hold time after the earliest event (`blocked_accepted`).
- **`Tables'`.** That the tables of the driver are those of the validator, and that `validate_channels` read the notes of `Accepted`.
- **`Driven` and `ops`.** That the driver runs `im.nodes` to `im.stop_time_ns` with the shipped handlers, and with the flags of `Accepted`.
- **`Starts`.** That `new(image)` returned the state `x`. `accepted_spraying_on_spec` takes the call itself (`made`).
- **`Startup` and `Containers`.** The contract of the event queue, and that it starts with the events of the image.
- **`StorageOK`.** The contract of the memory of each visit.
- **`calls`.** The driver returned without an error. Nothing is said of a run that returns one, or that does not end.
- **The image.** That the image that runs is the one that was validated: `run_scalar` does not validate, `compile_config_with_source` does.
- **The exporter.** That `tests/accept_images.rs` writes each field of an image as it is. It covers the witnesses only. For the two images of
  Dispatch its terms equal the ones of [image_witness.rs](../../../tests/image_witness.rs).
