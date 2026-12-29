# From the validator's checks to the premises about an image

`Accepted` ([Accepted.lean](Accepted.lean)) lists what `validate_passes`
([validate.rs](../../../executor/src/validate.rs)) checked of an image. `Accepted.premises`, `Accepted.watching` and `Accepted.walks`
prove from it the premises of `whole_run` about the image. `accepted_run` ([Run.lean](Run.lean)), `accepted_on_spec`
and `accepted_swift_on_spec` ([RunOnSpec.lean](RunOnSpec.lean)) and `accepted_spraying_on_spec` ([SprayOnSpec.lean](SprayOnSpec.lean)) state the theorems about a run for an accepted image.
`accepted_hole_resent` and `accepted_swift_hole_resent` add one property of TCP in a run: below the recovery point each hole that an
acknowledgment uncovers is in the queue of the host after the step of this acknowledgment, as a segment sent again
([HoleResent.lean](../Dispatch/OnSpec/HoleResent.lean)). They say nothing about its delivery: the network may drop it again. `accepted_rounds_exist` says that a run of an accepted image can be
executed in rounds ([Dispatch](../Dispatch/ASSUMPTIONS.md)). The [threat model](../../THREAT_MODEL.md) applies.

## Witnesses

`image_accepted` in each of the 20 image files says that the validator's checks return `Ok` for one compiled image. The configurations
of 18 of them are in [tests/accept](../../../tests/accept): `Constant`, `Reno`, `Cubic`, `Dctcp`, `GoBackN`, `Selective`, `Hpcc`,
`Credits`, `PfcClasses`, `Spray`, `SprayTcp`, `SprayFeedback`, `Stages`, `StagesSelective`, `StagesSwift`, `StageSource`, `Notice`, `Compute`. [accept_images.rs](../../../tests/accept_images.rs) compiles them and
compares the result with `Images/<name>.lean`. `Main` and `Swift` are the images of [Dispatch](../Dispatch/ASSUMPTIONS.md).
All images are in their first state.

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

## Outside of `Accepted`

One line for each fact that a theorem here takes and that no extracted function returned.

- **The calls.** That `validate_passes` makes the calls of `Accepted`, for this image, and stops at the first error. `validate.rs` is not extracted.
- **The closures.** [Readers.lean](Readers.lean) and [Notes.lean](Notes.lean) say what a closure of `validate.rs` reads and writes, and
  `routeHops` ([PacketWalks.lean](../Dispatch/PacketWalks.lean)) what `route_hops` lists for either direction. They are reviewed against the Rust.
- **The stop time.** The outer validator rejects a stop at the largest 64-bit time. Each compiled image proves `finite` directly.
- **The return route.** `build_spray_image` sets both fixed routes to rank zero. The validator's `seated` checks the forward one.
  The return equality is a separate lowering premise (`SprayRows.back`). The concrete images discharge it by running
  `decode_path_links` with the two host slots exchanged and comparing the result with `reverse_route`.
- **The rows.** A field under "Rows" says that the check of one row returned `Ok` for each row. The loop and the lookup around it are not extracted.
- **`unstarted` and `attempted`.** That `validate_generators` calls `tcp::unreleased` for each TCP sender whose stage has not started, `senders::scheduled`
  for each one that has its next packet, and `tcp::attempts` for each other one that waits, with the number of LPs and the counter of the host.
  No image here has a TCP sender with a stage, or one that waits at the start, so these images say nothing about `tcp::unreleased` and `tcp::attempts`.
- **`recorded`, `plain` and `replied`.** That `validate_generators` calls `selective::records` for each host with selective state and refuses a
  Go-back-N receiver for which `selective::recorded` returns `true`, and that `validate_roce_packets` checks each Go-back-N reply with `qp::packet` or
  `selective::packet`. The closure of `qp::packet` reads a receiver of the flow. No image here has such a reply at the start, so these images
  say nothing about `replied`.
- **`alone`, `planned` and `paused`.** That `validate_hpcc_state` calls `hpcc::alone`, `validate_spray_image` calls `spray::plan` for the plan of
  the image, and `validate_credit` calls `image_has_credit` and then `credit::pausing` for each switch.
- **`driven`.** That `run_scalar_event_loop` calls `scalar::handlers` for its image and takes the flags of `flagsOf`. This is the driver of the
  Scalar engine. The drivers of the other engines choose their handlers in their own text.
- **`metered`.** That `validate_pfc` calls `pfc::monitor` for each monitor of a port, with the packets that wait there and the link that the
  monitor controls.
- **`bound.windows`.** That `validate_hpcc_generator` makes its two calls for each HPCC sender. The second one also refuses a sender with a
  closed window that is not `Blocked`.
- **`carded`.** That `validate_card` calls `card::waiting` for the senders of each host, with their stages and the host's selective records,
  gives the result to `card::agrees` with the sets of the card, and calls `card::round` for the card. That it refuses a host without a card if one of its
  senders takes part in the round (`card::takes_part`). That `validate_generators` calls for each queue pair the check of its tick and its status:
  `qp::schedule`, `card::status` or `swift::validate_sender_timers`, with what the shipped `need` returns for the pair. That the sets hold exactly
  the pairs that wait for the card is proved from these results (`Carded.attended`).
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
  if the host has one, and that `validate_packets` calls `senders::awake` for each data or feedback packet with the sender of its flow and its stage.
- **`timed`.** That `validate_compute_stage` and `validate_notify_timer` check the packet of each scheduled timer, and give `senders::ticks_once` the
  number of its events at the host and time of the timer.
- **`ticked`.** That `validate_events` calls `senders::tick` for the packet of each pending pacing timer, and `senders::ticks_at` with the flow of
  that packet and the host of the event.
- **`asked`.** That `validate_generators` makes the calls of `Questioned` for each sender: for a TCP sender from `tcp::positive_sizes` to `tcp::armed`,
  for a RoCE sender `qp::state`, or `selective::state` and `selective::timeout` with the record of its flow, for an HPCC sender
  `validate_generator_state`, and for a Swift sender `validate_sender_config` and `validate_sender_state`. That each queue pair starts in a state of its
  specification is proved from these calls, `bound`, `carded` and `rested` (`senders_of`).
- **`typed`, `streamed` and `swifts`.** That `validate_generators` calls `senders::carries` for each packet other than a timer token, with the
  transport that `GeneratorTransport::of` gives to the sender of its flow, `tcp::sequences` for each TCP sender, with an iterator over the packets
  of its flow, and that `validate_roce_packets` calls `swift::validate_packet` for each packet of Swift and refuses one whose flow has no sender.
- **`arrivals`.** That `validate_payload_egress` calls `placement::leaving` for each packet at an LP, and that `validate_events` calls `senders::input` for
  each `PacketArrival`, `senders::notice` for each stage notice, `placement::onward` for each other arrival over a link, and `senders::served` for each
  completion. The path in these calls is the route or the stored path of the packet (`Way`).
- **`arrivals.framing` and `arrivals.lone`.** That `validate_events` calls `control::record` or `credit::returned` for each arrival of a control frame, with a
  table in which each monitor has the source of its controlled link as the target of its lane (`validate_pfc`, `validate_credit`), and that both
  functions refuse a frame whose arrivals `Origin::unique` does not count as one. No image here has a control frame at the start, so these images say
  nothing about the three functions.
- **`durations`.** That `validate_compute_stage` calls `senders::compute_timer` for each compute stage, that `validate_notify_timer` calls
  `senders::notice_timer` for each stage notify, and that `validate_generators` accepts a stage notice only if `senders::notified` returned `true` for the
  sender of its flow. The latency in the second call comes from `FlowIndex::notify_lane`. That map holds the latencies of channels for which
  `channel::direct` returned `true`, under the two hosts that each joins.
- **`paced`.** That `validate_scheduler_state` makes its calls for each WFQ port: `wfq::classes`, `wfq::defined` for the clock and for each tag,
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
