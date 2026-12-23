# From the validator's checks to the premises about an image

`Accepted` ([Accepted.lean](Accepted.lean)) lists what `validate_passes`
([validate.rs](../../../executor/src/validate.rs)) checked of an image. `Accepted.premises`, `Accepted.watching` and `Accepted.walks`
prove from it the premises of `whole_run` about the image. `accepted_run`, `accepted_on_spec` and `accepted_swift_on_spec`
([Run.lean](Run.lean)) and `accepted_spraying_on_spec` ([SprayOnSpec.lean](SprayOnSpec.lean)) state the theorems about a run for an accepted image. `accepted_rounds_exist` says that a run of an accepted image can be
executed in rounds ([Dispatch](../Dispatch/ASSUMPTIONS.md)). The [threat model](../../THREAT_MODEL.md) applies.

## Witnesses

`image_accepted` in each of the 21 image files says that the validator's checks return `Ok` for one compiled image. The configurations
of 18 of them are in [tests/accept](../../../tests/accept): `Constant`, `Reno`, `Cubic`, `Dctcp`, `GoBackN`, `Selective`, `Hpcc`,
`Credits`, `PfcClasses`, `Spray`, `SprayTcp`, `SprayFeedback`, `Stages`, `StagesSelective`, `StagesSwift`, `StageSource`, `Notice`, `Compute`. [accept_images.rs](../../../tests/accept_images.rs) compiles them and
compares the result with `Images/<name>.lean`. `Main`, `Dcqcn` and `Swift` are the images of [Dispatch](../Dispatch/ASSUMPTIONS.md).
All images are in their first state. No configuration makes a token bucket source (`FlowGeneratorKind::Rate`).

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
  `forwardHops` ([PacketWalks.lean](../Dispatch/PacketWalks.lean)) what `for_each_forward_hop` lists. They are reviewed against the Rust.
- **The rows.** A field under "Rows" says that the check of one row returned `Ok` for each row. The loop and the lookup around it are not extracted.
- **Rows that state a fact and not a call.** `unreleased`, `issued`, `tokens`, `claims`, `separate`, `inputs`, `named`, `made`, `policy`, `either`,
  `apart`, `alone` and `transport`. `validate.rs` checks them, in its text or with a function that the field does not name. `moded` and `flag`
  are how the driver picks its flags.
- **`bound.paused`.** That each PFC threshold is in order. `pfc::monitor` checks it (`PfcControl.Validated.monitors_valid`); the field has the fact.
- **`bound.waits`.** That the sets of a host's link hold the queue pairs that wait. `expected_pause_parked` checks it, and is extracted only in part.
- **`bound.windows`.** That `validate_hpcc_generator` makes its two calls for each HPCC sender. Only the compiler guarantees that a sender with a closed
  window is `Blocked`: it starts each sender with an open window.
- **`recovery.cursors`.** That no repair cursor is behind a queued repair. Only the compiler guarantees it: it starts each pair without queued repairs.
- **`recovery.receivers`.** That each selective receiver has its sender. `validate_generators` refuses a receiver without one, and
  `selective::sender` calls the check in the field.
- **`recovery.waits`.** That the sets of a host's link hold the selective pairs that wait. It joins two checks: `expected_pause_parked` puts in a
  pair that the link stops, and `selective::schedule` refuses a waiting pair that nothing stops.
- **`vetted`.** That the four calls reach each Swift sender and each Swift receiver.
- **`constants` and `rates`.** That the calls reach each constant source without a stage, and each token bucket source. `constants.whole`
  also says that each data packet has the size of its source: the validator checks the packet that the source sends next, and
  the compiler makes no other.
- **`hpcc`.** The facts of `HpccChecked` about each receiver. `validate_receiver` bounds its bytes. Only the compiler guarantees that its count of packets
  and its notification mark fit: it starts each receiver at zero.
- **`numbered`.** The numbers of the initial packets. `positions` and `validate_payload_sequences` check them.
- **`stages`.** The facts of `Startable`. `validate_stage_dependencies`, `stages::locals`, `unreleased` and `validate_packets` check them in their text.
- **The order of a set.** That a `BTreeSet` of the image is in ascending order. It is a property of the type, and no check reads it.
- **`one`, `few`, `early`, `away`, `live`, `unfinished`.** Only the compiler guarantees them. An edited image can pass the validator and break them.
  For `early`: a sprayed flow without a sender can have one packet that waits at its source. The engine then draws a path from all paths, and the
  validator noted only the fixed route.
- **`unblocked`, a premise of `accepted_spraying_on_spec` and not a field.** That no value of a flow is blocked at the start, in the mode `Feedback`.
  Only the compiler guarantees it (`SprayFeedbackState::new`). The validator accepts a flow with blocked values (`blocked_accepted`), because
  a checkpoint of a run can have them.
- **`configured`.** That `validate_spray_image` calls `config_valid` with the configuration of the plan.
- **`bound.late`, and `asked` for a rate or DCQCN source that finished or stopped.** The same.
- **`Tables'`.** That the tables of the driver are those of the validator, and that `validate_channels` read the notes of `Accepted`.
- **`Driven` and `ops`.** That the driver runs `im.nodes` to `im.stop_time_ns` with the shipped handlers, and with the flags of `Accepted`.
- **`Starts`.** That `new(image)` returned the state `x`. `accepted_spraying_on_spec` takes the call itself (`made`).
- **`Startup` and `Containers`.** The contract of the event queue, and that it starts with the events of the image.
- **`StorageOK`.** The contract of the memory of each visit.
- **`calls`.** The driver returned without an error. Nothing is said of a run that returns one, or that does not end.
- **The image.** That the image that runs is the one that was validated: `run_scalar` does not validate, `compile_config_with_source` does.
- **The exporter.** That `tests/accept_images.rs` writes each field of an image as it is. It covers the witnesses only. For the three images of
  Dispatch its terms equal the ones of [image_witness.rs](../../../tests/image_witness.rs).
