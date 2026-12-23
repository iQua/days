# From the validator's checks to the premises about an image

`Accepted` ([Accepted.lean](Accepted.lean)) lists what `validate_passes`
([validate.rs](../../../executor/src/validate.rs)) checked of an image. `Accepted.premises`, `Accepted.watching` and `Accepted.walks`
prove from it the premises of `whole_run` about the image (for a sprayed image without its paths, see `sprayed` below), and `accepted_run` and `accepted_on_spec` ([Run.lean](Run.lean)) state the
two theorems about a run for an accepted image. The [threat model](../../THREAT_MODEL.md) applies.

## Witnesses

`image_accepted` in each of the 16 image files says that the validator's checks return `Ok` for one compiled image. The configurations
of 13 of them are in [tests/accept](../../../tests/accept): `Constant`, `Reno`, `Cubic`, `Dctcp`, `GoBackN`, `Selective`, `Hpcc`,
`Credits`, `PfcClasses`, `Spray`, `Stages`, `Notice`, `Compute`. [accept_images.rs](../../../tests/accept_images.rs) compiles them and
compares the result with `Images/<name>.lean`. `Main`, `Dcqcn` and `Swift` are the images of [Dispatch](../Dispatch/ASSUMPTIONS.md).
All images are in their first state. No configuration makes a token bucket source (`FlowGeneratorKind::Rate`).

## Outside of `Accepted`

One line for each fact that a theorem here takes and that no extracted function returned.

- **The calls.** That `validate_passes` makes the calls of `Accepted`, for this image, and stops at the first error. `validate.rs` is not extracted.
- **The closures.** [Readers.lean](Readers.lean) and [Notes.lean](Notes.lean) say what a closure of `validate.rs` reads and writes. They are reviewed against the Rust.
- **The rows.** A field under "Rows" says that the check of one row returned `Ok` for each row. The loop and the lookup around it are not extracted.
- **Rows that state a fact and not a call.** `unreleased`, `issued`, `tokens`, `claims`, `separate`, `inputs`, `named`, `made`, `policy`, `either`,
  `apart`, `alone` and `transport`. `validate.rs` checks them, in its text or with a function that the field does not name. `moded` and `flag`
  are how the driver picks its flags.
- **`bound.paused`.** That each PFC threshold is in order. `pfc::monitor` checks it (`PfcControl.Validated.monitors_valid`); the field has the fact.
- **`bound.waits`.** That the sets of a host's link hold the queue pairs that wait. `expected_pause_parked` checks it, and is extracted only in part.
- **`recovery`.** The field has facts for three checks: that no repair cursor is behind a queued repair (only the compiler guarantees it), that
  each receiver with selective records passed `selective::receiver`, and that the sets of a host's link hold the selective pairs that wait.
- **The order of a set.** That a `BTreeSet` of the image is in ascending order. It is a property of the type, and no check reads it.
- **`one`, `few`, `away`, `live`, `unfinished`.** Only the compiler guarantees them. An edited image can pass the validator and break them.
- **`bound.late`, and `asked` for a rate or DCQCN source that finished or stopped.** The same.
- **`sprayed` of `accepted_run`.** For an image with a spray plan, that the notes have each hop of each path (`Walks`), and that the list of the hops
  fits into memory. `Spray.lean` proves it for its image.
- **`Tables'`.** That the tables of the driver are those of the validator, and that `validate_channels` read the notes of `Accepted`.
- **`Driven` and `ops`.** That the driver runs `im.nodes` to `im.stop_time_ns` with the shipped handlers, and with the flags of `Accepted`.
- **`Starts`.** That `new(image)` returned the state `x`.
- **`Startup` and `Containers`.** The contract of the event queue, and that it starts with the events of the image.
- **`StorageOK`.** The contract of the memory of each visit.
- **`calls`.** The driver returned without an error. Nothing is said of a run that returns one, or that does not end.
- **The image.** That the image that runs is the one that was validated: `run_scalar` does not validate, `compile_config_with_source` does.
- **The exporter.** That `tests/accept_images.rs` writes each field of an image as it is. It covers the witnesses only. For the three images of
  Dispatch its terms equal the ones of [image_witness.rs](../../../tests/image_witness.rs).
