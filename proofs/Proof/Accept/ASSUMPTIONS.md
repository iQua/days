# From the validator's checks to the premises about an image

`Accepted` ([Accepted.lean](Accepted.lean)) lists what `validate_passes`
([validate.rs](../../../executor/src/validate.rs)) checked of an image. `Accepted.premises`, `Accepted.watching` and `Accepted.walks`
prove from it all premises of `whole_run` about the image, and `accepted_run` and `accepted_on_spec` ([Run.lean](Run.lean)) state the
two theorems about a run for an accepted image. The [threat model](../../THREAT_MODEL.md) applies.

## Witnesses

`image_accepted` in each of the 15 image files says that the validator's checks return `Ok` for one compiled image: `Constant`, `Reno`,
`Cubic`, `Dctcp`, `GoBackN`, `Selective`, `Hpcc`, `Credits`, `PfcClasses`, `Spray`, `Stages`, `Notice`, `Compute`. The configurations are in
[tests/accept](../../../tests/accept), and [accept_images.rs](../../../tests/accept_images.rs) compiles them and compares the result with
`Images/<name>.lean`. `Dcqcn` and `Swift` are the images of the main lane ([SmallDcqcnImage.lean](../Dispatch/SmallDcqcnImage.lean),
[SmallSwiftImage.lean](../Dispatch/SmallSwiftImage.lean)), which `tests/image_witness.rs` compares in the same way. All images are in their first state. No configuration makes a token bucket source (`FlowGeneratorKind::Rate`).

## Outside of `Accepted`

One line for each fact that a theorem here takes and that no extracted function returned.

- **The calls.** That `validate_passes` makes the calls of `Accepted`, for this image, and stops at the first error. `validate.rs` is not extracted.
- **The closures.** [Readers.lean](Readers.lean) and [Notes.lean](Notes.lean) say what a closure of `validate.rs` reads and writes. They are reviewed against the Rust.
- **The rows.** A field under "Rows" says that the check of one row returned `Ok` for each row. The loop and the lookup around it are not extracted.
- **`one`, `few`, `away`, `live`, `unfinished`.** Only the compiler guarantees them. An edited image can pass the validator and break them.
- **`bound.late`, and `asked` for a rate or DCQCN source that finished or stopped.** The same.
- **`sprayed` of `accepted_run`.** For an image with a spray plan, that the notes have each hop of each path (`Walks`). `Spray.lean` proves it for its image.
- **`Tables'`.** That the tables of the driver are those of the validator, and that `validate_channels` read the notes of `Accepted`.
- **`Driven` and `ops`.** That the driver runs `im.nodes` to `im.stop_time_ns` with the shipped handlers, and with the flags of `Accepted`.
- **`Starts`.** That `new(image)` returned the state `x`.
- **`Startup` and `Containers`.** The contract of the event queue, and that it starts with the events of the image.
- **`StorageOK`.** The contract of the memory of each visit.
- **`calls`.** The driver returned without an error. Nothing is said of a run that returns one, or that does not end.
- **The image.** That the image that runs is the one that was validated: `run_scalar` does not validate, `compile_config_with_source` does.
- **The exporter.** That `tests/accept_images.rs` writes each field of an image as it is. It covers the witnesses only.
