# Link serialization, delay and arrival

All inputs to the [shipped time arithmetic](../../../executor/src/time.rs)
are unsigned 64-bit words. [Link.lean](Link.lean) covers their full
domain, including zero rate, a serialization interval too large for
the result and overflow when adding the start time or propagation.
The integer specification in [Image.lean](../../../lean/DaysExecutor/Image.lean)
rounds up once per packet. The proof accounts for widening, division,
the remainder and conversion back to a word.

- Successful departure recovery uses the **same** descriptor, start,
  byte count and successful checked arrival. Replay also needs the
  corresponding packet and represented link fields.
- [Channel.lean](Channel.lean) checks the two channel constructors. A
  channel delay bounds an actual transmission if the displayed rounded
  serialization inequality holds. A sufficient condition is that the
  chosen minimum is no larger than the packet. The proof of a whole
  image needs this relation on its actual channels.
- [Service.lean](Service.lean) concerns the projected service opportunity,
  parent phase, cursor, children and capacity. Selection of the serviced
  packet and application of the children by the dispatcher remain separate.

The [trusted base](../../THREAT_MODEL.md) includes the Charon and Aeneas
models of checked word arithmetic, casts, options and results. No
floating-point, big-integer or random-number library enters this row.

The [CI witness](../Pfc/InFlightWitness.lean) reads a real 1,000-byte
transmission from the FIFO PFC checkpoint. The parent event supplies the
start independently of the delivery timestamp. The proof checks the
extracted arrival and recovered departure against the pending events.
Run [the two mutations](../../mutate-time.sh) separately to change the
number of bits per byte and the propagation operation.
