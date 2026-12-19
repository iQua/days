# NVLink assumptions

[The specification](Spec.lean) defines the NVLink delay of a message between two GPUs of one
server from SimAI's topology generator and ns-3's store-and-forward transmission, NVSwitch
forwarding and round-robin queue-pair service (all pinned), with Kurose and Ross's
store-and-forward delay, Inukai's line-sum bound, the ring step counts and conservative
simulation lookahead. It derives the two-hop arrival from a packet recurrence (`arrival_eq`),
bounds Days' rounding (`delay_bounds`) and lists Days' differences from SimAI. The theorems
quantify over **every rail profile with a positive NVLink rate and server size**, which every
admitted profile has (`positive_of_admission`), and over **every flow and collective sequence**,
however produced.

## What the proof covers

- [Locality and delays](Delay.lean). `ServerLocality::server_of` and `same_server` give the
  specification's server and same-server pair, refusing self pairs and identities outside the
  fabric. `nvlink_message_delay_ns` and `nvlink_load_message_delay_ns` return the
  specification's port and load delays for every input, including every refusal (zero bytes,
  concurrency or MTU, a load below the message, a total beyond `u64`). The saturated `u128`
  arithmetic agrees with exact arithmetic below `2^64` (`port_and_switch_refines`).
- [The first pass](Aggregate.lean). Over every flow sequence, `aggregate` counts each all-to-all
  rank's same-server sends (port model) or sums each host's outgoing and incoming same-server
  all-to-all bytes (load model), and refuses at the first sum beyond `u128`, sender before
  receiver (`aggregate_loop_refines`).
- [The second pass](Lower.lean). `lower` gives every same-server collective message its delay
  and lowers its ordered pair's lane to the delay minus 1 ns, in flow order, and refuses at the
  first message without a delay (`lower_loop_refines`).
- [The plan](Plan.lean). `notify::plan` with empty tables gives the specification's delays for
  every flow and lanes for every pair, or its first refusal (`plan_rail`); off the rail fabric
  it changes nothing (`plan_not_rail`). Every delay is at least 2 ns (`delayOf_ge`), so every
  lane is at least 1 ns (`lane_ge_one`). [Each marked flow](Notify.lean) has a lane on its pair
  below its delay, and the shipped timer refines the specification for that lane and any lower
  one (`plan_timers`): every lead is at least 1 ns.
- [The timer and the fold](Fold.lean). `notify::timer` returns the lead and the
  Blocked/Stopped/Scheduled start of the specification, refusing a due time beyond `u64`
  (`timer_refines`). `notify::fold` keeps every collective that is not a single-server ring and
  folds each single-server ring into the specification's delay, or refuses at the first ring
  without one (`fold_refines`).

## Boundary contracts

The theorems take each boundary as a contract on a small trait in
[notify.rs](../../../src/scenario/compile/notify.rs).

- **`Messages`** (`[FlowInput]`). In every state the reader returns the flow count and each
  flow's collective message (endpoints, all-to-all flag, collective, rank, chunk bytes and the
  traffic's MTU), and marking flow `i` changes only that flow's mark (`Reads`). The shipped
  `notify` sets the stage's `notify_delay_ns`, which `message` does not read; canonical flows
  start with every mark `None`.
- **`Table`** (`BTreeMap`). A read returns the last value written, `None` for an unwritten key
  (`Tbl`). `NotifyLowering::plan` passes three empty maps.
- **`Rings`** (`[CollectiveKey]`). The reader returns the count and each key's ring view
  (`RingReads`): ring and all-reduce flags from the algorithm, the sources, the declared channel
  count, the byte termination (collective validation requires one), the MTU, the initial delay
  and whether `after` names a group. A slice of `u64` holds fewer than `2^63` hosts.

## Caller obligations and glue

- `NotifyLowering::plan` maps each refusal to its existing message (pinned in
  `tests/rail_ring_locality.rs`). `emit` reads the lane of every notify's pair from the plan's
  table, takes `root` from the stage's dependencies (Collectives row), copies the lead and lane
  into the `ConstantGenerator`, allocates a payload only for `Scheduled`, and pushes one
  `RemoteChannel` per lane with `min_delay_ns` equal to the lane. These are copies; the witness
  compares them with the image.
- `single_server_delays` moves each folded key's name, hosts and `after` into a compute key and
  keeps the others in order. Validating the stage DAG before folding and reindexing after
  sorting belong to the Collectives row.
- Serving (`compile/serving.rs`, feature `serving`, not extracted) predeclares each instance's
  lanes at the floor of its smallest EP message and `Declarations::apply` lowers a training
  lane to that floor or refuses a lane below it. A lane only decreases, so `plan_timers` still
  applies to each lead. The `serving_declarations` tests check the floors.
- Producers outside the claim: the expert-TP delays (`local_expert_tp_delay_ns`, AICB and
  Chakra adapters) and SimAI's window (`max_bdp_bytes`). Runtime notification progress and
  imported timer overflow belong to the role report.

## Modelled types

Rust `u32`, `u64`, `u128` and `usize` with checked, saturating and plain operations,
`div_ceil`, casts, slices, vectors, options and results use the Aeneas models. `usize` may have
32 or 64 bits. No bignum operations are used. The proofs assume the calls return and memory is
available.

## Checks

[CI](../../check.sh) lowers two fresh eight-GPU workloads, [port](../../../tests/fixtures/nvlink_witness_port.toml)
and [load](../../../tests/fixtures/nvlink_witness_load.toml), through the
[witness test](../../../tests/nvlink_witness.rs). Each has 39 flows: a seeded all-to-all whose
ranks send one or two same-server messages, a spanning ring whose same-server hop shares a lane
with a shorter all-to-all message (lead 19 ns), a send/recv, a stopped send/recv, a root
single-server ring with two declared channels and an offset, and a gated single-server
all-reduce. The [kernel instance](Witness.lean) proves the premises for exactly these inputs,
evaluates the specification and invokes the plan, timer and fold theorems; it requires every
flow's delay, every lane, every notify's lead, lane and start and every folded ring's compute
delay to match the image.
[Mutation tests](../../mutate-nvlink.sh) rerun extraction and require the affected theorem to
fail.
