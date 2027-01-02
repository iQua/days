# Rust protocol proofs

[Events and their order](../docs/content/docs/design/events.mdx#the-key-of-an-event)
specifies the event ordering (“The key of an event”), the link formula (“Whole
nanoseconds”) and payload IDs (“Random choices”). The Time group checks
the Rust entries in [roots](Proof/Time/roots) against the live Days Lean
libraries. [Time's manifest](Proof/Time/group.toml) lists the 75 selected results carried over
from the protocol campaign at `97493f6f`.

- [Link](Proof/Time/Link.lean) and [Channel](Proof/Time/Channel.lean) relate
  checked integer arithmetic, error precedence and channel bounds to
  [DaysExecutor.Image](../lean/DaysExecutor/Image.lean). The [link ledger](Proof/Time/ASSUMPTIONS.md)
  gives the assumptions, live witness and mutation checks.
- [Key](Proof/Time/Key.lean) and [Dispatch](Proof/Time/Dispatch.lean) cover
  phases, order, identifiers, handler selection and child insertion. They use
  [Event](../lean/DaysExecutor/Event.lean), [Transition](../lean/DaysExecutor/Transition.lean)
  and [link replay](../lean/LeanGuard/Days/LinkReplay.lean).
- [Emission](Proof/Time/Emit.lean) and [service](Proof/Time/Service.lean)
  compose operations in Lean. Their [obligations](Proof/Time/Obligations.lean)
  and [certificate results](Proof/Time/Certificate.lean) are conditional on the
  supplied state, lookups and correspondence to emitted children.

The event loop and the nine event handlers of the Scalar engine are in the
same extraction. The next section has the theorems about them. The GPU
kernels are not extracted.

## Whole runs of the Scalar engine

These theorems are about one whole run of the shipped Scalar engine: from the
state that `new` returned to the return of the event loop. They start from an
image that the shipped validator accepted
([Accepted](Proof/Accept/Accepted.lean)).

- **Order.** `accepted_run` ([Run](Proof/Accept/Run.lean)) says that the calls
  of the run are the steps of the abstract machine, in its order. The
  scheduling theorems of [lean/DaysExecutor](../lean/DaysExecutor/Statements.lean)
  then hold for the run ([Lawful](Proof/Dispatch/Lawful.lean)). A run to the
  stop of the image can also be executed in safe-horizon rounds:
  `accepted_rounds_exist` gives rounds of the abstract machine from the first
  state to the stop, and they end in the result of the run
  ([RoundExists](Proof/Dispatch/RoundExists.lean)). The engine has
  recorded what the machine has: the summary counters and, in Full
  observation, the packets, the departures and the arrivals.
  `whole_run` ([WholeRun](Proof/Dispatch/WholeRun.lean)) says the same from
  the single premises in place of `Accepted`.
- **Protocols.** `accepted_on_spec` is about runs without Swift and Falcon, and
  `accepted_swift_on_spec` about runs with one of them. Every protocol step of
  the run is the step that the specification of its protocol defines for the
  state before it. The step leaves the protocol in the specified state, creates
  the specified packets, sends the specified events and cancels the specified
  timer. The steps of NSCC, Falcon and BBR are the exception: for them, these
  two theorems only name the extracted Rust function that ran. Each step has at
  least one row in [OnSpec](Proof/Dispatch/OnSpec.lean) or, with Swift or
  Falcon, in [SwiftOnSpec](Proof/Dispatch/OnSpec/SwiftRun.lean). We did not
  prove that it has only one.
- **NSCC, Falcon and BBR.** `accepted_nscc_on_spec`
  ([RunNscc](Proof/Accept/RunNscc.lean)), `accepted_falcon_on_spec`
  ([RunFalcon](Proof/Accept/RunFalcon.lean)) and `accepted_bbr_on_spec`
  ([RunBbr](Proof/Accept/RunBbr.lean)) compare the steps of these protocols with
  their specifications, for a flow that has sent nothing when the run starts.
  One history of the specification follows the flow through the run. For BBR it
  ends at the limits that the [ledger](Proof/Accept/ASSUMPTIONS.md) names. For a
  saved flow that has sent before, `accepted_nscc_with_history`,
  `accepted_falcon_with_history` and `accepted_bbr_with_history` take its
  earlier history as a premise.
- **Adaptive routing.** `accepted_adaptive_on_spec`
  ([RunAdaptive](Proof/Accept/RunAdaptive.lean)) compares every choice of an
  uplink, and the new memory of the switch, with `AdaptiveSpec.Switch.step`. For
  this choice, `accepted_on_spec` and `accepted_swift_on_spec` only name the
  extracted `adaptive_choice`. They do compare the queue, the scheduler, the
  marks and the unchanged neighbouring ports with their specifications. If a
  saved state contains packets whose path is already partly chosen,
  `accepted_adaptive_with_history` takes the earlier choices as a premise.
- **Spraying.** `accepted_spraying_on_spec`
  ([SprayOnSpec](Proof/Accept/SprayOnSpec.lean)) is about the path choices of a
  run with a spray plan. Each call draws exactly for the data packets
  that it sends for the first time, once for each and in the order in which it
  makes them. In the modes `random`, `permute` and `ecmp` this fixes the path
  of each packet. In the mode `feedback` it fixes the number and the order of
  the draws, and each value is one that the specification gives at the time of
  the event. It does not fix which packet of the call gets which value. The
  image can start with blocked values, as a checkpoint does.
  PLB flows use labels. With adaptive routing, each new packet, also a reply,
  starts at rank zero, and the switches change the rank as they choose uplinks.
  Every decoded path agrees with the current rank. Only in the other modes does
  it stay equal to the original path.
  The validator refuses spraying together with HPCC, and a Swift flow
  without PLB in a sprayed run. The scenario compiler also refuses spraying
  together with Falcon and BBR.

The theorems do not say everything about a run:

- No protocol specifies the wake-ups and times of a port, the statistics and
  the records. For these, the theorems say that the run is as in the model of
  the shipped handlers.
- A row leaves some fields free. The [ledger](Proof/Dispatch/ASSUMPTIONS.md)
  names them.
- They say nothing about a run that ends with an error, or about whether a run
  ends.
- They leave out the step from the final state to the `RunResult`, and the
  trace rows of the schedulers, the ECN queues and the transports.
- They are about Scalar only. The multicore engine has a
  [theorem of its own](#the-result-of-the-multicore-engine). Tests compare CPU,
  Metal and CUDA with Scalar.
- The extracted code has debug assertions on. The theorems leave out a release
  build that would fail one.

`Accepted` lists what the validator checked. Each of its fields has the returns
of extracted checks, for a table or for each of its rows. That the loops
of `validate.rs` make each call for each row is read, not proved. No field
states a comparison that stands only in this text, and none comes from the
scenario compiler alone. So the theorems also cover checkpoints and edited
images that the validator accepts. The other premises are
about the driver and its tables, which are reviewed, and about the containers of
the event queue and the memory, which are contracts. The ledgers of
[Accept](Proof/Accept/ASSUMPTIONS.md) and
[Dispatch](Proof/Dispatch/ASSUMPTIONS.md) list every premise. The event queue
has a [ledger](Proof/Fel/ASSUMPTIONS.md) of its own.

Three concrete runs meet all premises: `reno_run`
([RenoRun](Proof/Accept/RenoRun.lean)) and `hpcc_run`
([HpccRun](Proof/Accept/HpccRun.lean)) for `accepted_run` and `accepted_on_spec`, and
`swift_run` ([StagesSwiftRun](Proof/Accept/StagesSwiftRun.lean)) for
`accepted_run` and `accepted_swift_on_spec`. Each has two steps, and a pair of
sorted lists stands in for the event queue of the engine. No acknowledgment
arrives in the HPCC run, so its window does not change. A fourth run,
`reno_rounds` ([RenoWhole](Proof/Accept/RenoWhole.lean)), goes to the stop of its
image and meets all premises of `accepted_rounds_exist`. Run
`./proofs/mutate-dispatch.sh` and `./proofs/mutate-fel.sh` separately for the
mutation tests.

## The horizon of a round in the multicore engine

[Horizon](Proof/Horizon/ASSUMPTIONS.md) is about two parts of
`executor/src/cpu.rs`. `OwnerFrontierIndex` is a map from the processes of one
worker to their least pending times, and it returns the least entry first
([Index](Proof/Horizon/Index.lean)). `next_horizon` is the rule by which the
coordinator chooses the horizon of each round: the least pending time plus the
least channel delay, but not after the end of the run
([Rule](Proof/Horizon/Rule.lean)). If the replies of the workers name the
least pending time, rounds with this horizon end in the result of the serial
run of an accepted image: `accepted_coordinated`
([Accepted](Proof/Horizon/Accepted.lean)). This group does not show that the
replies do so, or that the threads perform the rounds. The next section is about
`Round`, which proves both for threads that return without an error. Run
`./proofs/mutate-horizon.sh` separately for the mutation tests.

## The result of the multicore engine

[Local](Proof/Local/ASSUMPTIONS.md) and [Round](Proof/Round/ASSUMPTIONS.md)
prove that the multicore engine returns the result of the serial engine.

- `same_result` ([Same](Proof/Round/End/Same.lean)) takes an image that the
  validator accepted, a run of the serial engine and a run of the multicore
  engine, both to the stop of the image and in `Summary` mode. If both return
  without an error, then their two `RunResult`s are equal, in each field and
  in the order of each list. The number of workers and the order in which
  messages of different threads arrive do not matter.
- The runs cover the combinations the validator accepts, including Adaptive,
  Swift, HPCC, per-packet spraying, PLB, TCP with SACK,
  ports that trim and ports that mark at departure.
- `Local` proves for each event handler that a call on the state of one
  worker does what the serial call does: the same events, the same records,
  and the same state for this host or switch. This covers a start at a host,
  which takes a packet from the queue or builds the next packet of the sender
  whose turn it is.
- `Round` goes from the handlers to the whole run: the shares that the
  coordinator collects for the hosts and switches, the placement, the processes
  that each worker makes from its shares, the loop of each worker, the
  coordinator, the messages and the result.

Five concrete runs meet the premises of `accepted_multicore`
([Multicore](Proof/Round/Multicore.lean)), the theorem about the last state of
the workers. They are `reno_multicore`, `swift_multicore`, `hpcc_multicore`,
`spray_multicore` and [`sack_multicore`](Proof/Round/SackShort/Rounds.lean).
[`adaptive_same`](Proof/Round/Adaptive/Same.lean) applies `same_result` to
two packets that use different uplinks of one leaf. The serial and worker
results agree, including their live packet ranks and all switch memories.

`same_result` does not say that the multicore engine
returns when the serial engine does, and it does not cover a run over several
partitions. Like the theorems about Scalar, it leaves out a release build that
would fail a debug assertion. The channels between the threads and the code that
connects them to the loops are read, not proved. Run
`./proofs/mutate-local.sh` and `./proofs/mutate-round.sh` separately for the
planted errors.

## Priority flow control

[PFC control reception](Proof/Pfc/Control.lean) specifies one resolved
control arrival at a host or switch egress. It computes the pause state,
the release of the class, and the wakeup of a switch port from the documented Days
semantics. The file lists its sources and inputs.

- [Controllers](Proof/Pfc/Controllers.lean) proves idempotent assignment,
  final release and first eligible wakeup. [Certificate](Proof/Pfc/Certificate.lean)
  characterizes acceptance of the typed LeanGuard control row, including
  the prior key and controller list when replaying it.
- [Order](Proof/Pfc/Order.lean) accounts for the ready
  token, origin numbers and 64-bit bounds.
- [Terminal](Proof/Pfc/Terminal.lean) separates the frame from service
  packets and timer tokens using the image's packet identities. For an
  executor result with the specified children and wire copies this proves
  `OutOfBandChildrenValid`.
- [Emission](Proof/Pfc/Emission.lean) constructs the Rust headers and
  proves when the extracted phase and child insertion operations can append
  the exact stream, including the cursor update and LeanGuard origin check.
  It requires a matching parent and cursor and bounded payloads.

[Switch control reception](Proof/Pfc/Receive.lean) covers a switch egress.
The Time extraction includes the [shipped switch step](../executor/src/scalar/pfc.rs)
so it shares the event types and insertion code. `receive_refines` proves
the controller edit and ordered record, terminal payload, pending state and
exact child writes, including origin exhaustion. [Indexed selection](Proof/Pfc/Index.lean)
and [physical search](Proof/Pfc/Scan.lean) agree on the first eligible waiter.
The proof assumes the resolved frame, matching local state and strictly
increasing controller IDs. Class lookup must succeed with the correct class
for every queued payload. A FIFO index, when present, must reflect the
queue. The proof needs room for one more controller and one more child.

The same extraction covers these PFC steps on **all inputs meeting their
stated premises**, including imported checkpoints.

- [Ingress admission](Proof/Pfc/AdmissionRefinement.lean) checks all eight
  classes against the [headroom rule](Proof/Pfc/Admission.lean), a supplied
  frame bound and the waiting bytes on the controlled link. The proof uses
  the actual packet classifier and the 64-byte reverse-link delay.
- [Arrival and drain](Proof/Pfc/ThresholdMonitor.lean) refine the
  [threshold rules](Proof/Pfc/Threshold.lean), including overflow before
  queue policy, both edges and disabled classes. The [typed threshold
  row](Proof/Pfc/ThresholdCertificate.lean) feeds LeanGuard for positive
  packet sizes at phase 0 on arrival or phase 2 on service.
  [Delivery](Proof/Pfc/ThresholdDelivery.lean) accounts for the control
  descriptor, child, cursor and errors. [Reception](Proof/Pfc/ThresholdLink.lean)
  uses that same descriptor and event. Strict event-key order assumes one
  controller, reverse lane and node count, nondecreasing trigger times
  and increasing origin numbers. The caller must reach emission with
  the original trigger after the intervening checks succeed.
- [Checkpoint order](Proof/Pfc/InFlightRefinement.lean) proves the
  validator's decision for each active control lane and priority.
  [The first request](Proof/Pfc/InFlightTrigger.lean) after a silent
  prefix and [its transmission](Proof/Pfc/InFlightLink.lean) preserve
  the order of the imported commands, including delivery-time ties.
  See the [role ledger](Proof/Pfc/ASSUMPTIONS.md) for the port,
  in-flight packet, service and cursor assumptions.
- [Selection](Proof/Pfc/CheckedQueue.lean) preserves the paused prefix.
  [FIFO storage](Proof/Pfc/StorageService.lean) relates a split class index
  to the physical queue across append and removal, using the two child
  emissions on successful service to bound the next index key.

The **PFC row** joins those results at the shipped validator and port
operations. See the [assumption ledger](Proof/Pfc/ASSUMPTIONS.md) for the
inputs to each statement.

- [Checkpoint admission](Proof/Pfc/Validated.lean) derives frame bounds,
  active classes, pending assignments and cursor reservations from the
  supplied image enumerations and traffic inventory. The [static graph
  check](Proof/Pfc/ScopeValidation.lean) decides the dependency rule.
  [Readiness](Proof/Pfc/ReadyRefinement.lean) covers both idle ports.
- [Reception](Proof/Pfc/Reception.lean) connects the controller, queue,
  index and output stores of a switch. [At a host](Proof/Pfc/ReceptionHost.lean)
  a frame edits the controller sets and reports the release of its class.
  The [network card](Proof/Card/Spec.lean) of the host decides who sends then.
  LeanGuard's replay of a run [chooses the same sender](Proof/Card/Guard.lean).
- [Switch service](Proof/Pfc/SwitchRole.lean) connects admission, queue
  selection, service and completion to [occupancy](Proof/Pfc/SwitchAccounting.lean)
  and [control publication](Proof/Pfc/SwitchCapacity.lean). The
  [receiver](Proof/Pfc/ReceptionTransmission.lean) requires delivery of
  that same event and descriptor.

Ordinary protocol decisions, collection contracts, complete enumeration
and the execution history are inputs of these statements. The theorems about
[whole runs](#whole-runs-of-the-scalar-engine) also cover runs with PFC.
There is no global losslessness or progress theorem.

The kernel, Charon, Aeneas and their library models, rustc and the cited
specifications form the trust boundary. The shared trace type contains
WFQ data. The extracted PFC decisions perform no arithmetic on those
fields. The queue-policy callback may run WFQ. ℕ is the model of
`num-bigint`. The source of `num-rational` is extracted, and
[Rational](Proof/Dispatch/Rational.lean) proves that its WFQ arithmetic is
exact over this model. Parsing, workload generation and serialization are
outside the claim. Metal and CUDA implementations receive identity tests.

## Packet store and residency

[The specification](Proof/PacketStore/Spec.lean) states the store as the finite map the
`BTreeMap` it replaces answers as, and entering, starting, finishing and dropping a resident
packet over [`QueueSpec.Resident`](Proof/Queue/Spec.lean). The Time extraction includes
`executor/src/packet_store.rs` and `executor/src/scalar/residency.rs`.

- [The association list](Proof/PacketStore/Assoc.lean), a small store, is the reference map.
  [The index](Proof/PacketStore/Index.lean) proves lookup, placement, backward-shift deletion
  and growth under the probe-run invariant; [the slab](Proof/PacketStore/Slab.lean) adds the
  slots and the free list; [the store](Proof/PacketStore/Store.lean) adds promotion and
  release and shows the shipped `Store` impl is a finite map by payload.
- [Every operation sequence](Proof/PacketStore/Sequence.lean) from `new` answers as the
  association list. [The residency steps](Proof/PacketStore/Residency.lean) refine the
  specification for every such store, and [transport](Proof/PacketStore/Shipped2.lean) to the
  shipped store in one line each.

[The record sink](Proof/PacketStore/Sink.lean)'s resident lookup on the shipped store meets
the queue records' contract, so the CE write holds for it. The
[ledger](Proof/PacketStore/ASSUMPTIONS.md) lists the payload-keeping writes and the
`2^30`-packet bound. Run `./proofs/mutate-store.sh` for the mutation tests.

## Weighted fair queueing

The [WFQ specification](Proof/Wfq/Spec.lean) uses LeanGuard’s sorted fluid
departures and least eligible finish. The [clock proof](Proof/Wfq/Advance.lean)
relates this to repeated scans of the shipped class arrays. The
[queue proof](Proof/Wfq/Enqueue.lean) inserts after all equal finishes.
Physical service can lag behind fluid service while a priority is paused.

The [library boundary](Proof/Wfq/Model.lean) interprets BigUint as ℕ and
Ratio as a numerator and a positive denominator, valued in ℚ≥0. The
[concrete instance](Proof/Wfq/Exact.lean) satisfies the arithmetic and
payload-map laws. [Rational](Proof/Dispatch/Rational.lean) proves the
arithmetic laws for the shipped adapter, over the extracted source of
`num-rational`. Successful allocation, `num-bigint` and the collections are
trusted. In particular, no bound on the number of machine
words in a natural number is a premise of the clock proof. The extracted
steps choose the factors of eight and 10⁹, prove positive divisors and
nonnegative differences, compute class indices and check physical counts.

[Selection](Proof/Wfq/Switch.lean) uses the PFC-eligible subsequence,
which may omit the earliest tag. A packet keeps its tag while in service,
including through new arrivals. [Completion](Proof/Wfq/Release.lean)
retires only that payload. [History](Proof/Wfq/History.lean) checks
whether controls and prior departures could explain a bypass at import.
The [assumptions and theorem map](Proof/Wfq/ASSUMPTIONS.md) give the
caller obligations and the boundaries of the typed records.

The [witness](../tests/wfq_witness.rs) resumes a real switch at 17,000 ns
and checks the next four records, including service past a paused packet.
Run `./proofs/mutate-wfq.sh` to check the six semantic mutations, or pass
`clock`, `queue` or `records` to run one pair.

## Flow sets and endpoint sampling

[The endpoint specification](Proof/Endpoints/Spec.lean) gives the admission
rules and half-network stride. [Grid](Proof/Endpoints/Grid.lean) checks the
uniform host count including multiplication overflow and the strict u32
limit. [Sample](Proof/Endpoints/Sample.lean) proves the complete
[sampler](../src/topos/build/endpoints.rs) for every admitted list of unique
host identities and every draw meeting the rand 0.10.5 output contracts.
The two operations of `Draws` supply a permutation or two distinct in-range
positions. Workload generation and seed expansion are outside the claim.

- Both refusals preserve the generator. Each independent pair uses one
  draw, and the proof relates the ordered calls to the returned state.
- Distinct-source mode takes one full shuffle, including for an empty set.
  [Stride](Proof/Endpoints/Stride.lean) gives the exact offset, distinct
  endpoints in each pair and uniqueness in each column for any valid prefix.

[Canonical assembly](Proof/Endpoints/Canonical.lean) starts with unranked
declarations and configured attachments. It combines RoCE rank construction,
ordering by resolved traffic keys, duplicate numbering and
[structural pairing](Proof/Endpoints/GridSpec.lean) with the sampler above.
One generator spans all sets, including empty ones. On success the
[specification](Proof/Endpoints/AssemblySpec.lean) identifies every explicit
flow and set member by its position before any stage suffix.

The [assumption ledger](Proof/Endpoints/ASSUMPTIONS.md) lists the two
theorems’ input and library requirements. CI compares a live 16-host CUBIC
run with checked instances of [sampling](Proof/Endpoints/Witness.lean) and
[assembly](Proof/Endpoints/FlowWitness.lean). Run
`./proofs/mutate-endpoints.sh` separately to check proof sensitivity.
Pass `sampler` or `assembly` to select one row.

## ShortestPath

The [specification](Proof/Shortest/Spec.lean) allows every minimum-hop
switch path in the input graph. The [compiler](../src/topos/route.rs)
submits one-off and joined worker results to the same
[certificate check](../src/topos/route/shortest.rs). The check verifies
the actual walk and a lower bound on every competing walk. A missing
route needs a cut with no crossing edge.

[Publication](Proof/Shortest/Publish.lean) covers arbitrary proposals,
including cached routes, layout hints, missing paths and repeated pairs.
The theorem preserves the submitted order and covers feedback in reverse.
The [ledger](Proof/Shortest/ASSUMPTIONS.md) separates the graph contracts
from the additional evidence sufficient for acceptance. CI checks a
[live seven-switch chain](Proof/Shortest/Witness.lean). Run
`./proofs/mutate-shortest.sh` separately for the route mutations.
See the [threat model](THREAT_MODEL.md) for project-wide limits.

## Seeded all-to-all

The [specification](Proof/Seeded/Spec.lean) defines an imbalanced
expert-routing matrix. It covers SplitMix64 streams, Knuth's shuffle,
integer Zipf(1) or uniform popularity and draws without replacement by
inversion over the remaining experts. It also defines the dispatch counts,
wire bytes, receipts, admission and the nonempty all-to-all stages.

[The matrix proofs](Proof/Seeded/Matrix.lean) cover the shipped `bytes`
and `received_copies` for every input. A returned matrix is always the
specified one. With unbounded memory the result equals the specification,
including each refusal. [Lowering](Proof/Seeded/Lowering.lean) connects
the matrix to the compiler's [pair walker](../src/scenario/compile/all_to_all.rs),
which feeds the stage count, expansion and completion. The
[ledger](Proof/Seeded/ASSUMPTIONS.md) lists the reservation boundary, the
walker's size limit and the stage construction left to the Collectives
row. CI checks a [live four-rank Zipf(1) case](Proof/Seeded/Witness.lean).
Run `./proofs/mutate-seeded.sh` separately for the mutation tests.

## SimAI ECMP

The [specification](Proof/Rail/Spec.lean) defines SimAI's rail-optimized
Spectrum-X fabric and its equal-cost routes. It follows SimAI's topology
generator, node addresses and per-pair source ports, and ns-3's
MurmurHash3 next-hop choice for data and for the swapped ACK tuple.
It lists Days' differences from SimAI.

[Admission](Proof/Rail/Admit.lean) covers every configuration, including
each refusal and its order. [The router](Proof/Rail/Flows.lean) covers
every flow sequence on an admitted fabric. It proves the port ordinals,
both PSW choices and each flow's directed links through the shared
[switch-path conversion](Proof/Rail/Route.lean). Every link belongs to the
built fabric. The [ledger](Proof/Rail/ASSUMPTIONS.md) lists the link-ID,
ordinal-table and flow-reader contracts and the serving and descriptor
glue. CI checks a [live eight-GPU workload](Proof/Rail/Witness.lean). Run
`./proofs/mutate-rail.sh` separately for the mutation tests.

## NVLink

The [specification](Proof/Nvlink/Spec.lean) defines the delay of a collective message between
two GPUs of one server. It follows SimAI's NVLink path through the server's NVSwitch and ns-3's
store-and-forward transmission, derives the two-hop arrival from a packet recurrence and lists
Days' differences, including the omitted start latency and the port and load sharing rules.

[The delays](Proof/Nvlink/Delay.lean) cover every input, including each refusal.
[The plan](Proof/Nvlink/Plan.lean) covers every flow sequence on an admitted rail fabric: the
per-rank send counts or per-host loads, every same-server message's delay, every ordered pair's
lane (the smallest delay minus 1 ns) and the first refusal. [The notify timer and the
single-server fold](Proof/Nvlink/Fold.lean) cover every lead, start and folded ring. The
[ledger](Proof/Nvlink/ASSUMPTIONS.md) lists the flow, table and ring-reader contracts and the
`emit`, fold and serving glue. CI checks [two live workloads](Proof/Nvlink/Witness.lean), one
per delay model. Run `./proofs/mutate-nvlink.sh` separately for the mutation tests.

## Queue admission and ECN

The [specification](Proof/Queue/Spec.lean) describes one egress queue:
RFC 7567 tail drop on a packet count, RFC 3168 marking instead of an early
drop, DCQCN's Kmin/Kmax/Pmax ramp as an exact rational comparison of the
variate `u / 2^64` with the marking probability, first-come-first-served
service, completion, residency and the run totals. It lists Days'
differences from those sources.

The Time extraction includes `splitmix::mix`, the ramp's key, draw, span,
policy check and decision, and Scalar's `taildrop_action` and
`ecn_ramp_action`. [The bridge](Proof/Queue/Bridge.lean) proves both
actions equal to the specification: tail drop on every input, the ramp on
every policy the validator admits, including the actual draw closure.
LeanGuard's AQM decision is the same function, and
[the replay results](Proof/Queue/Replay.lean) characterize a whole AQM
certificate.

[The queue step](../executor/src/scalar/queue.rs) binds that decision to
the waiting count and bytes the switch charges and places an admitted
packet. [Arrival](Proof/Queue/Arrival.lean) covers an unmonitored egress
and [the PFC case](Proof/Queue/Monitored.lean) instantiates the M10
admission result with the shipped decision. [Service](Proof/Queue/Service.lean)
covers head service and the AQM row, and [agreement](Proof/Queue/Role.lean)
the specification's `Port.accept`. CI checks
[six live ramp decisions](Proof/Queue/Witness.lean), one per branch, and
the [captured PFC arrival](Proof/Queue/WitnessRole.lean). The
[ledger](Proof/Queue/ASSUMPTIONS.md) lists the premises and the parts
outside the row's proofs: the handler wiring, host injection order and
trace completeness. The theorems about
[whole runs](#whole-runs-of-the-scalar-engine) cover the handlers. Packet residency is proved under
[the packet store](#packet-store-and-residency). Run `./proofs/mutate-queue.sh`
separately for the mutation tests.

[The records](../executor/src/scalar/record.rs) of each packet event go
through a sink with raw operations. [Record.lean](Proof/Queue/Record.lean)
proves the run's 128-bit totals for sources, departures and the four ordinary
arrival dispositions, the retained descriptor with its CE bit, the arrival and
departure rows, the scheduler row's place, the CE write of a marked switch
arrival and the FIFO row constructor, all against the specification's
`Totals`, `retain`, `Packet.after` and `fifoRow`. CI checks
[five cut steps of a real ramp run](Proof/Queue/RecordWitness.lean). Run
`./proofs/mutate-record.sh` for its mutation tests.

## ECN at departure

[The specification](Proof/Queue/MarkAtDeparture.lean) separates capacity
at arrival from marking at service. [Step](Proof/Departure/Step.lean)
connects both decisions to the extracted ramp. A full queue still
refuses data on arrival. [Rows](Proof/Departure/Rows.lean) proves
when a drop or cut is logged. [Service](Proof/Departure/Service.lean)
uses the remaining waiting bytes and the selected packet's draw.
It proves the outgoing mark, the resident update and the AQM row of a
successful service.

[The live SP witness](Proof/Departure/Witness.lean) wakes the port with
one payload and transmits another. Their draws give opposite answers.
The [ledger](Proof/Departure/ASSUMPTIONS.md) lists the selection,
queue lookup and charge premises.

## Packet trimming

[The specification](Proof/Trim/Spec.lean) and [worked cases](Proof/Trim/Examples.lean)
cover the high FIFO shared by headers and controls, selective NACKs
and path feedback. [Ingress](Proof/Trim/Ingress.lean) and
[the switch adapter](Proof/Trim/Adapter.lean) derive the trim decision
from admission to the data queue and identify the shortened resident
packet. [Selection](Proof/Trim/Switch.lean) gives priority to the
high FIFO at the next opportunity. [Service](Proof/Trim/Service.lean)
leaves the data scheduler unchanged. [The records](Proof/Queue/TrimRecord.lean)
charge a cut at the header size without counting a delivery.
[Observation](Proof/Queue/Observation.lean) preserves an intact descriptor
when seen, combines CE in either order and rejects conflicting copies.

[The receiver](Proof/Selective/Trim.lean) keeps the bitmap and frontier.
[The sender](Proof/Trim/Feedback.lean) can queue only the named repair
and spends no retry. CI checks [a live cut, service and reply](Proof/Trim/Witness.lean).
The [ledger](Proof/Trim/ASSUMPTIONS.md) distinguishes the extracted steps
from image traversal and the surrounding handlers. Neither new group
establishes a whole-run theorem for these options.

## Fat-tree ECMP

The [specification](Proof/FatTree/Spec.lean) defines the k-ary fat tree
from Al-Fares et al., its equal-cost paths with RFC 2991's modulo-N
choice, one path per flow, and the flow hash: SplitMix64 folded over the
flow's semantic identity. It lists Days' differences, including the
whole-path choice from one hash and the reversed feedback path.

[The builder](Proof/FatTree/Builder.lean) covers every FatTree
configuration, including each refusal and its order, the cables and the
host numbering. [The classifier](Proof/FatTree/Shape.lean) accepts exactly
the graphs that are a k-ary fat tree. [The router](Proof/FatTree/Route.lean)
covers every flow sequence: each routed flow's selected path and its links
through the shared switch-path conversion, and both refusals. [The
hash](Proof/FatTree/Hash.lean) covers every flow key. The
[ledger](Proof/FatTree/ASSUMPTIONS.md) lists the graph, hash-reader and
link-ID contracts and the `emit` and public-table glue. CI checks a [live
k = 4 workload](Proof/FatTree/Witness.lean). Run `./proofs/mutate-fattree.sh` and
`./proofs/mutate-fattree-hash.sh` separately for the mutation tests.

## Double-tree AllReduce

[The tree specification](Proof/Trees/Spec.lean) follows MPI 4.1 §6.9.6
for the result and the pinned NCCL tree construction for the schedule.
[The laws](Proof/Trees/Laws.lean) show coverage, complementary branches,
release order and byte totals. [Conformance](Proof/Trees/Conformance.lean)
covers the actual count, entry walk, expansion and resolved records for
named and anonymous groups, including overflow. [Import](Proof/Trees/Import.lean)
and [storage](Proof/Trees/Storage.lean) relate indexed validation to the
stored positions and predecessor runs. [Release](Proof/Trees/Release.lean)
checks the executor's counter predicate at every consistent cut.
[Accounting](Proof/Trees/Accounting.lean) ties these checks to the original
prerequisites and the individual flow sizes. [Guard](Proof/Trees/Guard.lean)
proves that LeanGuard derives the same tree, ordering, waits and demand
from the declared server order and bytes.

The [witness](Proof/Trees/Witness.lean) and [read-back](Proof/Trees/ReadBack.lean)
use 40 tree transfers and ten compute stages, both transports and both
parities. See the [ledger](Proof/Trees/ASSUMPTIONS.md) for contracts.
Run `./proofs/mutate-trees.sh` separately for this schedule.

## Recursive halving and doubling

[The independent schedule](Proof/Recursive/Spec.lean) uses MPI 4.1
§§6.7, 6.9.6 and 6.10.1 and Rabenseifner §2.5, Fig. 1.
[The block proof](Proof/Recursive/Data.lean) follows every contributor
to its rank-ordered result for `RecursiveReduceScatter`,
`RecursiveAllGather` and `RecursiveAllReduce`. [The compiler
proof](Proof/Recursive/Conformance.lean) connects the actual depth
and permutation calls to stage count, expansion and resolved waits.
[The import proof](Proof/Recursive/Cover.lean) checks a complete
exchange table and [the release proof](Proof/Recursive/Activation.lean)
uses the stored IDs and receiver frontiers at any consistent cut.
[The checker bridge](Proof/Recursive/GuardReplay.lean) covers the
recursive row decisions in a mixed progress log.

[The real-run witness](Proof/Recursive/Witness.lean) composes all three
operations with compute stages on eight ranks. It binds the 120 rows
and 32 join words, then checks the declaration, message and release
records. The [ledger](Proof/Recursive/ASSUMPTIONS.md) gives the exact
boundaries. Run `./proofs/mutate-recursive.sh` separately for the
first reverse stride.

## Hierarchical AllReduce

[The independent schedule](Proof/Hierarchy/Spec.lean) uses MPI 4.1
§§6.7, 6.9.6 and 6.10.1 and the two-dimensional case of BlueConnect
§3.2.3, Algorithm 1. [The data proof](Proof/Hierarchy/Data.lean)
follows a contribution from a local scatter through the per-rail
reduction and back to every rank. [The compiler proof](Proof/Hierarchy/Conformance.lean)
connects dimension checks, physical placement, rank lookup, count,
ordered emission and the two resolved predecessor runs. [Carrier](Proof/Hierarchy/Carrier.lean)
checks the emitted endpoints with the rail locality decision and counts
local and routed bytes. [The import proof](Proof/Hierarchy/Cover.lean)
covers permutations of the indexed rows. [The cut proof](Proof/Hierarchy/Cut.lean)
identifies the two underlying counters even at a change of dimension.

[The real-run witness](Proof/Hierarchy/Witness.lean) covers a 2×4 group and
a 3×1 group with 76 transfers, 19 compute stages and both inline tables.
The test checks the actual images and 205 progress records. See the
[ledger](Proof/Hierarchy/ASSUMPTIONS.md) for the boundaries. Run
`./proofs/mutate-hierarchy.sh` separately to test a changed server peer.

## Ring broadcast

[The independent schedule](Proof/Broadcast/Spec.lean) uses MPI 4.1 §6.4
for the result and NCCL `runRing` at 73cf1122 for each channel's order.
[Data](Proof/Broadcast/Data.lean) follows the root's bytes to the last
receiver. [The compiler proof](Proof/Broadcast/Conformance.lean) covers
the inverse tables, phase and hop fields, emission order, dependency
walk and stored IDs. [The import proof](Proof/Broadcast/Cover.lean)
recovers the root and transmission order from the checked rows.
[The cut proof](Proof/Broadcast/Cut.lean) covers the root's external
gate, a relay's inbound frontier and the last receipt in a later join.

[The witness](Proof/Broadcast/Witness.lean) uses root 2, two differently
ordered channels and a timer on the host receiving both final stripes.
It checks eight transfers, two timers, two join words and 40 progress
records. The [ledger](Proof/Broadcast/ASSUMPTIONS.md) describes the
interfaces. Run `./proofs/mutate-broadcast.sh` separately to test the
effect of hard-coding the stop rank to zero.

## Single-domain NVLS AllReduce

[The schedule](Proof/Nvls/Spec.lean) uses MPI 4.1 §6.9.6 for the
result and NCCL 2.30.7-1 for the single-node phases and head slots.
[The data proof](Proof/Nvls/Data.lean) tracks every contributor for
each byte. [Expansion](Proof/Nvls/Conformance.lean) and
[resolution](Proof/Nvls/Recheck.lean) cover the ordered notifications,
singleton reduction timers and typed joins.
[Service](Proof/Nvls/Carrier.lean) connects each message to the NVLink
delay model. [Import](Proof/Nvls/Physical.lean) recovers a common
reduction charge and a packet size that explains the observed delays.
Every entry at a rank must allow the same [external release
time](Proof/Nvls/Frontier.lean), even when a transport wait has lost
its timestamp.

[The live capture](Proof/Nvls/Witness.lean) checks two heads and a short
last stripe, including 24 notifications, 12 compute stages, 36 join
words, 64 progress records and 32 activations. The
[assumptions](Proof/Nvls/ASSUMPTIONS.md) describe the interfaces. Run
`./proofs/mutate-nvls.sh` separately to force every stripe to the
first head.

## Collective stages

The five algorithms selected by `Algorithm.standard` share this stage
specification. Double-tree, recursive, hierarchical and NVLS exchanges
and ring broadcast use the same names, host matching, IDs and join
representation with the schedules above.

The [specification](Proof/Collective/Spec.lean) defines the point-to-point
stages of one collective from MPI's operations, the ring algorithms of
Thakur et al. and Patarasuk and Yuan, and SimAI's `MockNcclGroup` channels
and message sizes: ring blocks forwarded step by step on every channel,
an all-to-all's nonempty pairs and a send/recv's one message, each with its
offset, size and in-collective predecessors. It lists Days' differences.

[The expansion](Proof/Collective/Expand.lean) covers the shipped
[stage module](../src/scenario/compile/stages.rs) for every key whose layout
agrees with the spec: every appended flow encodes its spec stage, and the
first refused root entry stops it. [The layout](Proof/Collective/Layout.lean)
covers channel rings, their inverse positions and both all-to-all pair
tables, and [the count](Proof/Collective/Count.lean) the exact reservation.
[Admission](Proof/Collective/Admission.lean) proves, against [its
specification](Proof/Collective/AdmissionSpec.lean), that every declaration the
[admission module](../src/scenario/compile/admission.rs) accepts meets the
documented rules and that its key denotes it and is admitted for the lowering
theorems; [the converse](Proof/Collective/AdmissionComplete.lean) shows that it
accepts every declaration that meets them. [The descriptors](Proof/Collective/Descriptor.lean) cover every flow's
identity, nodes, priority and feedback class ([specification](Proof/Collective/DescriptorSpec.lean)),
and that the routing policies write only routes.
[The after rules](Proof/Collective/Groups.lean), [the cycle check](Proof/Collective/Acyclic.lean)
and [the entry waits](Proof/Collective/Entry.lean) cover the [rules](../src/scenario/compile/groups.rs)
and [waits](../src/scenario/compile/entries.rs) modules against [the dependency
specification](Proof/Collective/DependencySpec.lean). Without CTS an `after` list is accepted
exactly when it meets the original rules. The CTS case is described below.
The walk refuses exactly the cyclic plans. Each collective root and compute
stage waits for the specified keys, once each, with their bytes. A dependent can
be unnamed. Only its parents need names. Collective-set members have no entry waits.
For plans without CTS, [group resolution](Proof/Collective/Plan.lean) accepts exactly
when the named plan is admissible and every unnamed group follows it.
For mixed plans the compiler checks each group using its own CTS flag.
[The single-server fold](Proof/Collective/Fold.lean) keeps each folded ring's name, hosts and
`after` list, [the identities](Proof/Collective/Identities.lean) give collective `j` identity
`j` and the next duplicate ordinal of its key and build the image's seeded and stream tables,
[the flow order and joins](Proof/Collective/Joins.lean) check the canonical order and store
each stage's predecessors as ascending distinct runs, and [the declarations](Proof/Collective/Declare.lean)
name a typed workload's operations `@i` with their hosts, `after` names, ring-next sinks and
chunk choice and give a set's members their rows, against [the flow](Proof/Collective/FlowSpec.lean)
and [workload](Proof/Collective/WorkloadSpec.lean) specifications.
[The executor's partition check](Proof/Collective/Partition.lean) records each stage and accepts
a collective exactly when its stages form [the specified partition](Proof/Collective/PartitionSpec.lean).
The [ledger](Proof/Collective/ASSUMPTIONS.md) lists the entry, group-table, matrix,
admission-tool, node, name-table, ordinal and join boundaries, the `2^31` rank and channel
limits and the remaining glue. CI checks [85 live stages](Proof/Collective/Witness.lean)
of every algorithm and chunk policy, the fixture's seven declarations and its
89 descriptors, and [39 live entry waits](Proof/Collective/DependencyWitness.lean) of an
admissible 12-group plan. The [fixture table](Proof/Collective/DependencyTable.lean) meets
the lookup and layout contracts, including both seeded all-to-alls. The proof checks
the extracted entry results against the captured local keys, inbound keys and byte totals.
Run `./proofs/mutate-collective.sh` separately for the mutation tests.

## Receiver clear-to-send

The [CTS specification](Proof/Rendezvous/Spec.lean) gives the predecessor
lists for grants, data chunks and optional consumption timers. The
equivalence of NCCL's counter machines (`Receiver.step`, `Sender.step`)
with those lists remains unproved, though examples test it.

[Admission](Proof/Rendezvous/Options.lean) covers a missing table,
defaults and refusals. Given ordered rows, faithful lookups, a valid
configuration and linked predecessors, [the message builder](Proof/Rendezvous/Messages.lean)
and [lowering](Proof/Rendezvous/Lower.lean) produce the specified stages
or the local-only, count or byte refusal. [Timing](Proof/Rendezvous/Timing.lean)
proves that keeping the latest window preserves the permitted runs under
the same-connection ordering premise.

The [wait proof](Proof/Rendezvous/Append.lean) covers the entry call at
the physical source when required, both append loops and the checked sum.
[Receiver entry](Proof/Collective/Rendezvous.lean) supplies the entry rule
under the group and rank contracts. A compute group at the receiver
alone can delay a grant. A rail broadcast supplies its starting hosts.
[Flow emission](Proof/Rendezvous/Flow.lean)
proves the key, hosts, traffic, waits and cursor update of a transfer.
Grants reverse the data path, use the CTS class and leave the cursor alone.
A copy becomes a timer at the receiver with ID
`ComputeStage::CONSUMPTION + collective_id`, duration `consume_ns`, the
copy count and rank, and zero wire bytes.
[Exits](Proof/Rendezvous/Rewrite.lean) and [successor folds](Proof/Rendezvous/Successors.lean)
cover the extracted per-key operations including misses. They account for
the replaced receipts in `u128` and check the final conversion to `u64`,
including its refusal.

The [ledger](Proof/Rendezvous/ASSUMPTIONS.md) gives the table, size,
cursor and original-byte contracts. We check the outer loops by reading
and tests, including sorting, counting copies, looking up named exits,
clearing and threading the lists, replacing flows and calling the rewrite.
[Task identity](Proof/Stage/TaskIdentity.lean) follows the key to the
executor's routing words. [Slot validation](Proof/Stage/Slots.lean)
checks bounded physical windows. Assembling connections and reconstructing
algorithm messages remain outside these proofs.

[The live test](../tests/rendezvous_witness.rs) validates the
[shipped ring](../configs/collective_rendezvous.toml) and compares its
first and last grants, chunks and timers and rank zero of `finish` after
`ring` with [the proof](Proof/Rendezvous/ScenarioWitness.lean). The
[last grant and data flow](Proof/Rendezvous/ScenarioSlots.lean) also
exercise slot reuse. The four-message unit fixture is synthetic.

## Strict priority

[The specification](Proof/Sp/Spec.lean) uses one FIFO per priority.
An eligible packet in the highest occupied eligible band wins. Equal
priorities keep arrival order across classes. [The order proof](Proof/Sp/Order.lean)
relates that representation to the switch deque and to LeanGuard's
arrival history. [Placement](Proof/Sp/Arrival.lean) binds the live rank
to the queue step. [Service](Proof/Sp/Select.lean) uses the first eligible
physical waiter, even when the ready event names a different packet.

[Admission](Proof/Sp/Admission.lean) and [physical attribution](Proof/Sp/Physical.lean)
explain why a row without a packet kind can carry the correct PFC class.
[The schedule proof](Proof/Sp/Schedule.lean) connects the selected packet,
link deadline, live record and checker. CI compares [three Scalar restarts](../tests/sp_witness.rs)
with [the proof inputs](Proof/Sp/Witness.lean). The [ledger](Proof/Sp/ASSUMPTIONS.md)
states the queue, packet store, control, credit and dispatch boundaries.
Run `./proofs/mutate-sp.sh` separately for the sensitivity tests.

## Deficit and weighted round robin

The [switch service proof](Proof/RoundRobin/Service.lean) connects the
[shipped DRR and WRR loops](../executor/src/scalar/round_robin.rs) to the
[independent schedules](Proof/RoundRobin/Spec.lean). It covers every
admitted cursor, counter vector and physical queue. DRR starts on the
last class and visits class 0 first. The [scan proof](Proof/RoundRobin/DrrRun.lean)
matches each move to the [arrival count](Proof/RoundRobin/Ticket.lean)
of the class reached. A continuing visit spends saved credit. On arrival
only a class with an eligible head that costs more than its credit gets
one quantum. A fully paused class keeps its balance.

The selected rank in the eligible list locates the physical slot to
remove. Only physical drain clears the residual DRR credit. The row
records both states and counts pointer moves through the winner, with
zero moves for a continuation. WRR starts on class 0 and counts packets.

CI checks [two imported Scalar cuts](../tests/round_robin_witness.rs).
The [ledger](Proof/RoundRobin/ASSUMPTIONS.md) lists the admission
conditions, PFC and storage contracts, and the boundary with credit and
dispatch. Run `./proofs/mutate-round-robin.sh` for the semantic mutations.

## TCP congestion control and host actions

The [controller proofs](Proof/Tcp/Control.lean) connect the
[shipped Reno, NewReno, CUBIC and DCTCP controller](../executor/src/tcp.rs) to the
[independent specification](Proof/Tcp/Spec.lean), written from RFC 5681,
RFC 6582, RFC 9438 and RFC 6298, and the [RFC 8257 specification](Proof/Tcp/Dctcp.lean).
For every admitted controller state and
every input word, a new ACK, a duplicate ACK followed by the recovery-point
write on fast retransmit, a timeout followed by that write, and all three
constructors compute the specification's state exactly. `update_rto_ns`
computes the RFC 6298 estimator and RTO. CUBIC's K is the floor cube root of
the exact radicand.

Every controller event keeps validation's controller domain
([Domain](Proof/Tcp/Domain.lean)). The [byte-stream specification](Proof/Tcp/Stream.lean),
written from RFC 9293 and RFC 1122, covers the receiver and the sender's
retransmission queue: the shipped receive merge
(`scalar::tcp_receive_range`) holds exactly the old bytes and the segment's in
canonical form ([Receive](Proof/Tcp/Receive.lean)); the ledger steps
(`tcp_ledger::{record, acknowledge}`, generic over the ordered-map trait
`Segments`) record a sent segment and remove entirely acknowledged segments,
trimming a partly acknowledged one ([Ledger](Proof/Tcp/Ledger.lean)); and
validation's checks in `validate/tcp.rs` accept exactly those domains and the
finite-run bounds that fit 64 bits ([Admit](Proof/Tcp/Admit.lean)).

The [host specification](Proof/Tcp/Host.lean) connects these results to
the [shipped TCP steps](../executor/src/scalar/tcp.rs). The proofs cover
checkpoint seeding, sequence checks, first send, cumulative replies,
duplicate and partial ACKs, retries, window filling, expiry and the order
of publication and cancellation. [Runtime bounds](Proof/Tcp/Prefix.lean)
charge attempts and timer installations against the validator's checked
counts, including simultaneous arrivals and one stage opening.
[LeanGuard replay](Proof/Tcp/Trace.lean) agrees with the controller
states of a canonical fresh Reno and CUBIC log, including interleaved flows.
The v1 checker excludes DCTCP because it lacks the ECN echo and observation
state. [DCTCP host refinement](Proof/Tcp/DctcpHost.lean) relates those
fields to the TCP handlers. [Feedback](Proof/Tcp/Feedback.lean) proves the
handler selected by each admitted flow retains that mode and records the
corresponding ACK input. CI checks [18 real ACKs](../tests/dctcp_witness.rs)
and changes one ECE bit to test sensitivity. Run `./proofs/mutate-dctcp.sh`
to change the shipped window boundary and check rejection by the proof.

CI checks [20 phase transitions and ten loss cases](../tests/tcp_witness.rs) and
[two real sender launches and ACKs](../tests/tcp_witness/host.rs) from
Scalar. It compares the ordered packets, sender, counters, timers and
records with extracted steps. It also checks
[6 receivers and 54 ledgers](../tests/tcp_stream_witness.rs) against
their domains and replays the merge, ledger and validation checks.
The [assumptions](Proof/Tcp/ASSUMPTIONS.md) give the exact boundaries,
including table and queue bindings and the decision-1111 refusal.
Run `./proofs/mutate-tcp.sh timeout` to check the loss cuts and
`./proofs/mutate-tcp.sh host` for the host mutations.

## Constant sources and host injection

[The source specification](Proof/Source/Spec.lean) follows ns-3's
`UdpClient`. A source emits packets of one size at a fixed interval
until its byte bound or exclusive duration runs out. The scenario stop
is inclusive.

- [Constant](Proof/Source/Constant.lean) proves that
  `scalar::source::constant` emits packet `k` and moves to packet `k + 1`.
  [Replay](Proof/Source/Replay.lean) relates the same step to LeanGuard's
  replay of the captured sender.
- [Inject](Proof/Source/Inject.lean) characterizes the injection position on
  every queue. [Order](Proof/Source/Order.lean) proves that on a queue in
  injection order the result agrees with `SourceSpec.inject`.
- [Admit](Proof/Source/Admit.lean) and [Preserve](Proof/Source/Preserve.lean)
  relate the validator's checks and remaining packet count to each
  emission. [Lowering](Proof/Source/Lowering.lean) proves that
  `scenario::compile::packet_count` gives the same count and that the
  fresh source satisfies the admission checks.
- [The witness](Proof/Source/Witness.lean) checks five captured steps and
  the two sources' initial states from [the FIFO run](../tests/source_witness.rs).
  The [ledger](Proof/Source/ASSUMPTIONS.md) lists the caller obligations.

## DCQCN on RoCE queue pairs

A sender reacts to congestion echoed on an ACK or NACK. The
[controller](../lean/LeanGuard/Days/Dcqcn/Semantics.lean) applies elapsed
timer firings at the next transition. [Timers](Proof/Dcqcn/Timers.lean)
proves agreement with a [machine](Proof/Dcqcn/TimerSpec.lean) that fires
the alpha, increase and decrease timers individually.

- [Materialize](Proof/Dcqcn/Materialize.lean) and
  [Transitions](Proof/Dcqcn/Transitions.lean) prove the extracted timer
  advance, feedback, first decrease and settlement steps.
  [Validity](Proof/Dcqcn/Validity.lean) proves the state invariants.
- [Replay](Proof/Dcqcn/Replay.lean) characterizes the controller steps,
  event order and continuity checked by LeanGuard.
  [TimersWitness](Proof/Dcqcn/TimersWitness.lean) evaluates a concrete
  sequence on both machines and the shipped steps.
- The [ledger](Proof/Dcqcn/ASSUMPTIONS.md) lists the timer order,
  premises and boundaries. The [RoCE group](Proof/Roce/ASSUMPTIONS.md)
  covers the queue pair.

## Credit flow control

[The specification](Proof/Credit/Spec.lean) gives each directed link one
grant shared by every downstream queue it feeds, charged in whole units
per packet. [The ledger laws](Proof/Credit/Ledger.lean) show that every
local transition keeps its free, forward, waiting, batched and returning
units summing to the grant.
The shipped [credit steps](../executor/src/scalar/credit.rs) refine it at
[arrival](Proof/Credit/Arrival.lean), [preview](Proof/Credit/Next.lean),
[service](Proof/Credit/Start.lean), [release](Proof/Credit/Release.lean),
[publication](Proof/Credit/Publish.lean) and [return](Proof/Credit/Refund.lean),
and at a host for the [price of a packet](Proof/Credit/HostReady.lean). [Service](Proof/Credit/Service.lean)
joins the grant with Q3's DRR and WRR trial, removal and drain, and
serves the physical head for FIFO, strict priority and WFQ. Lowering, admission and import checks are in
[Lowering](Proof/Credit/Lowering.lean), [Capacity](Proof/Credit/Capacity.lean),
[Admission](Proof/Credit/Admission.lean), [Lane](Proof/Credit/Lane.lean),
[Import](Proof/Credit/Import.lean), [Conservation](Proof/Credit/Conservation.lean)
and [Work](Proof/Credit/Work.lean).

CI checks conservation on [three unedited Scalar cuts](../tests/credit_witness.rs)
and runs the shipped return and release steps on their values.
The [ledger](Proof/Credit/ASSUMPTIONS.md) lists the caller bindings and
word premises. Run `./proofs/mutate-credit.sh` for the semantic mutations.

## RoCE queue pairs

[The specification](Proof/Roce/Spec.lean) describes Days' reliable byte
stream with Go-back-N, and lists the differences from the InfiniBand and
RoCEv2 specifications. The steps are the ones that the
[LeanGuard checker](../lean/LeanGuard/Days/Roce/Semantics.lean) replays.

- [Tick](Proof/Roce/Tick.lean), [Frame](Proof/Roce/Frame.lean),
  [Reply](Proof/Roce/Reply.lean) and [Timeout](Proof/Roce/Timeout.lean)
  prove the four steps of a sender, with the DCQCN controller, the row of a
  full trace and the timers. [Delivery](Proof/Roce/Delivery.lean) does the
  same for a receiver.
- [Admission](Proof/Roce/Admission.lean) proves that each sender that the
  validator accepts meets the premises of these steps in the first state,
  and each step keeps them. [Opening](Proof/Roce/Opening.lean) covers the
  sender and the receiver that the compiler builds.
- [Rows](Proof/Roce/Rows.lean) and [Join](Proof/Roce/Join.lean) prove that
  the checker accepts the rows of these steps and goes on with the state of
  the Rust sender.

The [ledger](Proof/Roce/ASSUMPTIONS.md) lists the conditions. Run
`./proofs/mutate-roce.sh` for the planted errors.

## Swift delay-based congestion control

[The specification](Proof/Swift/Spec.lean) models the single-path OCP
Falcon v1.2.0 §§10.1–10.3.6 and §10.5 Swift profile on Days' reliable
RoCE transport, with Kumar et al. (SIGCOMM 2020) §3.5 endpoint-preserving
inverse-square-root scaling (documenting Falcon §10.3.4's inverted
denominator), Q16.16 fixed-point windows and gains, config-time 130-bin
scaling tables, and bounded per-flow receiver resource pools.

- [Arith](Proof/Swift/Arith.lean) and [Timestamp](Proof/Swift/Timestamp.lean)
  prove exact integer ceiling division, clamping, EWMA updates, 56-bit
  wire timestamp/turnaround packing, 5-bit `rx_buffer_level` encoding,
  and `T1`/`T3` departure stamping with double-stamp and monotonicity
  refusals.
- [Scale](Proof/Swift/Scale.lean) proves the integer square root, octave
  and mantissa binning, 130-entry `build_scale_table`, `lookup_flow_scale`,
  and `fabric_delay_target` without floating-point arithmetic.
- [Receiver](Proof/Swift/Receiver.lean) proves FIFO reservation and
  drain on the bounded circular ring (`on_data`, `on_drain`), occupancy
  EMA updates, 5-bit max-pool quantization, and pool-exhaustion
  `SwiftResourceNack` without advancing `expected_psn`.
- [Sender](Proof/Swift/Sender.lean) proves dual-window (`fcwnd`/`ncwnd`)
  feedback updates, target tie handling (`<=`), RTT decrease guards,
  `SwiftResourceNack` NIC cuts, the gap below a window of one packet, and
  consecutive-timeout resets (`on_timeout`).
- [Tick](Proof/Swift/Tick.lean), [Frame](Proof/Swift/Frame.lean),
  [Reply](Proof/Swift/Reply.lean) and [Timeout](Proof/Swift/Timeout.lean)
  prove the four steps of a sender on the card of its host.
  [Served](Proof/Swift/Served.lean) proves that no sender with data left is
  left without a call.
- [Validate](Proof/Swift/Validate.lean) proves that accepted sender,
  receiver, ring, timer, and packet validation checks establish all
  specification invariants and representation premises (`SenderInv`,
  `RingInv`) on fresh and imported images.
- [LeanGuardBridge](Proof/Swift/LeanGuardBridge.lean) proves that
  `RoceEventLog` is scoped to `dcqcn`/`none` and excludes Swift CC and
  `SwiftResourceNack`, while fabric-level checkers (`AqmEventLog`,
  `TailDropEventLog`, `LinkReplay`, `EcmpEventLog`) classify Swift
  packets with split data/feedback priorities.

CI compares [ten real Scalar transitions and tables](../tests/swift_witness.rs)
against [the kernel witness](Proof/Swift/Witness.lean) via `CheckSwift.lean`
(including a negative corruption check). The [ledger](Proof/Swift/ASSUMPTIONS.md)
states the caller bindings and scope boundaries. Run `./proofs/mutate-swift.sh`
for the semantic mutations.

## RoCE selective recovery

[The specification](../lean/LeanGuard/Days/RoceSelective/Semantics.lean)
follows Ultra Ethernet 1.0.2 (reliable unordered delivery) for the queue
pairs with `roce.recovery = "selective"`, and lists the differences. The
LeanGuard checker replays the same definitions.

- [Ring](Proof/Selective/Ring.lean) proves that each function on the
  circular bit maps is the function on finite sets, also after the ring has
  gone round.
- [Receiver](Proof/Selective/Receiver.lean) proves `receive_selective`:
  each ACK is legal, and the stage of the flow gets each byte once.
- [Tick](Proof/Selective/Tick.lean), [Frame](Proof/Selective/Frame.lean),
  [Ack](Proof/Selective/Ack.lean), [Nack](Proof/Selective/Nack.lean) and
  [Timeout](Proof/Selective/Timeout.lean) prove the five steps of a sender.
  [SpecLaws](Proof/Selective/SpecLaws.lean) has the laws of the
  specification: an ACK only adds, a NACK repeats one packet, and a timeout
  repeats all packets without an ACK until the last retry.
- [Admission](Proof/Selective/Admission.lean) proves the premises of these
  steps for each sender that the validator accepts.
- [Rows](Proof/Selective/Rows.lean) proves that the checker accepts the rows
  of these steps.

The [ledger](Proof/Selective/ASSUMPTIONS.md) lists the conditions. Run
`./proofs/mutate-selective.sh` for the planted errors.

## Per-packet spraying

[The specification](Proof/Spray/Spec.lean) follows Ultra Ethernet 1.0.2
§§3.5.10.1, 3.6.16.1, and 3.6.16.3–3.6.16.4 for `[routing] policy = "Spray"`
across canonical k-ary FatTree and SpectrumX Rail fabrics (`random`, `permute`,
`ecmp`, and `feedback` modes). It lists the differences from UET (seeded
SplitMix64 hashing, deterministic affine per-epoch permutation, structured
fabric paths underneath, constant-hold feedback FIFO, and R25 selective
recovery requirement for reliable RoCE queue pairs).

- [SpecLaws](Proof/Spray/SpecLaws.lean) proves affine permutation bijectivity
  and epoch uniqueness, feedback-mode penalized-EV skipping, saturation
  bypass, bounded termination in at most `E` probes, FIFO-to-abstract-set
  equivalence, path rank legality, and union-channel completeness.
- [Hash](Proof/Spray/Hash.lean) proves `hash_words`, `hash2`, `hash4`, and
  `flow_key` refine `SpraySpec.hashWords` and `SpraySpec.flowKey`.
- [Permute](Proof/Spray/Permute.lean) proves `epoch_params`,
  `permute_in_epoch`, `permute`, `cached_epoch_params`, `cached_permute`,
  `select_random`, `select_permute`, and `select_ecmp` refine `SpraySpec`,
  including exact equivalence of the runtime epoch cache.
- [Feedback](Proof/Spray/Feedback.lean) proves `is_saturated`,
  `feedback_expire`, `feedback_penalize`, `feedback_select`, and
  `feedback_fifo_valid` refine `SpraySpec`'s abstract penalty queue.
- [Path](Proof/Spray/Path.lean) and [Channels](Proof/Spray/Channels.lean)
  prove `candidate_count`, `ecmp_rank`, `choice_to_rank`, `decode_path_links`,
  and `collect_pair_forward_hops` cover every canonical equal-cost path and
  union channel.
- [Admit](Proof/Spray/Admit.lean) covers config validation, fabric shape
  checks, Go-Back-N RoCE refusal, checkpoint cut consistency, strictly sorted
  live packet choices, and binary-search lookup.
- [Premises](Proof/Spray/Premises.lean) derives the wiring and penalty-queue
  assumptions of these theorems from finite checks, which the witness applies
  to the tables and the checkpoint of real runs.
- [Guard](Proof/Spray/Guard.lean) proves step-for-step agreement between
  LeanGuard's `LeanGuard.Days.Spray` checker (`days_mechanisms_check spray`)
  and `SpraySpec`.

CI checks real Scalar runs through [the witness](Proof/Spray/Witness.lean)
and `tests/spray_witness.rs`, covering non-power-of-two fanout (`k=6` FatTree
`m=9` over 2 full epochs and Rail `psws=3`), all-paths-penalized feedback
saturation bypass, Selective RoCE retry across an unedited checkpoint cut,
negative corrupted captures, and LeanGuard CLI checks. Run
`./proofs/mutate-spray.sh` for the semantic mutations. The
[ledger](Proof/Spray/ASSUMPTIONS.md) lists caller bindings and boundaries.
## INT-based HPCC

The [HPCC specification](Proof/Hpcc/Spec.lean) models Li et al. (ACM
SIGCOMM 2019, §§3.1–3.2, Eqs. 1–4, Algorithm 1 aggregate-window variant)
with exact Q32.32 integer arithmetic and documented Days differences.
The HPCC roots in [Proof/Time/roots.d/R30](Proof/Time/roots.d/R30) extract
`days_executor::hpcc`, `days_executor::scalar::hpcc`, and
`days_executor::validate::hpcc` in the shared `Time` extraction group.

- [Arith](Proof/Hpcc/Arith.lean) refines every pure arithmetic helper,
  including the 32-step restoring-division loop in `mul_div_floor_q32`,
  `link_util_q32`, `ewma_q32`, and `compute_wind`.
- [Int](Proof/Hpcc/Int.lean) refines switch egress stamping, sample
  reconstruction, staleness checks, and strictly sorted `live_int` and
  sender-history table operations.
- [Control](Proof/Hpcc/Control.lean) refines `initial_control_state`,
  `valid_control_state`, and `on_ack` across all regimes (seeding,
  path-length reseed, stale no-op, same-tick skip, first-hop tie-break,
  fast ACK, and full-RTT ACK) and proves `HpccSpec.validState`
  preservation.
- [Host](Proof/Hpcc/Host.lean) and [Admit](Proof/Hpcc/Admit.lean) refine
  the scalar host/switch steps and checkpoint admission rules.
- [SenderSpec](Proof/Hpcc/SenderSpec.lean) defines the steps of the sender
  and lists its differences from the authors' ns-3 code. The next packet leaves
  when the time of a full packet at the present rate has passed since the last
  one (`Sender.turn`). A scheduled tick never moves, and lies at most one base
  RTT ahead. [SenderLaws](Proof/Hpcc/SenderLaws.lean) proves that a tick sends
  only if the turn has come, and that two packets are at least one pacing
  interval apart.

CI runs [the HPCC witness test](../tests/hpcc_witness.rs) and
[CheckHpcc.lean](CheckHpcc.lean) against six real Scalar ACK steps and
switch `live_int` cuts from `configs/roce/hpcc_int.toml` (`Proof/Hpcc/Witness.lean`).
See the [assumption ledger](Proof/Hpcc/ASSUMPTIONS.md) for boundary
obligations and the `LeanGuard.Days.Roce` scope boundary. Run
`./proofs/mutate-hpcc.sh` for the semantic mutation tests.

## Register a proof group

Create `proofs/Proof/<Group>/` with the Lean modules, assumption ledger
and a `group.toml`. Only the group's tests need to live elsewhere. For
example, a group extracting a new `days` entry could use this manifest.

```toml
crate = "days-sh"
imports = ["Proof.Example.Witness"]
checks = [
  { test = "example_witness", expect = ["PASS 3 examples"] },
]
results = [
  "ExampleProof.step_refines",
  "ExampleWitness.applies",
]
```

- For a new extraction, put the Cargo package name on the first line
  of `roots` and one entry on each subsequent line. Plain paths start at `crate::`. See
  [Endpoints](Proof/Endpoints/roots) for explicit Charon selectors.
  Add row-specific entries in `roots.d/<row>`; fragments are read in
  sorted filename order after `roots`, with duplicate entries removed.
  Run `./proofs/extract.sh` to generate the Lean files. Generated files
  are never committed. [Time](Proof/Time/group.toml) and
  [Endpoints](Proof/Endpoints/group.toml) use `types = "RawTypes"` so a
  handwritten `Types.lean` can wrap each generated file.
  If an existing extraction supplies the types and functions, omit both
  `crate` and `roots`, as in [Queue](Proof/Queue/group.toml).
- List the modules that transitively import every proof in the group.
  List each published theorem once by its full Lean name in `results`.
  `groups.py generate` refuses a name that no source under `Proof/` declares.
- Put ignored Rust integration tests in `tests/` and new standalone Lean
  adapters alongside the tests. Each `test` selects a Cargo test target.
  Use `lib` for an exact ignored unit test as in [Shortest](Proof/Shortest/group.toml).
  Every `expect` pattern must match a whole output line. Pin the positive
  count from the live run. [Pfc](Proof/Pfc/group.toml) also shows a
  `lean` check, run relative to `proofs/`. Use `checks = []` when another
  group runs the shared witness.

`./proofs/check.sh` visits groups in directory name order and runs checks
in manifest order. It regenerates the ignored `Proof/Result.lean` imports
and `Audit.lean` from the manifests and [audit template](Audit.lean.in)
before scanning and building. For interactive Lean work, run
`./proofs/extract.sh` and `(cd proofs && python3 -I groups.py generate)`
before building to generate the extraction and registration files.
Run `python3 -I proofs/test_groups.py` to test registration in isolation.

`./proofs/mutate-all.py RESULTS --slots 6` runs the planted errors of all `mutate-*.sh`, six at a time
and each in a process of its own, and writes one result file for each into the folder `RESULTS`. A
second call goes on where the first one stopped. The checkout must be clean, with
`proofs/.lake/packages` and `proofs/target/bin` in place. Run `python3 -I proofs/test_mutate_all.py`
to test the script itself.

Two steps run in parallel. `extract.sh` translates Time in the background
while it extracts the other groups. After the build, `check.sh` runs the
axiom audit, the witness checks and the kernel replay side by side, waits
for all three and prints their logs one after the other. It names each part
that failed and then fails itself.

## Reproduce

Use Python 3.11 or newer, Git, rustup, elan, jq, ripgrep and a C/C++ build environment. Building
the extraction tools also needs opam, GNU Make, m4, rsync, pkg-config and
GMP headers. See the [Ubuntu job](../.github/workflows/leanguard.yml) for
the packages. On macOS put Homebrew’s GNU Make directory first on `PATH`
with `export PATH="$(brew --prefix make)/libexec/gnubin:$PATH"`.

From the repository root, install the pinned compilers and build the tools
once. [The installer](build-tools.sh) creates a temporary opam switch and
places three binaries in `proofs/target/bin`. With matching tools already
on `PATH`, the build step is optional.

```sh
(cd proofs && rustup toolchain install --no-self-update && lean --version)
./proofs/build-tools.sh
./proofs/cache.sh
```

Run this check before every merge. CI runs it only when it is started by hand.

```sh
./proofs/check.sh
```

If local Lean build products exist, the check runs in a temporary copy
of the tracked and unignored sources. It shares the installed tools
and third-party packages. The check leaves development builds untouched.
Run `./proofs/mutate-time.sh` and `./proofs/mutate-pfc.sh` separately for
the link and PFC sensitivity tests.

The check runs [boundary cases](TestControl.lean) and explicitly enables
the PFC witness tests skipped by the default matrix. The
[control test](../tests/pfc_control.rs) replays Scalar checkpoints and sends the observed
control arrivals to [Lean](CheckControl.lean) for comparison. The inputs
come from the pre-state and the incoming event. The checks include
controller sets, the release of the class and the entire ordered child list.
The same test target supplies a [FIFO checkpoint](CheckInFlight.lean)
with a pending PAUSE and an in-flight data frame. The witness pins the
service start, arrival, busy times and monitor fields to the run.
The [reception check](CheckReception.lean) reads both owner types.
[Admission](CheckValidated.lean) uses a fresh image and a cut with
traffic still in flight. The [switch](CheckSwitchRole.lean) captures exercise
threshold changes and service past a paused packet.

The check runs Charon on the locked `days-executor` and `days` libraries
in this checkout, with default features and checked arithmetic. Aeneas
translates each registered set of roots. The [Rail roots](Proof/Rail/roots)
include the NVLink lowering, whose proofs live in [Nvlink](Proof/Nvlink).
The check rejects translation errors and external templates.

Time and Endpoints both extract the four collective enums, `RendezvousTask`,
`RoceCongestionControl` and `GeneratorStatus` from `executor/src/image.rs`
and `EventKind` from `executor/src/event.rs`. Seeded and Endpoints both extract
`RoutingSkew` from `executor/src/seeded_matrix.rs`. Aeneas gives their
discriminant instances the same Lean names. [The extraction check](share-types.py)
compares each pair of fresh declarations by Rust path, source start,
representation (including the explicit values 0, 6 and 7 for `RendezvousTask`)
and ordered fieldless variants. It rejects any disagreement or unsupported
syntax, then replaces only those nine Endpoints definitions with aliases of
the executor types and exports their constructors under the alias, so the
compiler's matches resolve.
An executor group that also extracts a stage identity shares the same four
collective enums and `RendezvousTask` with Time. For the release predicate
it also shares `StagePredecessors` after a byte comparison of the complete generated enum
and its `FlowId` payload definition, including source spans. Each linked
file records the SHA-256 of its own raw Aeneas output.

The check extracts fresh Lean before building. When Rust changes, run
`./proofs/extract.sh` to refresh the generated files and rerun the check.
Generated files are never committed or edited by hand.

The translation assumes the pinned tools and Aeneas’s Lean library.
The [Time](Proof/Time/Types.lean) and [Endpoints](Proof/Endpoints/Types.lean)
wrappers give the name `TryFromIntError` to the single field Aeneas returns
for this Rust type. [Rust source hashes](rust-library.sha256)
pin the conversion, error type and option implementations. The proof uses
the [Days Lean package](../lean/lakefile.lean) directly. Its default build
does not require the proof toolchain.

The check scans for proof holes, checks that every module under `Proof/`
is imported and traverses the kernel dependencies of all imported project
declarations, including unused and private ones. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. A fresh Lean kernel replays
the import graph rooted at `Proof.Result`. This checks Lean proofs under
the stated translation assumptions. Native compilation and allocation are
outside the theorem statements.
