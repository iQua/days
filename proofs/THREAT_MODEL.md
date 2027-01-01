# Protocol proof threat model

A proof concerns the shipped Rust step named in the theorem. It applies
to **all admitted inputs** in that theorem's domain, however produced.
If a caller must supply a binding, invariant or callback contract, proving
that the caller does so remains a separate obligation. A trace alone
cannot establish that it came from a particular simulation.

## Trusted base

- Lean's kernel with `propext`, `Classical.choice` and `Quot.sound`.
- Charon and Aeneas, including their models of Rust core and std.
- The [shared-type check](share-types.py) identifies the compiler's
  four collective enums, `RendezvousTask`, `RoutingSkew`, `RoceCongestionControl`,
  `GeneratorStatus` and `EventKind` with the executor's after
  comparing both extractions. The independent validator extraction
  also uses the four collective enums and the same `RendezvousTask` with
  discriminants 0, 6 and 7. Sharing `StagePredecessors` requires
  matching both same-crate declarations and the `FlowId` payload type.
  The Swift extraction similarly shares its byte-identical executor
  structs and enums with `Proof.Time.RawTypes`.
- The [Time](Proof/Time/Types.lean) and [Endpoints](Proof/Endpoints/Types.lean)
  wrappers name the single `IntErrorKind` field of `TryFromIntError`
  returned by Aeneas. [Source hashes](rust-library.sha256) pin the Rust
  error type and conversion. For Swift's optional PLB keys, Endpoints
  uses the logical discriminants `None` = 0 and `Some` = 1 in declaration
  order in the pinned `core/src/option.rs`.
- rustc for translation from Rust source to the executed binary.
- Where used, `num-bigint` implementing exact natural arithmetic (ℕ).
  `num-rational` is not trusted for WFQ: `DispatchProof.Rational.exact`
  proves the shipped WFQ arithmetic exact over the extracted source of
  that crate. Conversions and protocol decisions still require proof.
- The TCP ledger's nested `BTreeMap` implements two interfaces.
  `TcpProof.Ledger.MapContract` gives sorted, word-keyed segment
  queues with split, last removal, lookup, insertion, emptiness and
  lower bound. `TcpProof.Bank.Contract` gives construction, lookup,
  writeback, default insertion, emptiness and removal by flow.
  `TcpProof.MapModel.contract` and `TcpProof.Bank.Model.contract` prove
  both contracts satisfiable. The library and its adapters are trusted.
- Two hand-written files of Lean definitions for library items:
  `Proof/Time/TypesExternal.lean` and `Proof/Time/FunsExternal.lean`.
  `extract.sh` accepts exactly these two and rejects any `days_executor`
  item among them. They add no axiom. `tests/library_models.rs` runs the
  models of these types against the real types on random
  operation sequences, which samples this trust without proving it.

  | Library type | Model | Operations |
  |---|---|---|
  | `VecDeque` | its contents, and a wrap point of which nothing is known | `push_back`, `push_front`, `pop_front`, `front`, `remove`, `insert`, `len`, `as_slices`, `clone`, `default` |
  | `BTreeMap`, its iterators | its entries in ascending key order | `new`, `default`, `get`, `get_mut`, `insert`, `remove`, `split_off`, `pop_last`, `len`, `is_empty`, `into_values`, `clone`, `entry` with `or_default`, `range` from a key, `next` |
  | `BTreeSet`, its iterators | its elements in ascending order | `new`, `default`, `insert`, `remove`, `contains`, `len`, `iter`, `range` from an element, `next`, `clone` |
  | `Box<[T]>`, `Vec`, slices | Aeneas's slices and vectors | `Box` `default` and `clone`, `Vec::default`, `Vec::append`, `Vec::clear`, `Vec::pop`, `Vec::truncate`, `first`, `slice::from_ref`, `into_boxed_slice`, `sort_unstable`, `sort_unstable_by_key` |
  | `num_bigint::BigUint` | a natural number | `+`, `*`, `-`, `/`, `%`, comparison, `clone`, conversion from words, zero, one, parity, `gcd`, `lcm`, `num-integer` division, `is_multiple_of` |

  From core, they define equality and `Debug` of `Option`, comparison
  and `Debug` of pairs, equality and `reverse` of `Ordering`,
  `Option::flatten`, `Option::as_mut`, `?` on `None`, the bounds of
  `RangeFrom`, `usize::saturating_mul`, `u64::trailing_zeros` and
  `mem::take`. `sort_unstable` keeps equal
  elements in order here, which the library does not promise. It is
  sound only where equal elements are identical, as for words.
  `sort_unstable_by_key` returns the same elements in ascending order of
  their keys, and leaves the order of equal keys open. `Debug` output
  and the parsing of a `BigUint` are not modelled. No extracted function
  uses either result. The random test does not call `BigUint`'s
  identities, parity, `clone`, `partial_cmp`, conversion from `u8`, `lcm`,
  `is_multiple_of` or `num-integer` division, the equality of `Option`, `Ordering` and
  pairs, the pairs' `<` and `<=`, `reverse`, `flatten`, `?`,
  `Vec::clear`, `into_boxed_slice`, `mem::take` or the `new` and
  `default` functions.
- The theorems about the loop of a multicore worker (`RoundProof.Pushes`)
  assume that a push on the standard library's `BinaryHeap` that returns has
  added its element, also when the heap has more than 512 events. For the
  serial engine the contract of the heap has this only up to 512 events.
- For the multicore engine, the threads and channels of `crossbeam`, and the
  code that connects them to the loops of the workers and the coordinator
  (`executor/src/cpu/pool.rs` and parts of `executor/src/cpu.rs`), also where it
  gives each worker the slots and shares of its processes. They are read,
  not proved. The [ledger](Proof/Round/ASSUMPTIONS.md) says what is assumed of them.
- The specifications. Review their cited standards, papers and Days
  semantics, especially the documented differences from each standard.

## Boundaries

Workload generation, seed generation, `rand` behind `Draws`, parsing
and serialization (including TOML, serde, JSON and CSV), the CLI, file
handling and diagnostics lie outside the claim. The sampler still has
to satisfy its endpoint contract on every permitted draw stream.

The multicore CPU engine is proved to return the result of the serial engine,
within the limits of its row below. The device interfaces and the Metal and
CUDA kernels are not proved. Complete-state comparisons with Scalar test the
CPU, Metal and CUDA engines. The F1–F5 scheduling theorems hold for a run of the shipped
Scalar driver that returns without an error, with its nine handlers, under
the premises of [Scalar dispatch](Proof/Dispatch/ASSUMPTIONS.md).
CPU-1 and CPU-16 exercise the same backend.

## Rows and assumptions

- [Constant sources](Proof/Source/ASSUMPTIONS.md) have zero known
  counterexamples for the arrival step, host injection position,
  admission, remaining packet count, lowering and LeanGuard replay.
  The handlers' lookups, order of effects and construction of the fresh
  source in the lowering loop are reviewed wiring.
- [DCQCN on RoCE queue pairs](Proof/Dcqcn/ASSUMPTIONS.md) has zero known
  counterexamples within the stated domain. The proofs cover rate cuts,
  timer advancement, feedback, settlement, preservation of valid states
  and replay of typed controller rows. Agreement with individual timer
  firings assumes calls in time order and the documented order for ties.
  Parsing and the association of a controller row with its queue pair
  are checked separately.
- [Credit flow control](Proof/Credit/ASSUMPTIONS.md) has zero known
  counterexamples to the credit lowering, admission and import checks,
  the arrival, preview, service, release, publication and return steps
  at hosts and switches, and per-link conservation of the grant at every
  local transition. Decision 1055 refuses a credited TailDrop queue whose
  total grantable bytes exceed `u64::MAX` (LOW, one admission refusal).
  The step results need positive sizes and units, distinct payloads,
  representable cursors, times and tracker sums, and the reviewed handler
  bindings of the extracted callbacks. Scalar dispatch, below, covers
  the composition into a run. Progress is not proved.
- [DRR and WRR](Proof/RoundRobin/ASSUMPTIONS.md) have zero known
  counterexamples to the local schedule, selection, physical removal,
  drain and observation results. The inputs include admitted imported
  states. The proofs require positive shares and sizes, valid shapes,
  a DRR frame bound, distinct payloads and the PFC queue, descriptor
  and buffer contracts. The caller supplies the packet-store and route
  bindings. Establishing admission, outer dispatch, credit decisions
  and complete histories remains outside this result.
- [Queue admission](Proof/Queue/ASSUMPTIONS.md) has zero known
  counterexamples for the tail-drop and ECN-ramp decisions, the policy
  check, SplitMix64, LeanGuard's AQM decision, the switch arrival step
  with and without a PFC monitor, head service, the AQM row, plain host
  service, the run's 128-bit totals, the CE write, the retained
  descriptors, the arrival and departure rows and the FIFO rows. The ramp
  results need a validated policy, and the queue trait must behave as a
  sequence. The record sink's tables must behave as finite maps and
  sequences, and the scheduler rows of other disciplines belong to their
  rows. In Full, a repeated observation must describe a compatible copy.
  The merge keeps any intact data and joins CE in either order. It rejects
  other copies without changing the retained descriptor.
- [ECN at departure](Proof/Departure/ASSUMPTIONS.md) covers capacity on
  arrival, the choice of sampling point, the selected payload's draw,
  the outgoing mark and the service record on a successful call. The
  caller must select the packet and supply the remaining data charge
  within an admitted ramp's capacity. The resident update assumes a
  valid packet store containing the selected descriptor.
- [Packet trimming](Proof/Trim/ASSUMPTIONS.md) covers refusal given
  scenario facts, high admission and service, the shortened descriptor,
  accounting, the receiver response, targeted repair and path penalty.
  It assumes consistent image and store lookups, a correct waiting charge,
  a representable trim count, and the selective and spray invariants.
  The image scan is tested on a live witness. The surrounding handlers,
  complete runs, device code and a two-queue certificate are outside
  these step proofs.
- [Scalar future-event list](Proof/Fel/ASSUMPTIONS.md) has zero known
  counterexamples to the extracted loader, insertion, promotion, bucket
  updates, peek, minimum pop and cancellation refinements. The proofs
  require the heap, map, iterator, allocation and bit-scan contracts.
  The extracted radix pull establishes the partition and cache
  equations, and the extracted export returns every pending event in key order,
  under contracts of single library calls (reservation, truncate, heapify, sort).
  Scalar dispatch, below, covers the caller.
- [Scalar dispatch](Proof/Dispatch/ASSUMPTIONS.md) recovers the actual
  callback sequence from a successful return of the extracted driver.
  For a run that returns without an error, `whole_run` proves that it is
  an execution of the scheduling model with the nine shipped handlers, whichever
  protocols of Scalar the image has, and that the summary counters, the recorded
  packets, the departures and the arrivals are those of the model.
  `Screened.residents` proves the same for the packets that a later run
  needs. The first page of that file lists every premise and what
  guarantees it: an extracted validator check, a check that review joins to
  the premise, the scenario compiler, a contract of a library container or
  the memory, or a size limit of the proof. `run_on_spec` and `swift_run_on_spec`
  prove that each step of the run has a row of its protocol's specification.
  A row names its event and fixes the state, the events and the cancelled timer
  (`Proof/Dispatch/ASSUMPTIONS.md` says what is fixed elsewhere). For the wake-ups and times of a switch and for the records of a step
  it is the model of the shipped handlers that fixes them, not a specification.
  `accepted_run`, `accepted_on_spec`, `accepted_swift_on_spec` and `accepted_spraying_on_spec`
  state these theorems for an image that passed the checks of the validator (`Accepted`).
  [Accept](Proof/Accept/ASSUMPTIONS.md) lists the facts that only review or the compiler gives.
  Not covered are a run that returns an error, whether a run returns, the step from the final state to the `RunResult`, and the trace rows of
  the schedulers, the ECN queues and the transports. The extraction has
  debug assertions on, so a release build that would fail one is not covered.
- [The multicore engine](Proof/Round/ASSUMPTIONS.md) returns the result of the
  serial engine (`same_result`). The theorem takes an image that passed the checks
  of the validator (`Accepted`), a serial run and a multicore run, both to the stop
  of the image and in `Summary` mode. If both return without an error, their two
  `RunResult`s are equal, in each field and in the order of each list. The number
  of workers and the order in which messages of different threads arrive do not matter.
  The proof uses the groups [Local](Proof/Local/ASSUMPTIONS.md), for the event handlers,
  and [Horizon](Proof/Horizon/ASSUMPTIONS.md), for the end of each round.
  Not covered are a run that returns an error, whether a run returns, the result in `Full`
  mode, a run that ends before the stop of the image, a run over several partitions,
  and the hooks for a viewer. A release build that would fail a debug assertion is
  not covered here either.
- [Packet store and residency](Proof/PacketStore/ASSUMPTIONS.md) has zero
  known counterexamples for the shipped packet store (association list,
  open-addressing slab with backward-shift deletion, promotion and release)
  as a finite map from `new`, and for entering, starting, finishing and
  dropping a resident packet. Writes through `get_mut` must keep the
  payload, and a store holds at most `2^30` packets.
- [Strict priority](Proof/Sp/ASSUMPTIONS.md) has zero known
  counterexamples to the local order, admission, service and typed
  observation statements. The caller binds immutable descriptors,
  validated routes and positions, sequence operations, current PFC
  state and the same egress throughout a step. A split-priority flow
  must pass the reverse-egress check for the kind-free SP projection.
  Credit grants, scheduler dispatch and complete trace joins remain
  separate obligations.
- [WFQ](Proof/Wfq/ASSUMPTIONS.md) has zero known counterexamples to
  the exact clock, admission, service, records and bypass-history
  results. They require consistent descriptors, positive weights and
  denominators, a complete ordered inventory, valid class counts,
  monotone times, key-preserving map operations, successful allocation
  and the stated arithmetic and queue contracts. The proofs check the
  arithmetic ranges. Dispatch, route enumeration, the credit grant,
  serialization and full-trace composition remain outside the claim.
  Metal and CUDA refusal is tested.
- [TCP](Proof/Tcp/ASSUMPTIONS.md) has zero known counterexamples for
  Reno, NewReno, CUBIC and DCTCP, RTO estimation, canonical receive merge,
  ledger import and updates, admission, sender and receiver actions,
  retries, ordered bursts, timer replacement and retirement, or the
  per-flow attempt and installation bounds. The proofs require the
  validated byte and controller domains, the map contracts above,
  consistent table and iterator bindings, reserved host counters and
  the stated packet and queue callbacks. The bounds use ordered
  delivery, one opening and positive serial final-link service.
  Stage activation and physical timer removal belong to the executor.
  Decision 1111 adds one LOW admission refusal for edited checkpoints.
  An unreleased TCP stage cannot have a pending imported ACK at its
  sender. Release and a credited ACK could otherwise install two
  timers against one instant. No producer has sent data for that stage.
  DCTCP additionally requires the validated observation interval and
  matching sender and receiver profile. The host binds the immutable
  profile to the corresponding data and ACK handlers. The proof covers
  the endpoint check and its route error. It checks that admission
  selects the sender's mode, the ACK step preserves
  it, and the recorded input carries ECE only on a DCTCP advance. It covers
  the fixed-point response including imported cuts. The 40-column log
  lacks the DCTCP fields.
  LeanGuard's `TcpEventLog` agrees on typed Reno and CUBIC records with
  positive times and canonical keys in a continuous fresh history.
  The outer bindings, CSV and the separate packet checker lie outside
  this replay claim.
- [Link timing](Proof/Time/ASSUMPTIONS.md) covers serialization, delay,
  arrival and checked errors. Replay needs the same descriptor and
  channel inputs. There are zero known counterexamples in this domain.
- [RoCE queue pairs](Proof/Roce/ASSUMPTIONS.md) cover opening, local
  admission, pacing, DATA, ACK/NACK, timeout, settlement and the
  transport inputs to PFC. There are zero known counterexamples in
  this domain. The caller binds the owner, flow, descriptor, class,
  controller and live inventory. Successful effects require space for
  the checked words and children. Timer and wake bounds use ordered,
  nonduplicating delivery, queue effects and route counts. Physical
  cancellation, stage release, complete histories and progress are
  separate obligations. The DCQCN feedback and settlement proofs
  require a valid configuration and alpha in the unit interval.
- [RoCE selective recovery](Proof/Selective/ASSUMPTIONS.md) covers
  circular bitmap projection without aliasing across wrap-arounds,
  out-of-order placement, contiguous byte-frontier credit-once
  publication (including short tails), trigger-relative SACK anchors,
  OR-only positive acknowledgment, targeted single-ordinal NACK,
  generation-tagged timeout suppression and enumeration, retry
  exhaustion, checkpoint admission, and LeanGuard step agreement
  (decision 1110) against Ultra Ethernet 1.0.2 RUD. There are zero
  known counterexamples in this domain. Host lookups, child emission
  dispatch, CSV decoding, complete-history joins and GPU kernels lie
  outside the Rust proof; Metal and CUDA parity is checked by
  complete-state identity.
- [Swift delay-based congestion control](Proof/Swift/ASSUMPTIONS.md)
  has zero known counterexamples for exact Q16.16 arithmetic, 56-bit
  wire timestamp and 5-bit receiver-level packing, config-time 130-entry
  integer square-root scaling tables, bounded circular receiver resource
  pools and FIFO drains, dual-window (`fcwnd`/`ncwnd`) feedback,
  `SwiftResourceNack`, sub-unity inter-packet-gap pacing, timeouts,
  PFC pause/resume, and image/cut validation (`Validate.lean`).
  The proofs require caller-supplied scale tables built from the sender's
  bounds and host-handler wiring for counter/FEL/queue updates.
  [LeanGuardBridge](Proof/Swift/LeanGuardBridge.lean) documents that
  `RoceEventLog` is scoped to `dcqcn`/`none` and excludes Swift CC and
  `SwiftResourceNack`, while `AqmEventLog`, `TailDropEventLog`,
  `LinkReplay` and `EcmpEventLog` classify Swift data/feedback packets
  with split priorities. CPU, Metal and CUDA backends are verified by
  complete-state byte-identity tests.
- [INT-based HPCC](Proof/Hpcc/ASSUMPTIONS.md) has zero known
  counterexamples for Q32.32 fixed-point arithmetic (including exact
  32-bit restoring division in `mul_div_floor_q32`), single-link
  utilization, EWMA smoothing, window/rate computation, switch egress
  INT stamping, sample reconstruction, staleness detection, sorted
  `live_int` and sender-history tables, full `on_ack` refinement and
  invariant preservation, host pacing/receive/feedback/timeout steps,
  switch INT drop/dequeue lifecycle, and configuration/state/table
  admission. The outer host/switch handlers and full-image validator
  must pass the validated route, matching sender history, sorted
  `live_int`, and first-hop flag. `LeanGuard.Days.Roce` remains scoped
  to fixed-rate and DCQCN CE-echo rows; real HPCC runs are certified
  by `CheckHpcc.lean` and `Proof/Hpcc/Witness.lean`. Metal and CUDA
  kernels are checked by five-backend byte-identity tests.
- [PFC](Proof/Pfc/ASSUMPTIONS.md) has zero known counterexamples to
  the admission and port statements. They require complete image
  enumerations, consistent queue and store views, ordinary transport
  and scheduling inputs, and delivery of the same events and descriptors.
  The static dependency check gives no runtime progress guarantee.
  The typed row results do not authenticate a standalone log.
  LeanGuard's replay [chooses the same sender](Proof/Card/Guard.lean) for
  the network card of a host as the specification, if its record of who
  waits and what is paused is right. That the replay keeps this record
  right is not proved.
- [Distinct-source sampling and canonical flow sets](Proof/Endpoints/ASSUMPTIONS.md)
  have zero known counterexamples within their two theorem domains.
  They rely on unique host IDs, matching attachments, valid RoCE indices
  and the selected mode. Deriving the mode and final emission are separate.
- [Seeded all-to-all](Proof/Seeded/ASSUMPTIONS.md) has zero known
  counterexamples for the matrix, its receipts and its nonempty stages.
  The proof models reservations as an empty vector or a refusal. Stage
  construction, zero-send releases and collective IDs belong to the
  Collectives row.
- [Stage release and timers](Proof/Stage/ASSUMPTIONS.md) have zero known
  counterexamples for stage table and stream admission, dependency
  counters, ordered release batches, timer operations, the first RoCE
  tick and Full records. These results use faithful index and iterator
  reads, bounded frontiers, the matching generator and cause, and local
  storage and emission contracts. Successful batches preserve other
  slots, spend one cause per release and concatenate children in order.
  Dispatch and physical delivery are separate. The notification validator
  rejects an edited lead and lane whose sum would overflow a Full record.
- [Receiver clear-to-send](Proof/Rendezvous/ASSUMPTIONS.md) proves
  `options`, the per-row message builder, lowering, entry selection,
  both wait expansions and checked addition. `Stamp::flow` emits the
  specified transfer (including CTS direction, class, key and cursor)
  or the receiver's zero-byte timer using the extracted consumption
  constant and configured duration. The exit builder and folds of
  `send` and `receive` preserve misses and replace completions and
  receipts. `narrow` checks the final total and returns `Bytes` on overflow.
  These results assume ordered rows, faithful rank, locality, group,
  connection and exit lookups, valid indices, cursor and timer bounds,
  space for keys and an inbound sum covering every replaced receipt.
  Equivalent start constraints require earlier same-connection send
  dependencies. The equivalence of NCCL's counter machines
  (`Receiver.step`, `Sender.step`) with the predecessor lists remains
  unproved, though examples test it.

  We check `messages`, `expand` and `rewrite` by reading and tests.
  They select and sort rows, count copies, build and query the named
  exit map, reserve and replace flows, clear lists, pass the intermediate
  results between steps and store the final sum. The proof preserves
  the initial delay field. Scheduling it is outside this result.
  [Task identity](Proof/Stage/TaskIdentity.lean) uses a field-by-field
  copy between extractions. [Slot validation](Proof/Stage/Slots.lean)
  covers bounded join slices. Physical connection assembly and folding
  flows back into algorithm messages remain outside.
- [Collective stages](Proof/Collective/ASSUMPTIONS.md) have zero known
  counterexamples for one collective's layout, stage count and expansion:
  every stage's position, endpoints, chunk and in-collective predecessors;
  for admission, which accepts exactly the declarations that meet the
  documented rules, each with a key that is `Admitted` and denotes it; and
  for every flow descriptor's
  identity, nodes, priority and feedback class; and for the dependency
  rules, the cycle check and every root's and compute stage's entry waits
  against an admissible named plan, including unnamed collectives and set
  members. For ordinary plans group resolution accepts exactly when the
  named plan is admissible and every unnamed group follows it. A separate
  per-group rule covers receiver-only dependencies with CTS. Collective and compute
  identities, duplicate ordinals, the seeded and stream tables, the
  canonical flow order, stage joins, the single-server fold's names and the
  AICB and set declarations are covered too.
  The resolved group table, the seeded matrix, sorting, binary search, the
  name table, the seeded table's own admission and the configured hosts are
  boundary traits. The [dependency witness](Proof/Collective/DependencyWitness.lean)
  supplies a table satisfying the full contract and checks both seeded
  matrices and all 39 entry results. The proof allows up to `2^31` ranks
  and channels and requires each wait list's length plus `2^31` to be
  below `usize::MAX`.
  The executor's partition check accepts exactly the aggregates that form
  the specified partition; its map glue and the seeded-table check are tested.
- [SimAI ECMP](Proof/Rail/ASSUMPTIONS.md) has zero known counterexamples
  for rail admission, the fabric's cables and attachments, port ordinals,
  both PSW choices and each flow's links. Link IDs must be a function of
  the key, and the ordinal table must return the last count written. The
  next-hop order is SimAI's measured descending order. Descriptor fields
  other than the routes and the serving table handoff are outside it.
- [Double-tree AllReduce](Proof/Trees/ASSUMPTIONS.md) covers the topology
  tables, ordered transfers, resolved gates and indexed row and join checks.
  The host, name, ID and partition readers describe one consistent image.
  Release uses the actual counter predicate with one local completion per
  finished predecessor and bounded in-order receiver frontiers. The map
  traversal, transport updates and GPU programs are outside these theorems.
  The LeanGuard bridge covers scheduling and waits from a decoded
  declaration and reconstructs the indexed layout from the corresponding
  broadcast rows. The original group names and the ranks
  of a seeded group with no messages cannot be recovered from a checkpoint
  alone. The compiler retains the matrix certificate even in this case.
- [Recursive exchanges](Proof/Recursive/ASSUMPTIONS.md) cover the equal-block
  results, slot permutation, ordered transfers, predecessor storage,
  release at consistent cuts and the indexed validator decisions. Parsing
  and placement must pass the returned depth and slots unchanged. Host,
  carrier, ordinal and position lookups must describe the same image.
  An imported notification must fit its full duration even while blocked.
  Progress alone omits ungated roots. The declaration and message checks
  bind the intended parents. Map traversal, CSV decoding, transport event
  generation and GPU execution remain outside the schedule proofs.
- [Hierarchical AllReduce](Proof/Hierarchy/ASSUMPTIONS.md) covers the
  two-dimensional result, ordered compiler output, physical locality,
  exact payload, resolved joins, release at consistent cuts and the
  indexed import and checker decisions. The source wrapper supplies the
  physical rail width and copies the checked fields. Import checks the
  encoded width against the dense host IDs and the total number of
  hosts. It requires a common physical width across groups. It cannot
  recover a separate topology declaration. The host, generator,
  predecessor and position indexes must refer to the same image. Parsing,
  index construction, transport event generation and GPU code remain
  outside the proof.
- [Ring broadcast](Proof/Broadcast/ASSUMPTIONS.md) covers each stripe's
  symbolic source, ordered sends, relay and terminal waits, keyed
  records, gate counters and the indexed import and checker decisions.
  The input wrapper supplies the configured hosts, maps host IDs to
  ranks, normalizes the parent list and stores each checked inverse.
  The importer supplies the shared partition, lookup tables and
  transport checks. It can recover the order starting at the root.
  An image alone cannot reconstruct the original spelling of a cyclic
  order or the list of named parents. Parsing, building the indexes,
  transport events and device execution remain outside this proof.
- [Single-domain NVLS](Proof/Nvls/ASSUMPTIONS.md) covers symbolic
  AllReduce of every byte, head assignment, all-input gates, a single
  sender charge, recipient service, the indexed schedule and restart
  checks. The importer observes the active head cycle, the first
  stripe and the direct GPU links. Rounding can hide the configured
  packet size. Missing transport timestamps must permit one common
  release of the external waits per rank. The wrapper supplies the
  link and table lookups, timed parent maxima and the sequence of
  activated rows. Reachability of an arbitrary imported history, tensor
  arithmetic, hardware multicast contention and device execution are
  outside the proof.
- [NVLink](Proof/Nvlink/ASSUMPTIONS.md) has zero known counterexamples for
  locality, both message delays, the per-rank counts and per-host loads,
  every lane, lead and notify start, and the single-server ring fold.
  Tables must return the last value written and marking a flow must not
  change its message. Copying the results into generators and channels,
  the fold's names and the serving lane floors are glue outside it.
- [Fat-tree ECMP](Proof/FatTree/ASSUMPTIONS.md) has zero known
  counterexamples for the FatTree builder's admission, cables and hosts,
  the fat-tree classifier, each flow's semantic hash and selected path and
  its forward and feedback links. Graph reads must describe the switch
  graph, link IDs must be a function of the key, and the hash reader must
  return `generator_seed` of the flow's key. Descriptor fields other than
  the routes and the public table's key handling are outside it.
- [ShortestPath](Proof/Shortest/ASSUMPTIONS.md) has zero known
  counterexamples for published switch paths. Graph reads must describe
  the original topology. Any search or proposed label vector may be wrong.
  The proof covers the checked output, including minimum hop count and
  disconnection. Search success, tie order, worker scheduling and physical
  link encoding are outside it.
- [Per-packet spraying](Proof/Spray/ASSUMPTIONS.md) has zero known
  counterexamples for seeded hash folding, affine permutation bijectivity
  and per-epoch uniqueness, epoch-cache equivalence, feedback-mode FIFO
  expiration/penalization/skip/saturation laws, structured FatTree and
  SpectrumX Rail path decoding, union-channel completeness, Go-Back-N
  RoCE refusal, sorted live packet-choice lookup, and LeanGuard step
  agreement. Link-table physical wiring (`validate_fabric_links`),
  lowering table assembly, host/switch event wiring, and GPU kernels
  remain outside the symbolic Rust-to-Lean proof and are verified by
  multi-backend parity tests, real-run witnesses, and mutations.

## Known gaps

Counts are lower bounds. They count distinct examples or classes of edits,
not all possible inputs.

- **One known accepted import.** Full progress requires the notification
  lead plus its lane delay to fit in `u64`. An edited blocked notification
  with both at `2^63` ns passes validation and Summary but overflows in
  Full. Lowering takes the lead from a representable delay minus the
  lane, including when a serving floor lowers that lane. An unedited
  checkpoint preserves both constants. This limitation concerns only
  externally constructed images.
- The [PFC regression cases](../executor/tests/pfc_semantics)
  cover six earlier gaps in imported states. Validation now accounts
  for TCP retransmissions, late ACKs and split-priority feedback, and
  refuses unsafe pending control order, service events on control frames
  and a stopped RoCE sender with a reachable restart tick.
- **At least two invalid single logs accepted.** A consistent AQM
  whole-packet relabel can remove a required mark. A PFC control row can
  name a nonexistent controller and link. Further limits are a rewritten seed, unchecked
  start times, delays and packet classes, and missing joins, sender
  bindings or zero-send gates in isolated collective logs ([what each
  checker covers](../docs/content/docs/trust/checkers.mdx) says what each
  checker takes from the file). Witness
  modes check additional inputs.
- **One late collective refusal.** A fresh `[[collective]]` with one
  explicit channel over two or more ranks and the default
  `EqualRemainderLast` lowers, and the executor's validator then refuses
  it ("collective policy or phase is inconsistent with its algorithm").
  The docs require `UniformFloor` for any channels that emit stages, so
  the refusal is right but late (LOW, recorded, not fixed).
- **One fat-tree capture falsely refused.** A fresh custom graph with the
  k = 2 fat tree's cables and a host on an aggregation switch that routes
  no flow lowers and runs; LeanGuard's ECMP checker rejects its manifest
  because every host must attach to an edge switch.

## Verdicts

Regenerate the extraction and build the project's proofs from clean
sources for each verdict. `check.sh` does all of it. Before a merge it
runs locally on the exact tree of the pull request. In CI it runs only
when the LeanGuard workflow is started by hand. Cache only dependencies
and tools. Never reuse our proof results, build outputs or a previous
successful check. Real-run witnesses check the premises. Milestone
mutation tests change shipped semantics, regenerate the extraction and
require the affected proof to fail. Neither check enlarges a theorem's
domain.
