# Protective Load Balancing (R29)

[Spec](Spec.lean) follows Falcon Networking Transport Protocol Specification 1.2.0,
§10.4. [Examples](Examples.lean) and [BRANCHES](BRANCHES.md) record the worked
cases and their audit. [Registration](group.toml) lists the results. The Rust
functions are extracted with Time through [R29](../Time/roots.d/R29).

## What is proved

- [Step](Step.lean) proves that `config_valid` and `state_valid` agree with the
  specification. For a valid state, an old window of at most `2^48` in Q16.16
  and fewer than `2^64 - 1` moves, `compute_plb` succeeds and returns exactly
  `PlbSpec.computePlb`. In a run from the initial state each move requires a
  newly acknowledged packet. `run_refines` gives the corresponding run result.
- [Admit](Admit.lean) relates `accept` to `PlbSpec.accept` and proves rejection
  of a host outside the table. `labelled_row_valid` derives the two state
  premises of the step from per-flow validation. The row has distinct slots,
  no spray feedback FIFO and a zero spray ordinal.
- [Swift](../Swift/Plb.lean) proves that `swift::plb_event` takes the new
  frontier and smoothed delay, the pre-update target and the smaller old
  window. It skips stale and final replies and resource NACKs. The old window
  bound follows from the Swift invariant. [Feedback](Feedback.lean) composes
  the extracted Swift reply, event and counter functions into
  `PlbSpec.onFeedback`, including the old and new retransmission timers.
- [Source](Source.lean) gives the exact arguments to the flow and packet
  stores. `plb_ack` writes the new counters back into the selected row,
  preserving the packet store and returning a plain neighbor unchanged.
  For a fresh payload the source passes the label of the current move count
  to insertion. For a previously labelled payload it keeps the existing entry.
- [Label](Label.lean) proves the label and feedback hashes for all words.
  [Path](Path.lean) relates the labelled branch of `SprayFlowState::path`
  to `path_of_label` and to the links of the specification in both directions.
  `covered` places all such hops in the channels computed for the pair.
  [Pack](Pack.lean) proves that `label_in` reads what `with_label` wrote
  and that all other bits stay unchanged.
- [Guard](Guard.lean) relates the executable PLB replay's counter update,
  label hash and switch sequence to the same specification. Its input is
  the observed Swift sample. CSV parsing, pairing replies with data and
  constructing a certificate are tested separately.

## What the caller supplies

- The caller of `accept` supplies the delay-target capability. The Swift
  profile sets it for a Swift sender. The compiler parses the PLB table and
  supplies the parameters, semantic seed, directional keys and host mapping.
  Tests cover parsing, ordering and seed compatibility. The parsing code
  and the complete lowering pass are outside these theorems.
- [Spray](../Spray/ASSUMPTIONS.md) supplies `ParamsMatch` and `FabricWired`.
  Each link table entry must join the nodes named by its index. `PairMatch`
  makes dense host slots and semantic host IDs separate. The caller supplies
  a slot-to-ID function. Hashes use IDs, link lookup uses slots, and the
  specification names the endpoints by ID even with holes in the numbering.
- [Swift](../Swift/ASSUMPTIONS.md) supplies a standing sender, a matching
  scale table and a successful Swift reply. The step needs room for one more
  move. Bounding all future moves at a checkpoint is an outer validator check.
- The source equations assume successful store lookups. The broader dispatch
  and execution proofs must connect calls at the right events, choose the
  correct source-owned row, justify store persistence and disjointness, copy
  labels to replies and preserve them across channels and cuts. This includes
  keeping timeout and tick handling separate from the PLB update.
- Device code is outside the Rust extraction. The C++ tests compare the shared
  kernel arithmetic with Rust. Its products require fewer than `2^46` packets
  in one acknowledgment. Full-state tests cover Scalar, CPU, Metal and CUDA.

## Checks

[Witness](Witness.lean) checks the first move of [the shipped Swift
example](../../../configs/roce/plb.toml). [The Rust test](../../../tests/plb_witness.rs)
records the two validated cuts, the Swift generator, both directional keys,
link endpoints and the queues visited by a packet on each side of the move
and by both replies. The Lean kernel checks the wiring, keys, sender invariant,
table, event, move, next frame and packet paths. Both data packets visit the
same switches. Their replies use different cores, and both labels are live in
the later cut. [The adapter](../../../tests/CheckPlb.lean) requires the exact
capture. The test also corrupts seven fields separately.

`proofs/mutate-plb.sh` targets the arithmetic, hashes, path, packing, leaf
check, source update, move count at injection and feedback key. The related
Swift and Spray cases target event selection, delay sampling and a static
Go-back-N neighbor. The wave integrator runs these scripts.
