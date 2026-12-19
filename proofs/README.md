# Rust protocol proofs

[Packets & Events, “Time and order”](../docs/content/docs/components/packet.mdx#time-and-order)
specifies the link formula, event ordering and payload IDs. The Time group checks
the Rust entries in [roots](Proof/Time/roots) against the live Days Lean
libraries. [Audit.lean](Audit.lean) lists the 75 selected results carried over
from the protocol campaign at `97493f6f`.

- [Link](Proof/Time/Link.lean) and [Channel](Proof/Time/Channel.lean) relate
  checked integer arithmetic, error precedence and channel bounds to
  [DaysExecutor.Image](../lean/DaysExecutor/Image.lean).
- [Key](Proof/Time/Key.lean) and [Dispatch](Proof/Time/Dispatch.lean) cover
  phases, order, identifiers, handler selection and child insertion. They use
  [Event](../lean/DaysExecutor/Event.lean), [Transition](../lean/DaysExecutor/Transition.lean)
  and [link replay](../lean/LeanGuard/Days/LinkReplay.lean).
- [Emission](Proof/Time/Emit.lean) and [service](Proof/Time/Service.lean)
  compose operations in Lean. Their [obligations](Proof/Time/Obligations.lean)
  and [certificate results](Proof/Time/Certificate.lean) are conditional on the
  supplied state, lookups and correspondence to emitted children. The complete
  host and switch handlers, scheduling refinement and GPU kernels remain
  outside this extraction.

[PFC control reception](Proof/Pfc/Control.lean) specifies one resolved
control arrival at a host or switch egress. It computes the pause state,
local wakeup, sender restarts and ordered children from the documented Days
semantics. The file lists its sources and inputs. The audit also checks
33 results for this step.

- [Controllers](Proof/Pfc/Controllers.lean) proves idempotent assignment,
  final release and first eligible wakeup. [Certificate](Proof/Pfc/Certificate.lean)
  characterizes acceptance of the typed LeanGuard control row, including
  the prior key and controller list when replaying it.
- [Restart](Proof/Pfc/Restart.lean) proves the least strictly later grid
  tick and the RoCE sender update on an unfinished pause-parked pair.
  [Order](Proof/Pfc/Order.lean) accounts for each armed timer, the ready
  token, origin numbers and 64-bit bounds.
- [Terminal](Proof/Pfc/Terminal.lean) separates the frame from service
  packets and timer tokens using the image's packet identities. For an
  executor result with the specified children and wire copies this proves
  `OutOfBandChildrenValid`.
- [Emission](Proof/Pfc/Emission.lean) constructs the Rust headers and
  proves when the extracted phase and child insertion operations can append
  the exact stream, including the cursor update and LeanGuard origin check.
  It requires a matching parent and cursor, bounded payloads and positive
  pacing intervals.

[Switch control reception](Proof/Pfc/Receive.lean) adds 15 audited results.
The Time extraction includes the [shipped switch step](../executor/src/scalar/pfc.rs)
so it shares the event types and insertion code. `receive_refines` proves
the controller edit and ordered record, terminal payload, pending state and
exact child writes, including origin exhaustion. [Indexed selection](Proof/Pfc/Index.lean)
and [physical search](Proof/Pfc/Scan.lean) agree on the first eligible waiter.
The proof assumes the resolved frame, matching local state and strictly
increasing controller IDs. Class lookup must succeed with the correct class
for every queued payload. A FIFO index, when present, must reflect the
queue. The proof needs room for one more controller and one more child.

The host implementation, persistent storage and cache maintenance, packet
lookup, control generation, admission and complete trace replay remain open.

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

## Reproduce

Use Git, rustup, elan, jq, ripgrep and a C/C++ build environment. Building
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

Run the same check as CI on every change.

```sh
./proofs/check.sh
```

The check runs [boundary cases](TestControl.lean) and explicitly enables
the [Rust integration test](../tests/pfc_control.rs) that the default
matrix skips. The test replays Scalar checkpoints and sends the observed
control arrivals to [Lean](CheckControl.lean) for comparison. The inputs
come from the pre-state and the incoming event. The checks include
controller sets, sender restarts and the entire ordered child list.

The check runs Charon on the locked `days-executor` and `days` libraries
in this checkout, with default features and checked arithmetic. Aeneas
translates the [Time](Proof/Time/roots), [Endpoints](Proof/Endpoints/roots)
and [Shortest](Proof/Shortest/roots)
roots. The check rejects translation errors and external templates and
requires byte-for-byte matches for each group's generated types and
functions, including source locations. When the Rust sources move or
change, run `./proofs/extract.sh --write`, inspect the diffs and rerun
the check. Never edit generated Lean by hand.

The translation assumes the pinned tools and Aeneas’s Lean library.
[Types.lean](Proof/Time/Types.lean) gives the name `TryFromIntError` to the
single field Aeneas returns for this Rust type. [Rust source hashes](rust-library.sha256)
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
