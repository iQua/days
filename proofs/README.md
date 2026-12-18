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

The PFC proofs start with the resolved frame, queue classes and parked
inventory. Proving that the Rust handlers compute this step, including
packet lookup, controller materialization and storage effects, remains open.
The row and origin checks do not establish full trace replay.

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

The check runs Charon on the locked `days-executor` library in this
checkout, with default features and checked arithmetic. Aeneas translates
the full selected graph. The check rejects external templates and requires
byte-for-byte matches for [RawTypes.lean](Proof/Time/RawTypes.lean) and
[Funs.lean](Proof/Time/Funs.lean), including source locations. When the
Rust sources move or change, run `./proofs/extract.sh --write`, inspect
both diffs and rerun the check. Never edit generated Lean by hand.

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
