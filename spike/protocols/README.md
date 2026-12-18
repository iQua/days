# Protocol code proofs

Each directory in `Proof/` is an independently extracted Rust call graph.
Read its `roots` for the crate and selected entry points, `Audit.lean` for
the theorem names, and the hand-written files imported by `Result.lean`
for the statements, representation maps and proofs. The adjacent DCQCN
spike remains independently reproducible.

## Run

Use a 64-bit Mac with Xcode command line tools, Git, Python 3, rustup
and elan. The required Rust nightly and Lean 4.36 are pinned locally. Use
the standard crates.io registry. Changing its source directory can change
the paths in generated comments. Both commits must be present locally.

* `9b11f32df81a0405f53053a94b448197ae9e30a8` supplies the Days inputs.
* `6163c907d2b83fe9570f041ec8639dea7c3801de` supplies the earlier DCQCN proofs.

Use Aeneas `ab0f2177190919e93e9ad19ede397c239ab229eb` and Charon
`bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`. The executables on PATH are a
prerequisite. The check verifies the generated output. Lake pins the
Lean side of Aeneas to the matching revision. With these tools installed,
run the following from the repository root.

```sh
cd spike/protocols
TOOLS="$HOME/Playground/worktrees/dcqcn-proof-tools"
export PATH="$TOOLS/aeneas/charon/bin:$TOOLS/aeneas/bin:$PATH"
CI=1 lake exe cache get  # on first use with a cold dependency cache
./check.sh
```

The check recreates `target/source` and `target/reference`. It needs the
reviewed main revision in the local Git object database. It compares the
worktree inputs to that revision, archives the relevant workspace with
full source files and checks every copy against `target/sources.sha256`.
Using the original crates preserves private helpers, closure bodies,
configuration, module resolution and dependency versions. The generated
workspace and build products stay under `target/` and `.lake/`.

The check runs the copied crates' library tests. It regenerates every
translation in a temporary directory, compares the generated files, builds
each theorem audit and replays the kernel-checked declarations in each
import graph with a fresh Lean kernel. Set `REPLAY_JOBS` to control concurrent replays. Each replay loads
Aeneas and its dependencies. The default is two.

For a quick check of a single group, use the following commands after
preparing the inputs. Only `--write` replaces generated files.

```sh
./prepare.sh
./extract.sh Ecn
CI=1 lake build +Proof.Ecn.Audit
CI=1 lake env leanchecker --fresh --verbose Proof.Ecn.Audit
```

## Fresh tools

The installation below assumes Homebrew and a new tools directory.
Keep `charon-driver` beside `charon`. Adjust `ROOT` to your checkout.

```sh
set -eu
ROOT="$HOME/Playground/worktrees/proof-protocols"
TOOLS="$HOME/Playground/worktrees/dcqcn-proof-tools"
mkdir -p "$TOOLS"
HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_INSTALL_CLEANUP=1 \
  brew install opam make gmp pkgconf
git clone https://github.com/AeneasVerif/aeneas.git "$TOOLS/aeneas"
cd "$TOOLS/aeneas"
git checkout --detach ab0f2177190919e93e9ad19ede397c239ab229eb
git clone https://github.com/AeneasVerif/charon.git charon
git -C charon checkout --detach "$(tail -1 charon-pin)"
git -C charon submodule update --init --recursive

cd "$ROOT/spike/protocols"
rustup toolchain install nightly-2026-11-25 --profile minimal \
  --component rustc-dev,llvm-tools,rust-src
elan toolchain install leanprover/lean4:v4.36.0
(
  cd "$TOOLS/aeneas/charon/charon"
  cargo +nightly-2026-11-25 build --locked --bin charon --bin charon-driver
  mkdir -p ../bin
  cp target/debug/charon target/debug/charon-driver ../bin/
)

export OPAMROOT="$TOOLS/opam" OPAMJOBS=10
export PATH="$(brew --prefix make)/libexec/gnubin:$PATH"
opam init --bare --no-setup -y
opam switch create dcqcn ocaml-base-compiler.5.3.0 -y
eval "$(opam env --switch=dcqcn)"
cd "$TOOLS/aeneas"
opam install ./src --deps-only -y
opam install ./charon --deps-only -y
gmake -C charon charon-ml/src/CharonVersion.ml
(
  cd src
  dune build main.exe
  mkdir -p ../bin
  cp _build/default/main.exe ../bin/aeneas
)
```

## What the check covers

* The copied workspace is compiled as normal libraries with the default
  features and checked arithmetic. The Rust unit tests run separately.
  Statements about an overflowing primitive concern this translation.
  They do not establish what a release build does on a malformed state.
* A `roots` file starts with a Cargo package. Each later line selects a
  crate-relative path or an extraction option. The Aeneas option
  `-filter-trait-methods` omits methods absent from its trait model.
* `worklist.py` selects whole Charon declarations for callbacks that
  cannot be named as standalone roots. It rejects Charon errors, unknown
  or repeated IDs and incomplete recursive groups. Host, Shortest,
  FlowRng and FlowRange keep every declaration and narrow the translation
  order. Constant, CreditReturn, Depth, DepthStore, Pairing, Round and
  WfqIdle mark unselected non-opaque functions `NotUsed` before Aeneas
  preprocessing.
  Selected bodies are never rewritten. No claim covers a skipped parent.
* `Types.lean` and `Funs.lean` are regenerated and compared. For a type
  wrapper, `RawTypes.lean` is the generated file. FlowRange, QueueHop,
  QueuePark, QueueValidate, Roce, RoceGrid, TcpTimer and Wakeup need
  explicit namespace qualifiers. Erasing them must recover the raw bytes.
  Wakeup also uses reversible qualifiers on mutable calls of `ok_or`,
  `branch` and `from_residual`. Their explicit writebacks wrap the
  Aeneas forward operations in `Proof/Wakeup/FunsExternal.lean`.
* An external template requires a checked SHA-256 digest and a Lean
  implementation. The external files model library operations, including
  ordered maps, iterators, heap operations and exact arithmetic. They also
  include specific Days boundaries. Depth models the store dispatch and
  Small traversal, reusing the extracted predicate and Large lookup.
  Wfq models the borrowed minimum. Wakeup models `HostStore::slices_mut`
  and `host_pfc_first_eligible`. See each group's `FunsExternal.lean`.
  These and Aeneas's library semantics are assumptions of translation.
  `rust-library.sha256` pins the relevant Rust library sources.
  `registry-library.sha256` pins Cargo sources under the standard
  `index.crates.io-1949cf8c6b5b557f` registry directory.
* FlowRng, FlowBound and FlowRange extract the locked rand 0.10.2
  library from the Days dependency graph. FlowRange supplies the
  infallible RNG and u32 borrow dictionaries by hand. Unsupported
  methods, including the generic random_range wrapper, fail explicitly.
  The theorem targets the actual inclusive u32 sampler. The two-draw
  loop is hand-composed. The distinct-source result in Pairing takes a
  vector already aligned with the checker's shuffle as input.
* `target/source/lean` stays intact. The Lean 4.36 build view adds
  `import Proof.String426` to `LeanGuard/Shared/Csv.lean` for older APIs.
  `Proof/Tcp/reference.sh` reproduces a separate total mirror for
  the opaque partial Reno credit function and its callers. Claims about
  that mirror are separate from comparisons with the imported checker.
  `Proof/DcqcnHost/reuse.sh` verifies the import and namespace changes to
  the earlier controller proofs.
* Each `Audit.lean` prints axiom dependencies for the named statements
  and checks all declarations of imported local proof and reference
  modules transitively. Only `propext`, `Classical.choice` and `Quot.sound`
  are permitted. Separate import graphs avoid collisions among anonymous
  instances. Lean's fresh replay skips unsafe and partial implementation
  constants. It checks proofs of equations for generated recursive loops.

Read the hypotheses and representation maps before using a result.
Hand-composed call sequences and witness projections are explicit. The
package leaves native allocation, compilation to machine code, device
kernels, complete trace production and whole-executor refinement open.
