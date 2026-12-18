# Protocol code proofs

Each directory in `Proof/` is an independently extracted Rust call graph.
Read its `roots` for the crate and selected entry points, `Audit.lean` for
the theorem names, and the hand-written files imported by `Result.lean`
for the statements, representation maps and proofs. The adjacent DCQCN
spike remains independently reproducible.

## Run

Use a 64-bit Mac and the DCQCN spike's tools. The Rust and Lean toolchains
are pinned in this directory. The local Aeneas binary and Lean dependency
must both be at `ab0f2177190919e93e9ad19ede397c239ab229eb`. Build Charon
at `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9` with its submodules, using
the same nightly. Keep `charon-driver` beside `charon`.

```sh
cd spike/protocols
TOOLS="$HOME/Playground/worktrees/dcqcn-proof-tools"
export PATH="$TOOLS/aeneas/charon/bin:$TOOLS/aeneas/bin:$PATH"
CI=1 lake exe cache get  # on first use with a cold dependency cache
./check.sh
```

The check recreates `target/source` and `target/reference`. It needs the
reviewed main commit in the local Git object database. It compares the
worktree inputs to that revision, archives the relevant workspace with
full source files and checks every copy against `target/sources.sha256`.
Using the original crates preserves private helpers, closure bodies,
configuration, module resolution and dependency versions. The generated
workspace and build products stay under `target/` and `.lake/`.

The check runs the copied crates' library tests. It regenerates every
translation in a temporary directory, compares the generated files, builds
each theorem audit and replays each full import graph with a fresh Lean
kernel. Set `REPLAY_JOBS` to control concurrent replays. Each replay loads
Aeneas and its dependencies. The default is two.

For a quick check of a single group, use the following commands after
preparing the inputs. Only `--write` replaces generated files.

```sh
./prepare.sh
./extract.sh Ecn
CI=1 lake build +Proof.Ecn.Audit
CI=1 lake env leanchecker --fresh --verbose Proof.Ecn.Audit
```

## Boundaries

* `Types.lean` and `Funs.lean` come from Aeneas. When a type needs a
  wrapper, `RawTypes.lean` is the untouched output and `Types.lean`
  supplies the representation. `extract.sh` checks both raw files. The
  RoCE generator needs explicit namespace qualification where parameter
  names shadow module names. Erasing that prefix must recover the raw
  translation byte for byte.
* A `roots` file starts with a Cargo package name. Each subsequent line
  selects a crate-relative path or a Charon option. The optional Aeneas
  flag `-filter-trait-methods` filters methods absent from its trait model.
  It does not supply bodies for missing calls.
* Any `TypesExternal` or `FunsExternal` file contains transparent Lean
  definitions for library representations or operations. Its companion
  digest pins the generated interface template. An unexpected template
  fails the check. `rust-library.sha256` pins the relevant standard library
  sources. These definitions and the Aeneas models are part of the
  translation boundary. No protocol result is postulated.
* `target/source/lean` stays intact. For the build under Lean 4.36, the
  copy of `LeanGuard/Shared/Csv.lean` in `target/reference` gets a single
  leading import of `Proof.String426` for older String APIs. Protocol
  formulas and private witness definitions are unchanged.
* Each `Audit.lean` prints the axioms of the named results and checks
  **all** declarations in imported local proof and reference modules
  transitively. Only `propext`, `Classical.choice` and `Quot.sound` are
  permitted. Separate import graphs avoid collisions among anonymous
  instances generated for different Rust types.

The statements concern the named entry points under their explicit
hypotheses. A helper proof leaves integration with the surrounding
executor, trace production, accelerator kernels and generated machine
code open.
