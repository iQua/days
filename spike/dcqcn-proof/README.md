# DCQCN refinement spike

This standalone Cargo workspace and Lake package compare the Days reaction point
with LeanGuard. The root Rust and Lean toolchains stay unchanged.

## Check

Use the [Aeneas revision](https://github.com/AeneasVerif/aeneas/tree/ab0f2177190919e93e9ad19ede397c239ab229eb)
in `lakefile.toml` and the [Charon revision](https://github.com/AeneasVerif/charon/tree/bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)
in its `charon-pin`. Put `aeneas`, `charon`, and `charon-driver` on
`PATH`. Run from this directory in the Days checkout.

```sh
CI=1 lake exe cache get
./check.sh
```

The check compares source copies, runs the Rust tests, regenerates the selected
Rust call graph in a temporary directory, checks for external templates, and
compares both generated files byte for byte. It then builds the proofs, audits
their axioms and replays the imports in a fresh Lean kernel environment.
For a Lean-only check of the committed extraction, run `CI=1 lake build`.

## Proof map

- `src/dcqcn.rs` and `Proof/Semantics.lean` are verbatim copies. `src/event.rs`
  holds the three types needed to compile the transition record.
- `Proof/RawTypes.lean` and `Proof/Funs.lean` are Aeneas output. The generated
  `Types.lean` is stored as `RawTypes.lean` so `Proof/Types.lean` can re-export
  it and identify Rust's single-field `TryFromIntError` with its field.
- `Proof/Bridge.lean` maps every field to its natural value or Boolean.
  `New` covers constructor success and rejection. `Image` connects the
  extracted state check and rate floor to the caller's two range checks.
- `Words`, `Grid`, `AlphaMath`, `Alpha`, `Cut` and `Rates` establish the word
  arithmetic. `Materialize` proves termination, counter bounds and timer
  order. `Transitions` proves feedback and settlement.
- `Validity` proves preservation of the reference invariant. `Composition`
  covers same-bound calls with checked count sums and arbitrary finite
  sequences of supplied calls. `Proof.lean` audits the imported proof modules.

The results concern the extracted code under Aeneas's Rust models. The caller
selects operations, bounds and ownership. Event dispatch, device kernels, trace
encoding and compilation to machine code are outside these theorems.
