---
name: prove-protocol
description: Prove that a Days protocol implementation equals its Lean specification. Use when extending proofs/ to a new protocol or mechanism. It covers writing the spec from the protocol's standard, making the shipped Rust extractable by Charon and Aeneas, refinement proofs, the per-row checks (assumption ledger, vacuity, mutation), and the milestone gates.
---

# Proving a Days protocol implementation in Lean

The claim this work supports: **the shipped Rust code of each protocol computes exactly what an executable Lean specification of that protocol computes, for every input the simulator admits.**

The proofs live in `proofs/`. `./proofs/check.sh` extracts the registered Rust crates with Charon and Aeneas, rebuilds the generated Lean, replays the proofs in a fresh kernel and audits the axioms. CI does not run it: run it by hand on the exact state that will be merged, before the merge.

## The workflow, in order

1. **Write the specification first, from the protocol's definition, never from the Rust code.**
   - Cite the defining standard or paper by section or equation, for example IEEE 802.1Qbb §36.1.3.2 for PFC, RFC 5681/6582/9438 for TCP, or the DCQCN paper plus the Mellanox form for DCQCN.
   - Add a **"Differences from the standard"** list giving each documented Days simplification, for example edge-triggered XOFF/XON with no pause quanta.
   - Commit the spec **separately, before** any proof that uses it, so that it can be reviewed on its own.
   - A spec that restates the implementation ("a second definition with the same body") does not count.

2. **Make the shipped code extractable. Refactor it into a step function; do not work around Aeneas.**
   - **A process step:** a process's behavior is `step(own state, event, config) -> (new state, outputs)`, reading and writing nothing else. For an example, see `executor/src/scalar/pfc.rs`: `Port::receive(self, …) -> Step`.
   - **A library boundary:** put each third-party call (`rand`, `petgraph`) behind a **small concrete trait** with plain inputs and outputs, opaque to Aeneas. The proof covers the logic around it and the boundary's *output contract*. For an example, see `src/topos/build/endpoints.rs`, where the two-method `Draws` trait is the entire `rand` boundary.
   - **Loops:** rewrite labeled or early exits out of nested loops as helper functions that return, or as accumulator loops. Replace shared borrows held across iterations with indices or owned values.
   - **Exact arithmetic:** no floating point. Model `num-bigint` as ℕ; it is listed in the trusted base. `num-rational` is extracted and not trusted: `DispatchProof.Rational.exact` (`Proof/Dispatch/Rational.lean`) proves the shipped WFQ arithmetic exact over it.
   - **Behavior is unchanged:** complete-state fingerprints must stay byte-identical on every backend.

3. **Handle defects by reachability.**
   - If a fresh config or an unedited producer run reaches the defect, fix it in its own milestone.
   - If not (hand-built images, absurd scales), add **one admission refusal** in validation, so that the condition becomes a provable precondition. Never add special-case arithmetic.

4. **Prove refinement.** State theorems over *all* admitted inputs, with minimal, named preconditions. Use no `sorry` or `admit`. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`; `check.sh` enforces this.

5. **Register the row in `proofs/Proof/<Group>/group.toml`.** See the [manifest example](../../README.md#register-a-proof-group). Use Python 3.11 or newer.
   - Set `crate` and add `roots` with the same crate on the first line, then one Rust entry per line. Add row-specific roots in `roots.d/<row>`; fragments are read in sorted filename order after `roots` and deduplicated. Run `./proofs/extract.sh` to generate the Lean files. Generated files are never committed. Omit `crate` and the `roots` file when reusing an existing extraction, as Queue does with Time.
   - List the entry modules in `imports` and full theorem names in `results`. The check generates `Proof/Result.lean` and `Audit.lean`. Leave the shared scripts and generated registration files alone.
   - Put the witness and any standalone Lean adapter in `tests/`. Add `{ test = "example_witness", expect = ["PASS 3 examples"] }` to `checks` with the actual test target and exact positive count. Each pattern matches a whole output line. See Shortest for a `lib` test and Pfc for a standalone `lean` check.

6. **Run the per-row checks for every row you mark Proved.**
   - **Assumption ledger:** list exactly which boundary contracts, admission preconditions and modelled types the row's theorems rely on.
   - **Vacuity:** a witness from a real run (the fingerprint corpus) must satisfy the preconditions, checked by `check.sh`. A theorem no real input reaches proves nothing.
   - **Mutation:** apply small semantic mutations to the shipped step (flip a comparison, drop a clamp, swap two outputs); `check.sh` must fail for each.
   - **Threat model:** record the row's trusted parts and known holes in its `ASSUMPTIONS.md`. Update `proofs/THREAT_MODEL.md` for changes to the shared trust boundary.

## Gates (proportionate)

- **Always:**
  - fingerprints byte-identical on Scalar, CPU-1, CPU-16, Metal and CUDA;
  - `cargo fmt`, Clippy with warnings denied, and the four default test packages (`docs/content/docs/develop/tests.mdx`);
  - `./proofs/check.sh`.
- **Speed:** spec-only or proof-only changes need no timing. A change to shipped code on the hot path needs **one** quiet A/B pass on CPU-1 and CPU-16, with repeats only when a case the change touches is more than 2% slower. A change off the hot path needs at most a lowering spot check.
- **Cache hygiene:** never take a verdict from cached results of our own proofs. Caching dependencies (Mathlib, packages, tools) is fine.

## What not to do

- Do not prove a third-party library's internals; prove the property the protocol needs at its boundary.
- Do not change shipped behavior to make a proof easier.
- Do not mark a row Proved while any piece of it is proved only "for the named helpers".
- Do not build or read shared extracted types by position. Other rows extend these types (a new field in `FlowDescriptor`, a new collective algorithm), and positional code then breaks in a proof that row never touched. In witnesses, name every field (`{ field := value, .. }`), not an anonymous constructor `⟨…⟩`. To use what a checker or validator established, state it as a lemma about the named fields, not with projections such as `h.2.2.1`.
