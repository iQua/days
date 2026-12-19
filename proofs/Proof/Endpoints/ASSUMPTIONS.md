# Endpoint proof assumptions

These claims quantify over all admitted inputs, however produced. They
use the Lean kernel with `propext`, `Classical.choice` and `Quot.sound`,
Charon and Aeneas with their Rust library models, rustc, and the cited
specifications. These results do not use the bignum arithmetic models. The
[audit](../../Audit.lean) prints the axioms of each named theorem.

## Distinct-source shuffle

[The sampler theorem](Sample.lean) covers both modes and their two
refusals. [Uniform grid admission](Grid.lean) checks the product and
requires space for a switch link in the u32 port domain.

- **Inputs.** A slice of unique topology host IDs, sampling mode, count
  and generator state. Host identities and indices are unsigned Rust
  `usize` values. The caller supplies the mode. The theorem covers both
  values. The grid theorem has no bound hypothesis on either factor.
- **Library contracts.** A successful shuffle returns a permutation.
  A pair draw returns two distinct indices below the population size.
  The hypotheses of `sample_refines` require each operation only on its
  reachable branch. The proof checks the actual succession of states.
  It assumes successful storage for the slice copy and output vector.
  Allocation failure and process resource exhaustion are outside this model.
- **Outside the claim.** Parsing, workload generation, the rand 0.10.5
  implementation of `Draws`, seed expansion and distributional properties.
  Neither host uniqueness nor the topology's mode choice follows from rand.
  The compiler refuses duplicate IDs before assembly. The public sampler
  alone accepts a host list with repeated IDs.
- **Evidence.** [CI](../../../tests/endpoint_witness.rs) runs Scalar on
  [the CUBIC case](../../../configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml).
  Its complete member list reveals the whole permutation. The
  [checker](../../CheckEndpoints.lean) compares all 16 source, target,
  host and switch entries with [the kernel witness](Witness.lean).
  `EndpointWitness.applies` instantiates the sampler with that draw.
  Run `./proofs/mutate-endpoints.sh sampler` for the upper bound and stride
  mutations. The script regenerates the Rust translation before checking
  that the corresponding proof fails.
