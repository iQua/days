import Proof.Accept.Literal
import Proof.Dispatch.SmallSwiftImage

/-! The image of `tests/swift_image_witness.toml` with an earlier stop. This file is written by hand: no configuration in the repository compiles to it. -/

namespace DispatchProof.Accept.Swift.Whole

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec slice)

export DispatchProof.Small.Swift (nodes hosts switches flows packets links channels events)

/-- `Small.Swift.compiled` with the stop at 499 ns. -/
def compiled : image.SimulationImage := {
  stop_time_ns := #499, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #28, stage_joins := vec [], seeded_all_to_alls := vec [],
  stage_streams := slice [], spray := none }

end DispatchProof.Accept.Swift.Whole
