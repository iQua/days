import Proof.Accept.Images.Reno

/-! The image of `tests/accept/Reno.toml` with an earlier stop. This file is written by hand: no configuration in `tests/accept` compiles to it. -/

namespace DispatchProof.Accept.Reno.Whole

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

/-- `Reno.compiled` with the stop at 499 ns. -/
def compiled : image.SimulationImage := {
  stop_time_ns := #499, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #16, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Reno.Whole
