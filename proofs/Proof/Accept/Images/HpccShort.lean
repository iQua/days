import Proof.Accept.Images.Hpcc

/-! The image of `tests/accept/Hpcc.toml` with an earlier stop. This file is written by hand: no configuration in `tests/accept` compiles to it. -/

namespace DispatchProof.Accept.Hpcc.Whole

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

/-- `Hpcc.compiled` with the stop at 1499 ns. -/
def compiled : image.SimulationImage := {
  stop_time_ns := #1499, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #16, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := #none }

end DispatchProof.Accept.Hpcc.Whole
