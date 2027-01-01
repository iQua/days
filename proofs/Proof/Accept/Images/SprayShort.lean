import Proof.Accept.Images.SprayTcp

/-! The image of `tests/accept/SprayTcp.toml` with an earlier stop. This file is written by hand: no configuration in `tests/accept` compiles to it. -/

namespace DispatchProof.Accept.SprayTcp.Whole

open Aeneas Aeneas.Std RustTime
open DispatchProof.Small (vec)

/-- `SprayTcp.compiled` with the stop at 499 ns. -/
def compiled : image.SimulationImage := {
  stop_time_ns := #499, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := #26, stage_joins := list![], seeded_all_to_alls := list![],
  stage_streams := list![], spray := some ({ config := { mode := .Permute , entropy_count := #0, saturated_pct := #0, hold_ns := #0 }, fabric := { kind := .Rail , param_a := #2, param_b := #2, host_switch := list![#0, #1], host_uplink := list![#0, #1], host_downlink := list![#2, #5], link_a := list![#3, #4, #6, #7], link_b := list![#8, #9, #10, #11], link_c := list![], link_d := list![] }, flows := list![{ flow_key := #8877935141253032688, src_slot := #0, dst_slot := #1, send_ordinal := #0, feedback := #none, plb := #none }], packet_choices := list![], switches := list![] }) }

end DispatchProof.Accept.SprayTcp.Whole
