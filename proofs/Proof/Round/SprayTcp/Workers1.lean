import Proof.Round.SprayTcp.Workers0

/-! # The workers of the sprayed run at the start: the LPs 1 to 5 -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation local1 := opened { id := #1, kind := .Host, state_slot := #1 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local2 := opened { id := #2, kind := .Switch, state_slot := #0 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local3 := opened { id := #3, kind := .Switch, state_slot := #1 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local4 := opened { id := #4, kind := .Switch, state_slot := #2 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local5 := opened { id := #5, kind := .Switch, state_slot := #3 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]

end DispatchProof.Accept.SprayTcp.Whole
