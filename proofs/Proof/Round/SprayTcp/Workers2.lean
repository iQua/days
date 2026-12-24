import Proof.Round.SprayTcp.Workers0

/-! # The workers of the sprayed run at the start: the LPs 6 to 11 -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation local6 := opened { id := #6, kind := .Switch, state_slot := #4 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local7 := opened { id := #7, kind := .Switch, state_slot := #5 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local8 := opened { id := #8, kind := .Switch, state_slot := #6 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local9 := opened { id := #9, kind := .Switch, state_slot := #7 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local10 := opened { id := #10, kind := .Switch, state_slot := #8 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local11 := opened { id := #11, kind := .Switch, state_slot := #9 } [] [] using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]

end DispatchProof.Accept.SprayTcp.Whole
