import Proof.Round.Adaptive.First
import Proof.Round.Setup.RenoLps

/-! # The six processes of the adaptive run

The coordinator gives one worker all six shares. Each switch receives
its own memory row and all the output queues at that switch. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept
open SetupProof (Given begun taken ended)
open DispatchProof.Accept.Reno.Whole (accept okay six hand hands part_lit owner_lit single_lit)
open DispatchProof.Accept.SprayTcp.Whole (caches_lit flows_lit)

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation shares := okay (cpu.start.share_all heap timers accept compiled ())
  using [okay, accept, reads, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]

theorem slots_are : SetupProof.Numbered compiled six.val := by
  unfold SetupProof.Numbered
  rw [six, vec_lit _ rfl, nodes_is, vec_val]
  rfl

theorem gives : Given shares.1.val six.val (hand shares.1.val).val :=
  hands ((congrArg List.length (vec_lit _ rfl)).trans rfl)

theorem flow_again (s : spray.SprayFlowState) : spray.SprayFlowState.Insts.CoreCloneClone.clone s = ok s :=
  Cloned.flows_copied s

evaluation lps := okay (cpu.start.build_owned_lps heap timers compiled .Summary (hand shares.1.val))
  using [okay, hand, shares, begun, taken, ended, List.zip_cons_cons, List.zip_nil_left, heap, timers, Lists.storage,
    drain_lit, place_cons, place_nil, Lists.same, Lists.copy, host_again, switch_again, part_lit, List.slice,
    owner_lit, single_lit, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default]

end DispatchProof.Accept.Adaptive.Whole
