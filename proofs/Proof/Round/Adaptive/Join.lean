import Proof.Round.Adaptive.Order

/-! # Joining the six local spray runtimes

Each runtime contributes at most one packet to the final sort. The flow
state comes from the source host. The separately gathered memories go
back into the result after this join. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (v shuffled_nil taken₁)
open LocalCase (run_bind)
open SetupProof (over begun taken ended)

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem shuffled_one {A : Type} (x : A) : (Sorted.shuffled [x]).val = [x] :=
  List.perm_singleton.mp (Sorted.shuffled _).property

theorem join_next {x : scalar.SprayRuntime} {l : List scalar.SprayRuntime}
    {flows : alloc.vec.Vec (Option spray.SprayFlowState)} {ids : alloc.vec.Vec event.FlowId}
    {parts : result.SprayParts} {flows' : Slice (Option spray.SprayFlowState)}
    {p d p' d' : alloc.vec.Vec spray.SprayPacketChoice} {out}
    (few : Nat.ble (x :: l).length 4294967295 = true)
    (finish : scalar.SprayRuntime.finish x = ok (ids, parts))
    (place : cpu.end.place_flows ids.deref parts.flows flows.slice = ok (.Ok (), flows'))
    (live : alloc.vec.Vec.append alloc.alloc.Global p parts.packets = ok (p', alloc.vec.Vec.new _))
    (past : alloc.vec.Vec.append alloc.alloc.Global d parts.departed = ok (d', alloc.vec.Vec.new _))
    (rest : cpu.end.join_sprayed_loop (over l) ⟨flows'⟩ p' d' = ok out) :
    cpu.end.join_sprayed_loop (over (x :: l)) flows p d = ok out := by
  rw [cpu.end.join_sprayed_loop.eq_def]
  apply run_bind (taken few)
  apply run_bind finish
  simp only [lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, bind_ok, place,
    core.result.Result.Insts.CoreOpsTry.branch, live, past, rest]

worker_call missing := cpu.end.absent spray.SprayFlowState 1#usize using [v]

theorem joined : cpu.end.join_sprayed 1#usize gathered.2.2 =
    ok (.Ok { sprayParts with switches := alloc.vec.Vec.new _ }) := by
  unfold cpu.end.join_sprayed
  apply run_bind missing_eq
  apply run_bind (a := (gathered.2.2 : alloc.vec.into_iter.IntoIter _)) rfl
  simp only [gathered, missing]
  iterate 6
    apply join_next rfl
    · runs [shuffled_nil, shuffled_one, ↓begun, ↓taken₁, ↓ended]
    · runs [↓begun, ↓taken₁, ↓ended]
    · runs []
    · runs []
  exact join_ends

end DispatchProof.Accept.Adaptive.Whole
