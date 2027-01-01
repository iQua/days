import Proof.Round.Adaptive.Serial

/-! # Sorting the three rank records at the coordinator

The pending arrival and the completion both refer to packet 6.
The two records have equal ranks, as required by the checked deduplication. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (v cuts)
open LocalCase (run_bind)
open SetupProof (over begun taken ended)
open EndCode (ids_to)
open spray.SprayPacketChoice.Insts

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

abbrev uniqueRanks := cpu.end.distinct Days_executorPacket_storeResident CoreMarkerCopy CoreCmpPartialEqSprayPacketChoice

worker_call keptRanks := uniqueRanks (lit [rank₀, rank₆, rank₆]) using [uniqueRanks, rank₀, rank₆]
worker_call every := cpu.end.every_flow (v [some flow]) using [flow, v, ↓begun, ↓taken, ↓ended]

theorem ordered :
    cpu.end.sort_packets Days_executorPacket_storeResident CoreMarkerCopy CoreCmpPartialEqSprayPacketChoice
      (v [rank₆, rank₆, rank₀]) = ok (.Ok (), v [rank₀, rank₆]) := by
  have run := ids_to (key := cpu.end.sort_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1TPayloadId
    Days_executorPacket_storeResident CoreMarkerCopy CoreCmpPartialEqSprayPacketChoice)
    (f := ()) (k := fun a : spray.SprayPacketChoice => a.payload) (fun _ => by
      simp only [cpu.end.sort_packets.closure.Insts.CoreOpsFunctionFnMutTupleShared1TPayloadId.call_mut,
        Days_executorPacket_storeResident.payload, bind_ok])
    (l := [rank₆, rank₆, rank₀]) (r := [rank₀, rank₆, rank₆]) rfl
    ((List.Perm.swap rank₆ rank₀ [rank₆]).trans (.cons rank₆ (.swap rank₆ rank₀ [])))
    (by simp) (by
      intro a ma b mb same
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ma mb
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> first | rfl | exact absurd same (by decide))
  have keeps := keptRanks_eq
  unfold uniqueRanks keptRanks at keeps
  unfold cpu.end.sort_packets
  simp only [v, lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, run, keeps,
    core.result.Result.Insts.CoreOpsTry.branch]
  exact run_bind (cuts rfl) rfl

theorem join_ends : cpu.end.join_sprayed_loop (over []) (v [some flow]) (v [rank₆, rank₆, rank₀]) (v []) =
    ok (.Ok { sprayParts with switches := alloc.vec.Vec.new _ }) := by
  rw [cpu.end.join_sprayed_loop.eq_def]
  apply run_bind ended
  apply run_bind ordered
  simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, every_eq, every]

end DispatchProof.Accept.Adaptive.Whole
