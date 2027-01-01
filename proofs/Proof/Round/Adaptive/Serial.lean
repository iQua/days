import Proof.Round.Adaptive.Packets

/-! # The serial result of the adaptive run

The first packet has completed service at the leaf. The second still
has one transmitter. Both messages retain their ranks. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open LocalCase (run_bind)
open SetupProof (over begun taken ended)
open EndCode (ids_to events_to)
open scoped ThreadCase

open DispatchProof.Accept.Reno.Whole (first₁ second₁ v shuffled_nil)

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

worker_call resumed := scalar.resumable_packets_loop0 ten.state.tcp_sent_segments ten.state.packets using [ten.state]

/-- The two packets, as the state of the serial engine has them. -/
abbrev held : List scalar.ResidentPacket := [⟨first₁, some 0#u64, 0#u64, 0#u32, false⟩, ⟨second₁, some 0#u64, 1#u64, 0#u32, false⟩]
theorem held_is : resumed = .Small ⟨lit held⟩ := rfl
theorem held_sorted : scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket.call_once () ⟨lit held⟩ = ok ⟨lit held⟩ := by
  have run := ids_to (key := packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId scalar.ResidentPacket.Insts.Days_executorPacket_storeResident) (f := ())
    (k := fun a : scalar.ResidentPacket => a.descriptor.id) (fun _ => by
      simp only [packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId.call_mut,
        scalar.ResidentPacket.Insts.Days_executorPacket_storeResident.payload, bind_ok]) (l := held) (r := held) rfl (.refl _) (by simp) (by
      intro a ma b mb same
      simp only [held, List.mem_cons, List.not_mem_nil, or_false] at ma mb
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> first | rfl | exact absurd same (by decide))
  unfold scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket.call_once packet_store.sort_by_payload
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, run]
worker_call described := scalar.descriptors (alloc.vec.Vec.deref ⟨lit held⟩) using [held]
theorem resumes : scalar.resumable_packets scalar.TransitionState.finish.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket ten.state.packets ten.state.tcp_sent_segments () =
    ok ⟨lit [first₁, second₁]⟩ := by
  unfold scalar.resumable_packets
  apply run_bind resumed_eq
  rw [held_is]
  refine run_bind (p := packet_store.PacketStore.into_sorted_with _ _ _ _ _) (by unfold packet_store.PacketStore.into_sorted_with; exact run_bind rfl held_sorted) ?_
  exact described_eq
worker_call served := scalar.HostStore.into_states ten.state.hosts using [ten.state]
/-- The live ranks returned by the leaf, in payload order. -/
abbrev ranks : List scalar.SprayPacketEntry := [⟨0#u64, 1#u32⟩, ⟨6#u64, 0#u32⟩]
abbrev rank₀ : spray.SprayPacketChoice := ⟨0#u64, 1#u32⟩
abbrev rank₆ : spray.SprayPacketChoice := ⟨6#u64, 0#u32⟩

theorem ranks_sorted :
    packet_store.PacketStore.into_sorted scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident
      scalar.SprayPacketEntry.Insts.CoreMarkerCopy (.Small (v ranks)) = ok (v ranks) := by
  have run := ids_to (key := packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId
      scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident) (f := ())
    (k := fun a : scalar.SprayPacketEntry => a.payload) (fun _ => by
      simp only [packet_store.sort_by_payload.closure.Insts.CoreOpsFunctionFnMutTupleShared0VPayloadId.call_mut,
        scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident.payload, bind_ok])
    (l := ranks) (r := ranks) rfl (.refl _) (by simp) (by
      intro a ma b mb same
      simp only [ranks, List.mem_cons, List.not_mem_nil, or_false] at ma mb
      rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> first | rfl | exact absurd same (by decide))
  simp only [packet_store.PacketStore.into_sorted, packet_store.PacketStore.into_sorted_with,
    P.Insts.CoreOpsFunctionFnOnceTupleVecVec.call_once, packet_store.sort_by_payload,
    lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, v, run]

worker_call choices₁ := scalar.choices (alloc.vec.Vec.deref (v ranks)) using [ranks, v]

theorem choices_are : choices₁ = v [rank₀, rank₆] := rfl

noncomputable abbrev runtime : scalar.SprayRuntime := ten.state.spray.get (by rfl)

theorem live : runtime.packets = .Small (v ranks) := rfl

abbrev flow : spray.SprayFlowState := ⟨12903372171996978297#u64, 0#u32, 1#u32, 0#u64, none, none⟩
abbrev rememberedRows : alloc.vec.Vec adaptive.AdaptiveState := v [⟨some 2#u32, 2#u64⟩, cold, cold, cold]
abbrev sprayParts : result.SprayParts := ⟨v [flow], v [rank₀, rank₆], v [], rememberedRows⟩

theorem spray_finish : scalar.SprayRuntime.finish runtime = ok (alloc.vec.Vec.new _, sprayParts) := by
  unfold scalar.SprayRuntime.finish
  apply run_bind (a := (alloc.vec.Vec.new _, v [flow])) rfl
  rw [live]
  apply run_bind ranks_sorted
  apply run_bind choices₁_eq
  rw [choices_are]
  rfl

noncomputable def parts₁ : result.RunParts :=
  ⟨served, ten.state.switch_states, ten.state.summary, v [first₁, second₁], ten.state.observed_packets,
    ten.state.departures, ten.state.arrivals, none, v waiting, some sprayParts⟩

end DispatchProof.Accept.Adaptive.Whole
