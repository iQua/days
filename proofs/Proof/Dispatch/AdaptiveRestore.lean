import Proof.Dispatch.AdaptiveService
import Proof.Dispatch.Restored
import Proof.Pfc.Ring

/-! # The data byte counters loaded from the two slices of each queue -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion SwitchArm
open StoreProof (StoreInv payloadOf storeView store_get residentInst copyInst reads)

def bytes (x : State) (ids : List event.PayloadId) : Nat :=
  ((ids.filterMap (enqueued x)).map QueueSpec.Packet.bytes).sum

variable {x : State} {node : event.NodeId} {left right : Slice event.PayloadId}
  {build b : Bool} {n : U64}

private theorem size (inv : StoreInv payloadOf x.packets) (id : event.PayloadId) :
    scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64.call x.packets id =
      ok ((packets x id.val).map (·.descriptor.size_bytes)) := by
  unfold scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64.call
  have map : StoreProof.storeMap payloadOf x.packets = storeView x.packets := by cases x.packets <;> rfl
  rw [store_get residentInst copyInst payloadOf reads _ inv id, map, bind_ok]
  cases found : storeView x.packets id.val <;>
    simp [packets, StoreProof.specOf, found, StoreProof.entryOf, core.option.Option.map,
      scalar.restore_queue.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ResidentPacketU64.call_once]

private theorem restore_from {i : Usize} {m : U64} (inv : StoreInv payloadOf x.packets)
    (run : scalar.pfc.order.restore_loop scalar.restore_queue.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionU64
      node left right x.packets build m i = ok (.Ok (n, b))) :
    n.val = m.val + bytes x ((left.val ++ right.val).drop i.val) := by
  rw [scalar.pfc.order.restore_loop.eq_def] at run
  obtain ⟨k, sum, run⟩ := bound run
  have count : k.val = (left.val ++ right.val).length := by
    have v := UScalar.add_equiv left.len right.len
    rw [sum] at v
    simpa using v.2.1
  simp only [UScalar.lt_equiv, count] at run
  split at run
  · rename_i more
    let id := (left.val ++ right.val)[i.val]
    have at' := PfcControl.Switch.at_refines event.PayloadId.Insts.CoreMarkerCopy left right i more
    simp only [at', size inv, bind_ok] at run
    cases found : packets x id.val with
    | none =>
      simp [id] at found
      simp [found, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some e =>
      dsimp only [id] at found
      simp only [found, Option.map_some, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, lift] at run
      have add := U64.checked_add_bv_spec m e.descriptor.size_bytes
      cases step : U64.checked_add m e.descriptor.size_bytes with
      | none => simp [step, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | some subtotal =>
        rw [step] at add
        simp only [step, bind_ok] at run
        obtain ⟨j, inc, run⟩ := bound run
        have val : j.val = i.val + 1 := by
          have h := UScalar.add_equiv i 1#usize
          rw [inc] at h
          exact h.2.1
        rw [restore_from inv run, val, add.2.1, List.drop_eq_getElem_cons more]
        rw [bytes, bytes, List.filterMap_cons]
        simp [enqueued, found, QueueRole.packetOf, Nat.add_assoc]
  · rename_i stop
    cases same run
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_gt stop), bytes]
termination_by (left.val ++ right.val).length - i.val
decreasing_by omega

theorem restored {q : image.SwitchQueueState} (inv : StoreInv payloadOf x.packets)
    (run : scalar.restore_queue x.packets node q = ok (.Ok (n, b))) :
    n.val = bytes x q.queue.contents := by
  unfold scalar.restore_queue at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨left, right⟩, cut, run⟩ := bound run
  have order : left.val ++ right.val = q.queue.contents := by
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · cases same cut; simp [Slice.from_val]
    · simp at cut
  simp only [uncurry, scalar.pfc.order.restore] at run
  obtain ⟨_, _, run⟩ := bound run
  simpa [order] using restore_from inv run

end DispatchProof.AdaptiveArm
