import Proof.Dispatch.SavedLength

/-! # Saved lengths during packet insertion, service and retirement

Starting a transmission increments the count only. An insertion uses
a fresh id with no saved length. Terminal marking can erase an entry,
but does not change the length of any retained entry. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime Completion StoreProof

variable {t u : PacketTable} {node : event.NodeId} {id : event.PayloadId}
  {d : image.PacketDescriptor} {time : Option U64}

theorem saved_put {p : Nat} {v : scalar.ResidentPacket}
    (view : storeView u = (storeView t).put p v) (old : v.before_trim = saved t p) :
    saved u = saved t := by
  funext q
  by_cases eq : q = p
  · subst q
    simp only [saved, view, StoreSpec.Map.put, ite_true, Option.map_some, Option.getD_some]
    exact old
  · simp [saved, view, StoreSpec.Map.put, eq]

theorem start_saved (inv : StoreInv payloadOf t)
    (run : scalar.residency.start shippedStore t node id = ok (.Ok d, u)) :
    saved u = saved t := by
  obtain ⟨back, read, _, write⟩ := packet_store_ops.get_mut t id inv
  dsimp only [shippedStore] at read
  unfold scalar.residency.start at run
  cases old : storeView t id.val with
  | none => simp [read, old] at run
  | some v =>
    cases add : U64.checked_add v.transmitters 1#u64 with
    | none =>
      simp [read, old, add, lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some z =>
      have key : v.descriptor.id = id := UScalar.eq_of_val_eq (packet_store_ops.keys t inv _ _ old)
      obtain ⟨_, view⟩ := write { v with transmitters := z } key (by simp [old])
      simp only [read, old, add, lift, bind_ok, uncurry, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch] at run
      cases same run
      exact saved_put view (by simp [saved, old])

theorem enter_saved (inv : StoreInv payloadOf t)
    (run : scalar.residency.enter shippedStore t d time = ok (.Ok (), u)) :
    saved u = saved t := by
  have read := packet_store_ops.contains t d.id inv
  dsimp only [shippedStore] at read
  unfold scalar.residency.enter at run
  cases old : storeView t d.id.val with
  | some v => simp [read, old] at run
  | none =>
    simp only [read, old, bind_ok, Option.isSome_none, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨_, w⟩, put, run⟩ := bound run
    cases same run
    have fits := shipped_insert_room t inv _ put old
    obtain ⟨_, written, _, view⟩ := packet_store_ops.insert t _ inv (fun _ => fits)
    cases same (put.symm.trans written)
    exact saved_put view (by simp [saved, old])

theorem terminal_saved (inv : StoreInv payloadOf t)
    (run : scalar.residency.terminal shippedStore t id = ok (.Ok (), u)) :
    ∀ p, storeView u p ≠ none → saved u p = saved t p := by
  obtain ⟨back, read, _, write⟩ := packet_store_ops.get_mut t id inv
  dsimp only [shippedStore] at read
  unfold scalar.residency.terminal at run
  cases old : storeView t id.val with
  | none => simp [read, old] at run
  | some v =>
    have key : v.descriptor.id = id := UScalar.eq_of_val_eq (packet_store_ops.keys t inv _ _ old)
    obtain ⟨valid, view⟩ := write { v with terminal := true } key (by simp [old])
    simp only [read, old, bind_ok, uncurry] at run
    split at run
    · obtain ⟨_, removed, _, gone⟩ := packet_store_ops.remove _ id valid
      dsimp only [shippedStore] at removed
      rw [removed, bind_ok] at run
      cases same run
      rw [view, erase_put] at gone
      intro p present
      by_cases eq : p = id.val
      · simp [gone, StoreSpec.Map.erase, eq] at present
      · simp [saved, gone, StoreSpec.Map.erase, eq]
    · cases same run
      exact fun p _ => congrFun (saved_put view (by simp [saved, old])) p

end DispatchProof.SwitchArm
