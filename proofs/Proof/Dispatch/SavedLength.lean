import Proof.Dispatch.Completion

/-! # The saved length across transmission completion

The packet store specification projects away `before_trim`. Recover just the
additional fact needed when decoding an upstream service slot. Finishing one
packet leaves all other entries intact and clears this header's saved size. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime Completion StoreProof

abbrev PacketTable := packet_store.PacketStore scalar.ResidentPacket

/-- The saved size is independent of the current descriptor. -/
def saved (t : PacketTable) (p : Nat) : U32 :=
  ((storeView t p).map (·.before_trim)).getD 0#u32

structure FinishedAt (t u : PacketTable) (p : Nat) : Prop where
  other : ∀ q, q ≠ p → storeView u q = storeView t q
  here : storeView u p = none ∨ ∃ r z, storeView t p = some r ∧ storeView u p = some (finished r z)

private theorem put_finish {t u : PacketTable} {p : Nat} {r : scalar.ResidentPacket} {z : U64}
    (old : storeView t p = some r) (write : storeView u = (storeView t).put p (finished r z)) :
    FinishedAt t u p := by
  refine ⟨fun q ne => ?_, .inr ⟨r, z, old, ?_⟩⟩ <;> simp_all [StoreSpec.Map.put]

private theorem drop_finish {t u : PacketTable} {p : Nat}
    (erase : storeView u = (storeView t).erase p) : FinishedAt t u p := by
  refine ⟨fun q ne => ?_, .inl ?_⟩ <;> simp_all [StoreSpec.Map.erase]

/-- The raw side of `shipped_finish`, also when the packet is removed. -/
theorem finish_raw {t u : PacketTable} {node : event.NodeId} {id : event.PayloadId}
    {d : image.PacketDescriptor} (inv : StoreInv payloadOf t)
    (run : scalar.residency.finish shippedStore t node id false = ok (.Ok d, u)) :
    FinishedAt t u id.val := by
  obtain ⟨back, read, _, write⟩ := packet_store_ops.get_mut t id inv
  dsimp only [shippedStore] at read
  unfold scalar.residency.finish at run
  cases old : storeView t id.val with
  | none => simp [read, old] at run
  | some r =>
    cases sub : U64.checked_sub r.transmitters 1#u64 with
    | none =>
      simp [read, old, sub, lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some z =>
      have key := UScalar.eq_of_val_eq (packet_store_ops.keys t inv _ _ old)
      obtain ⟨valid, view⟩ := write (finished r z) (by simpa [finished] using key) (by simp [old])
      simp only [read, old, sub, lift, bind_ok, uncurry, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, finish_descriptor, Bool.false_eq_true, ite_false] at run
      obtain ⟨v, removed, _, gone⟩ := packet_store_ops.remove _ id valid
      dsimp only [shippedStore] at removed
      have erased : FinishedAt t v id.val := drop_finish (by rw [gone, view, erase_put])
      have kept := put_finish old view
      split at run
      · split at run
        · rw [removed, bind_ok] at run
          cases same run
          exact erased
        · cases same run; exact kept
      · cases same run; exact kept

theorem finish_transmission_raw {x y : Rust} {node : event.NodeId} {id : event.PayloadId}
    {d : image.PacketDescriptor} (whole : x.local_node = none) (inv : StoreInv payloadOf x.packets)
    (run : scalar.TransitionState.finish_transmission x node id = ok (.Ok d, y)) :
    FinishedAt x.packets y.packets id.val := by
  unfold scalar.TransitionState.finish_transmission at run
  obtain ⟨⟨r, ps⟩, call, run⟩ := bound run
  cases same run
  simp only [whole, core.option.Option.is_some, Option.isSome_none] at call
  exact finish_raw inv call

end DispatchProof.SwitchArm
