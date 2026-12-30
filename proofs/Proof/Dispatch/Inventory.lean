import Proof.Dispatch.Host
import Proof.PacketStore.Shipped2

/-! # The packet in service and its residency

Scalar shares the packet store across the event loop. A service adds a transmitter and returns the descriptor of the
packet. A completion removes one transmitter with `partitioned = false`. This is the physical residency count, distinct
from the proof's abstract LP owners. -/

namespace DispatchProof.Host

open Aeneas Aeneas.Std Result RustTime RustTime.scalar StoreProof
open PfcControl.Reception ServiceProof EventProof

abbrev Packets := packet_store.PacketStore ResidentPacket

theorem start {t u : Packets} (inv : StoreInv payloadOf t) {node : event.NodeId}
    {id : event.PayloadId} {p : image.PacketDescriptor}
    (call : residency.start shippedStore t node id = ok (.Ok p, u)) :
    StoreInv payloadOf u ∧
      StoreSpec.start (specOf storeView t) id.val = .ok (p, specOf storeView u) ∧
      p.id = id := by
  have step := shipped_start t inv node id
  unfold Refines at step
  cases eq : StoreSpec.start (specOf storeView t) id.val with
  | error err =>
    rw [eq] at step
    obtain ⟨_, bad, _⟩ := step
    cases ok_injective (call.symm.trans bad)
  | ok pair =>
    obtain ⟨q, m⟩ := pair
    rw [eq] at step
    obtain ⟨v, run, iv, same⟩ := step
    cases ok_injective (call.symm.trans run)
    refine ⟨iv, by rw [same]; rfl, ?_⟩
    unfold StoreSpec.start specOf at eq
    cases look : storeView t id.val with
    | none => simp [look] at eq
    | some x =>
      have key := packet_store_ops.keys t inv _ _ look
      simp only [look, Option.map_some] at eq
      split at eq
      · contradiction
      · cases eq; exact UScalar.eq_of_val_eq key

theorem finish {t u : Packets} (inv : StoreInv payloadOf t) {node : event.NodeId}
    {id : event.PayloadId} {p : image.PacketDescriptor}
    (call : residency.finish shippedStore t node id false = ok (.Ok p, u)) :
    StoreInv payloadOf u ∧
      ∃ resident, StoreSpec.finish (specOf storeView t) id.val false =
        .ok (resident, specOf storeView u) ∧ p = sent (storeView t id.val) resident := by
  have step := shipped_finish t inv node id false
  unfold Refines at step
  cases eq : StoreSpec.finish (specOf storeView t) id.val false with
  | error err =>
    rw [eq] at step
    obtain ⟨_, bad, _⟩ := step
    cases ok_injective (call.symm.trans bad)
  | ok m =>
    rw [eq] at step
    obtain ⟨v, run, iv, same⟩ := step
    cases ok_injective (call.symm.trans run)
    exact ⟨iv, m.1, by rw [same], rfl⟩

end DispatchProof.Host
