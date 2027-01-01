import Proof.Adaptive.Compare
import Proof.Adaptive.Refine

/-! # The whole pre-admission state transition -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open StoreProof (StoreInv Room store_get store_insert storeMap)

abbrev rankInst := scalar.SprayPacketEntry.Insts.Days_executorPacket_storeResident
abbrev rankCopy := scalar.SprayPacketEntry.Insts.CoreMarkerCopy

theorem rank_reads : StoreProof.Reads rankInst entryId := fun _ => rfl

theorem rank_read {a : Arrival} {rank} (h : Located a) (live : Ranks a rank) :
    a.x.spray_packet_choice a.id = ok (some rank) := by
  simp [scalar.TransitionState.spray_packet_choice, h.runtime,
    store_get rankInst rankCopy entryId rank_reads _ live.1, live.2, core.option.Option.map,
    scalar.TransitionState.spray_packet_choice.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SprayPacketEntryU32.call_once]

/-- Also applies to the first installation at injection, where space
for a new entry is needed. Replacing an existing rank needs no room. -/
theorem install_rank {x : State} {runtime : scalar.SprayRuntime} (id : event.PayloadId) (value : U32)
    (live : x.spray = some runtime) (inv : StoreInv entryId runtime.packets)
    (room : storeMap entryId runtime.packets id.val = none → Room runtime.packets) :
    ∃ packets, x.install_spray_choice id value = ok { x with spray := some { runtime with packets } } ∧
      StoreInv entryId packets ∧ storeMap entryId packets =
        (storeMap entryId runtime.packets).put id.val { payload := id, value } := by
  obtain ⟨packets, step, valid, effect, _⟩ :=
    store_insert rankInst rankCopy entryId rank_reads _ inv { payload := id, value } room
  refine ⟨packets, ?_, valid, effect⟩
  simp only [scalar.TransitionState.install_spray_choice, live, step, bind_ok, uncurry_apply_pair]

theorem adaptive_choice_refines : ChoiceClaim := by
  intro a ep ports rank hop h
  obtain ⟨pkt, flow, packet, row, ends⟩ := h.toLocated.ends
  obtain ⟨i, j, x, y, z, p, st, probe, left, right, memory, pick, selected, saved, count, mem⟩ :=
    h.selection
  obtain ⟨r, refined⟩ := refine_refines h.wiring h.attached h.pending h.many mem
  have old := rank_read h.toLocated h.ranks
  obtain ⟨packets, write, valid, effect⟩ := install_rank a.id r h.runtime h.ranks.1 (by
    rw [h.ranks.2]; intro impossible; cases impossible)
  let after := { a.x with spray := some { a.runtime with
    packets, switches := a.runtime.switches.set a.slot st } }
  refine ⟨after, ?_⟩
  rw [h.toLocated.policy_on, ← and_assoc, and_self]
  refine ⟨?_, p, st, r, selected, saved, count, refined, packets, valid, effect, rfl⟩
  have update := StoreProof.vindex_mut a.runtime.switches a.slot
    (List.getElem?_eq_some_iff.mp h.record).1
  unfold Arrival.probe at probe
  unfold Arrival.measure at left right
  simp only [scalar.adaptive.TransitionState.choose_uplink, h.plan, h.toLocated.slot,
    bind_ok, core.result.Result.Insts.CoreOpsTry.branch, packet, h.routed pkt packet, Bool.false_eq_true,
    ↓reduceIte, lift, row, travels_forward,
    ends, uncurry_apply_pair, readVec h.attached.2, h.toLocated.state, probe, left, right]
  rcases memory with ⟨empty, rfl⟩ | ⟨m, last, load⟩
  · simp only [empty, pick, bind_ok, uncurry_apply_pair, old, refined.ran, write, update, after]
  · unfold Arrival.measure at load
    simp only [last, load, bind_ok, pick, uncurry_apply_pair,
      old, refined.ran, write, update, after]

end AdaptiveProof
