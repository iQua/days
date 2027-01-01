import Proof.Dispatch.AdaptiveRank
import Proof.Dispatch.ArrivalChoice

/-! # The frame of a switch choice

A successful comparison replaces an existing live entry. It cannot
allocate a choice for a new payload or retire any of the stored entries. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion
open DaysExecutor DispatchSpec EventProof SwitchArm
open StoreProof (storeMap StoreInv payloadOf)

variable {x w : State} {n : image.NodeDescriptor} {plan : spray.SprayImage}
  {rt : scalar.SprayRuntime} {st next : adaptive.AdaptiveState} {d : image.PacketDescriptor}
  {f : spray.SprayFlowState} {leaf i j p r r' : U32} {course : Course} {parent : Event}

/-- At the cut immediately before admission, the write has touched exactly
    the packet rank and this switch. Every other rank is still readable. -/
theorem Write.installed (before : Choosing x) (has : x.image.spray = some plan)
    (step : Write (arrival x n plan rt st d f leaf) w i j p next r r') :
    choiceAt rt d.id = some r ∧ ∃ ps,
      let rt' := { rt with packets := ps, switches := rt.switches.set (UScalar.cast .Usize n.state_slot) next }
      w = {x with spray := some rt'} ∧ Choosing w ∧
      choiceAt rt' d.id = some r' ∧ ∀ id : U64, id.val ≠ d.id.val → choiceAt rt' id = choiceAt rt id := by
  have runtime : x.spray = some rt := step.runtime
  let slot := UScalar.cast .Usize n.state_slot
  have row : rt.switches.val[slot.val]? = some st := step.record
  obtain ⟨picked, saved, _⟩ := step.picked
  obtain ⟨ps, inv, effect, eq⟩ := step.changed
  let rt' := { rt with packets := ps, switches := rt.switches.set slot next }
  change w = {x with spray := some rt'} at eq
  subst w
  have old : choiceAt rt d.id = some r := by
    unfold choiceAt
    have maps : storeMap choiceOf rt.packets d.id.val = some ⟨d.id, r⟩ := step.ranks.2
    rw [maps]
  change storeMap choiceOf ps = (storeMap choiceOf rt.packets).put d.id.val ⟨d.id, r'⟩ at effect
  have wrote : choiceAt rt' d.id = some r' := by simp [choiceAt, rt', effect, StoreSpec.Map.put]
  have kept (id : U64) (other : id.val ≠ d.id.val) : choiceAt rt' id = choiceAt rt id := by
    simp only [choiceAt, rt', effect, StoreSpec.Map.put, other, ↓reduceIte]
  have after : Choosing { x with spray := some rt' } :=
    ⟨fun _ e => by cases e; exact inv,
      Steered.kept (x := x) rfl (by rw [runtime]; rfl) before.steered,
      Remembers.write before.memory rfl has runtime (SprayProof.u32_to_usize_val n.state_slot)
        (List.getElem?_eq_some_iff.mp row).1 rfl saved step.many picked⟩
  exact ⟨old, ps, rfl, after, wrote, kept⟩

theorem frame (before : Choosing x) (has : x.image.spray = some plan)
    (store : StoreInv payloadOf x.packets)
    (step : Write (arrival x n plan rt st d f leaf) w i j p next r r')
    (update : ∀ rt', w.image = x.image → w.packets = x.packets → Choosing w → w.spray = some rt' →
      choiceAt rt' d.id = some r' → ∀ old, chosenPath true x d.id.val = some old →
        Trip.Update (Trip.Shares x.image) course parent d.id.val old (chosenPath true w d.id.val)) :
    ArrivalChoice true x.image course parent x w := by
  have runtime : x.spray = some rt := step.runtime
  obtain ⟨old, ps, eq, after, wrote, kept⟩ := step.installed before has
  let rt' := { rt with packets := ps, switches := rt.switches.set (UScalar.cast .Usize n.state_slot) next }
  change w = {x with spray := some rt'} at eq
  subst w
  refine ⟨⟨_, rfl⟩, after, by rw [runtime]; rfl, ⟨rfl, fun _ => by simp only [entryNow, runtime, Option.bind_some]; rfl⟩,
    ?_, ?_, ?_⟩
  · intro id has'
    simp only [drawnFor, runtime, Option.bind_some] at has' ⊢
    by_cases hit : id.val = d.id.val
    · rw [UScalar.eq_of_val_eq hit, old]; simp
    · rw [← kept id hit]; exact has'
  · rintro k ⟨id, eq, _, present, gone⟩
    cases present
    exact ⟨id, eq, rt, runtime, gone⟩
  · intro k v chose
    by_cases here : k = d.id.val
    · subst k
      exact update rt' rfl rfl after rfl wrote _ chose
    left
    unfold chosenPath at chose ⊢
    change (packets x k).bind _ = _
    cases at' : packets x k with
    | none => simp [at'] at chose
    | some e =>
      rw [at'] at chose
      have other : e.descriptor.id.val ≠ d.id.val := by rw [stored_id store at']; exact here
      have same : HostArm.decodes true {x with spray := some rt'} e.descriptor =
          HostArm.decodes true x e.descriptor :=
        path_congr (x := x) (y := {x with spray := some rt'}) (d := e.descriptor) rfl before after (by rw [runtime]; exact congrArg some (kept e.descriptor.id other))
      simp only [Option.bind_some, same]
      exact chose

end DispatchProof.AdaptiveArm
