import Proof.Round.Whole
import Proof.PacketStore.Shipped2

/-! # What the round loop does to the packet table and to the path choices

`install_packet`, `spray_packet_choice` and `install_spray_choice`. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof RoundProof StoreProof
open DispatchProof.Completion (bound same choiceOf choiceInst choiceCopy choice_reads)
open DispatchProof.SwitchArm (packets)

abbrev State := scalar.TransitionState

variable {l l' : State}

/-- **`install_packet` puts the packet into the table** if the table does not have it. -/
theorem installed {d : image.PacketDescriptor} (run : scalar.TransitionState.install_packet l d = ok (.Ok (), l')) : Puts l l' d := by
  obtain ⟨o, get, run⟩ := bound run
  have found (inv : Stored l) : o = storeView l.packets d.id.val := by
    rw [storeView_eq]; exact same (get.symm.trans (store_get residentInst copyInst payloadOf reads l.packets inv d.id))
  cases o with
  | some old =>
    obtain ⟨b, _, run⟩ := bound run
    split at run
    swap
    · cases same run
    cases same run
    refine ⟨l.packets, rfl, fun inv => ⟨inv, fun q => (ite_eq_right fun ⟨is, none'⟩ => ?_).symm⟩⟩
    subst is
    simp only [packets, specOf, ← found inv, Option.map_some] at none'
    cases none'
  | none =>
    obtain ⟨⟨before, ps⟩, insert, run⟩ := bound run
    cases same run
    refine ⟨ps, rfl, fun inv => ?_⟩
    obtain ⟨t, step, inv', view, _⟩ := store_insert residentInst copyInst payloadOf reads l.packets inv ⟨d, none, 0#u64, false⟩
      (store_insert_room residentInst copyInst payloadOf reads l.packets inv _ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    refine ⟨inv', fun q => ?_⟩
    have at' : storeView ps q = ((storeMap payloadOf l.packets).put d.id.val ⟨d, none, 0#u64, false⟩) q := by rw [storeView_eq, view]; rfl
    simp only [packets, specOf, at', StoreSpec.Map.put]
    by_cases is : q = d.id.val
    · subst is; simp only [← found inv, ite_true, Option.map_none, and_self]; rfl
    · simp only [is, false_and, ite_false, storeView_eq]

/-- `packet_descriptor` reads the descriptor of a stored packet. -/
theorem resident {q : event.PayloadId} {d : image.PacketDescriptor} (inv : Stored l) (run : scalar.TransitionState.packet_descriptor l q = ok (.Ok d)) :
    ∃ y, packets l q.val = some y ∧ y.descriptor = d := by
  obtain ⟨o, get, run⟩ := bound run
  rw [store_get residentInst copyInst payloadOf reads l.packets inv q] at get
  cases same get
  obtain ⟨o, map, run⟩ := bound run
  rw [← storeView_eq] at map
  cases has : storeView l.packets q.val with
  | none => rw [has] at map; cases same map; cases same run
  | some e =>
    rw [has] at map
    obtain ⟨d', read, map⟩ := bound map
    cases same read
    cases same map
    have run : ok (core.result.Result.Ok e.descriptor) = ok (core.result.Result.Ok d) := run
    cases same run
    exact ⟨entryOf e, by simp only [packets, specOf, has, Option.map_some], rfl⟩

/-- `spray_packet_choice` reads the choice of a packet. -/
theorem chosen {b : event.PayloadId} {o : Option U32} (run : scalar.TransitionState.spray_packet_choice l b = ok o) (inv : Listed l) :
    picked l.spray b.val = o.map fun v => ⟨b, v⟩ := by
  unfold scalar.TransitionState.spray_packet_choice at run
  cases has : l.spray with
  | none => rw [has] at run; cases same run; rfl
  | some rt =>
    simp only [has] at run
    rw [store_get choiceInst choiceCopy choiceOf choice_reads rt.packets (inv rt has) b, bind_ok] at run
    change storeMap choiceOf rt.packets b.val = _
    cases at' : storeMap choiceOf rt.packets b.val with
    | none => rw [at'] at run; cases same run; rfl
    | some e =>
      rw [at'] at run
      obtain ⟨v, read, run⟩ := bound run
      cases same read
      cases same run
      have key : e.payload.val = b.val := by
        have inv := inv rt has
        cases store : rt.packets with
        | Small l => rw [store] at at'; exact (lookup_some at').2
        | Large s => rw [store] at at' inv; exact slabMap_key choiceOf inv at'
      obtain ⟨_, _⟩ := e
      cases UScalar.eq_of_val_eq key; rfl

/-- **`install_spray_choice` puts the choice into the table**, if there is a sprayer. -/
theorem picks {e : scalar.SprayPacketEntry} (run : scalar.TransitionState.install_spray_choice l e.payload e.value = ok l') : Picks l l' e := by
  unfold scalar.TransitionState.install_spray_choice at run
  cases has : l.spray with
  | none =>
    simp only [has] at run; cases same run
    exact ⟨l.spray, rfl, rfl, fun _ => rfl, fun inv => ⟨inv, fun q => by simp [has]⟩⟩
  | some rt =>
    simp only [has] at run
    obtain ⟨⟨o, ps⟩, insert, run⟩ := bound run
    cases same run
    refine ⟨_, rfl, by simp [has], fun f => by simp only [flowed, has]; rfl, fun inv => ?_⟩
    obtain ⟨t, step, inv', view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads rt.packets (inv rt has) e
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads rt.packets (inv rt has) e insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    refine ⟨by rintro _ ⟨⟩; exact inv', fun q => ?_⟩
    simp only [picked, has, Option.bind_some, Option.isSome_some, and_true, view, StoreSpec.Map.put]
    rfl

end RoundCode
