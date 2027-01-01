import Proof.Round.Whole
import Proof.PacketStore.Shipped2
import Proof.Local.RowsLive

/-! # What the round loop does to the packet table and to the path choices

`install_packet`, `spray_packet_choice` and `install_spray_choice`. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof RoundProof StoreProof
open DispatchProof.Completion (bound same choiceOf choiceInst choiceCopy choice_reads)
open DispatchProof.SwitchArm (packets saved)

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
    refine ⟨l.packets, rfl, fun inv => ⟨inv, fun q => (ite_eq_right fun ⟨is, none'⟩ => ?_).symm, fun _ => rfl⟩⟩
    subst is
    simp only [packets, specOf, ← found inv, Option.map_some] at none'
    cases none'
  | none =>
    obtain ⟨⟨before, ps⟩, insert, run⟩ := bound run
    cases same run
    refine ⟨ps, rfl, fun inv => ?_⟩
    obtain ⟨t, step, inv', view, _⟩ := store_insert residentInst copyInst payloadOf reads l.packets inv ⟨d, none, 0#u64, 0#u32, false⟩
      (store_insert_room residentInst copyInst payloadOf reads l.packets inv _ insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    have at' (q : Nat) : storeView ps q = ((storeMap payloadOf l.packets).put d.id.val ⟨d, none, 0#u64, 0#u32, false⟩) q := by rw [storeView_eq, view]; rfl
    refine ⟨inv', fun q => ?_, fun q => ?_⟩
    swap
    · simp only [saved, at', StoreSpec.Map.put]
      by_cases is : q = d.id.val
      · subst is; simp only [← found inv, ite_true, Option.map_none]; rfl
      · simp only [is, ite_false, storeView_eq]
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
    exact ⟨l.spray, rfl, rfl, rfl, fun _ => rfl, fun inv => ⟨inv, fun _ => id, fun q => by simp [has]⟩⟩
  | some rt =>
    simp only [has] at run
    obtain ⟨⟨o, ps⟩, insert, run⟩ := bound run
    cases same run
    refine ⟨_, rfl, by simp [has], by rw [has]; rfl, fun f => by simp only [flowed, has]; rfl, fun inv => ?_⟩
    obtain ⟨t, step, inv', view, _⟩ := store_insert choiceInst choiceCopy choiceOf choice_reads rt.packets (inv rt has) e
      (store_insert_room choiceInst choiceCopy choiceOf choice_reads rt.packets (inv rt has) e insert)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (same (insert.symm.trans step))
    refine ⟨by rintro _ ⟨⟩; exact inv', fun q => by simp [Archived, has], fun q => ?_⟩
    simp only [picked, has, Option.bind_some, Option.isSome_some, and_true, view, StoreSpec.Map.put]
    rfl

/-! ## SACK blocks travel independently of the packet store and the path choices -/

open scalar.sack.TransitionState (live_sack take_sack put_sack)

variable {n : Node} {q : event.PayloadId} {row : image.SackReply}

/-- The live table is borrowed from the host or from the first switch port. Changing the
    packets or the sprayer before the borrow is the same as changing them after the write. -/
private theorem live_tables {t back bit} (read : live_sack l n bit = ok (.Ok t, back)) (ps : Packets) (sp : Option scalar.SprayRuntime) :
    ∃ write, live_sack { l with packets := ps, spray := sp } n bit = ok (.Ok t, write) ∧
      ∀ u, write (.Ok u) = { back (.Ok u) with packets := ps, spray := sp } := by
  unfold live_sack at read ⊢
  obtain ⟨r, slot, read⟩ := bound read
  rw [show scalar.TransitionState.local_state_slot { l with packets := ps, spray := sp } n = ok r from slot, bind_ok]
  cases r with
  | Err => cases same read
  | Ok i =>
  cases kind : n.kind with
  | Host =>
    rw [kind] at read
    opens at read
    obtain ⟨⟨o, b⟩, loan, read⟩ := bound read
    rw [loan, bind_ok]
    cases o with
    | none => obtain ⟨_, _, read⟩ := bound read; cases same read
    | some a =>
    obtain ⟨s, j⟩ := a
    opens at read
    cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true] at read ⊢
    all_goals
      obtain ⟨⟨o, b'⟩, get, read⟩ := bound read
      rw [get, bind_ok]
      cases o with
      | none => obtain ⟨_, _, read⟩ := bound read; cases same read
      | some p => cases same read; exact ⟨_, rfl, fun _ => rfl⟩
  | Switch =>
    rw [kind] at read
    opens at read
    obtain ⟨⟨s, b⟩, loan, read⟩ := bound read
    rw [loan, bind_ok]
    opens at read
    obtain ⟨⟨a, b'⟩, first, read⟩ := bound read
    rw [first, bind_ok]
    opens at read
    cases h : a.pfc with
    | none => rw [h] at read; obtain ⟨_, _, read⟩ := bound read; cases same read
    | some control =>
    rw [h] at read
    cases control with
    | Sack p => cases same read; exact ⟨_, rfl, fun _ => rfl⟩
    | _ => obtain ⟨_, _, read⟩ := bound read; cases same read

theorem take_tables {bit} (run : take_sack l n q bit = ok (.Ok row, l')) :
    l'.packets = l.packets ∧ l'.spray = l.spray ∧
    ∀ ps, take_sack { l with packets := ps } n q bit = ok (.Ok row, { l' with packets := ps }) := by
  obtain ⟨_, _, u, read, removed, rfl⟩ := take_parts run
  have rest := (Rowed.live read u).rest
  refine ⟨by rw [rest], by rw [rest], fun ps => ?_⟩
  obtain ⟨write, live, eq⟩ := live_tables read ps l.spray
  unfold take_sack
  rw [live, bind_ok]
  dsimp only [uncurry]
  rw [show alloc.collections.btree.map.BTreeMap.remove _ _ _ _ _ _ = _ from removed, bind_ok]
  simp only [uncurry, core.option.Option.ok_or, bind_ok, eq]
  rw [rest]

theorem put_tables (run : put_sack l n q row = ok (.Ok (), l')) :
    l'.spray = l.spray ∧ ∀ sp, put_sack { l with spray := sp } n q row = ok (.Ok (), { l' with spray := sp }) := by
  obtain ⟨_, _, u, read, insert, rfl⟩ := put_parts run
  have rest := (Rowed.live read u).rest
  refine ⟨by rw [rest], fun sp => ?_⟩
  obtain ⟨write, live, eq⟩ := live_tables read l.packets sp
  unfold HostArm.SackTable.tagged at live
  simp only [put_sack, image.SackReply.is_bitmap, bind_ok]
  rw [live, bind_ok]
  dsimp only [uncurry]
  rw [show alloc.collections.btree.map.BTreeMap.insert _ _ _ _ _ = _ from insert, bind_ok]
  simp only [uncurry, eq]
  rw [rest]

end RoundCode
