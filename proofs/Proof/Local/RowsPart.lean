import Proof.Local.RowsChange

/-! # Taking a row at the outgoing worker and putting it back at the receiving worker -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same waitingPackets high)
open DispatchProof.HostArm (entered)
open DispatchProof.SwitchArm (ReplyTable)
open scalar.sack.TransitionState (live_sack put_sack take_sack)

variable {n : Node} {bit : Bool} {R : Owed} {g k z z₁ l l₁ : State} {q : event.PayloadId}
  {row row' : image.SackReply} {t : ReplyTable} {b : ReplyBack}

/-- A successful worker access identifies its seat. The serial side lends exactly that table,
and writing any table back on both sides preserves the worker's part. -/
theorem Part.live (P : Part n k l) (read : live_sack l n bit = ok (.Ok t, b)) :
    ∃ c, live_sack k n bit = ok (.Ok t, c) ∧ ∀ u, Part n (c (.Ok u)) (b (.Ok u)) := by
  have T := P.twin nothing fun _ h => h.elim
  have whole : scalar.TransitionState.local_state_slot k n = ok (.Ok (home n)) := by
    simp only [scalar.TransitionState.local_state_slot, P.whole, scalar.state_slot, lift, bind_ok]
  have local' : scalar.TransitionState.local_state_slot l n = ok (.Ok 0#usize) := by
    rw [scalar.TransitionState.local_state_slot, P.mine, local_slot_self]
  unfold live_sack at read ⊢
  rw [local', bind_ok] at read
  rw [whole, bind_ok]
  cases kind : n.kind with
  | Host =>
    rw [kind] at read
    opens at read
    obtain ⟨⟨o, back⟩, loan, read⟩ := bound read
    cases o with
    | none => obtain ⟨_, _, read⟩ := bound read; cases same read
    | some a =>
    obtain ⟨s, i⟩ := a
    have E := entered loan
    obtain ⟨s', here, rest⟩ := Option.bind_eq_some_iff.mp (P.hosts _ (seat_entered E))
    obtain ⟨i', slot, eq⟩ := Option.map_eq_some_iff.mp rest
    cases eq
    obtain ⟨c, entry⟩ := entry_at here slot
    rw [entry, bind_ok]
    opens at read
    cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true] at read ⊢
    all_goals
      obtain ⟨⟨o, set⟩, get, read⟩ := bound read
      rw [get, bind_ok]
      cases o with
      | none => obtain ⟨_, _, read⟩ := bound read; cases same read
      | some p =>
        cases same read
        refine ⟨_, rfl, fun u => Twin.part ?_ (A := nothing) (o := (k, l))⟩
        apply T.host' (entered entry) E rfl
        first
          | rfl
          | unfold image.HostState.falcon_mut at get
            rcases port : s.swift_receivers with _ | ⟨_, _ | _⟩ <;> rw [port] at get <;> cases same get <;> rfl
  | Switch =>
    rw [kind] at read
    opens at read
    obtain ⟨⟨s, back⟩, loan, read⟩ := bound read
    obtain ⟨c, entry⟩ := mut_of (v := k.switch_states) (i := home n) (P.switches _ (mut_get loan).1)
    have keys := index_mut_agree P.switches _ _ entry loan
    cases keys with
    | mk K =>
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) k.switch_states (home n) = _ from entry, bind_ok]
    opens at read
    obtain ⟨⟨a, backQ⟩, first, read⟩ := bound read
    rw [first, bind_ok]
    opens at read
    cases h : a.pfc with
    | none => rw [h] at read; obtain ⟨_, _, read⟩ := bound read; cases same read
    | some control =>
    rw [h] at read
    cases control with
    | Sack p =>
      cases same read
      refine ⟨_, rfl, fun u => Twin.part (T.switch K _ (.put rfl first ?_))⟩
      simp only [waitingPackets, h, high]
    | _ => obtain ⟨_, _, read⟩ := bound read; cases same read

/-- Taking a row on the worker also gives a successful serial take. -/
theorem Part.take_row (P : Part n z l) (take : take_sack l n q bit = ok (.Ok row, l₁)) :
    ∃ z₁, take_sack z n q bit = ok (.Ok row, z₁) ∧ Part n z₁ l₁ := by
  obtain ⟨_, _, u, live, removed, rfl⟩ := take_parts take
  obtain ⟨c, read, after⟩ := P.live live
  refine ⟨_, ?_, after u⟩
  unfold take_sack
  rw [read, bind_ok]
  dsimp only [uncurry]
  rw [show alloc.collections.btree.map.BTreeMap.remove _ _ _ _ _ _ = _ from removed, bind_ok]
  simp only [uncurry, core.option.Option.ok_or, bind_ok]

/-- The two takes have the same result and preserve the worker's part. -/
theorem Part.takes (P : Part n z l) (take : take_sack z n q bit = ok (.Ok row, z₁))
    (take' : take_sack l n q bit = ok (.Ok row', l₁)) : row' = row ∧ Part n z₁ l₁ := by
  obtain ⟨_, serial, part⟩ := P.take_row take'
  cases same (serial.symm.trans take)
  exact ⟨rfl, part⟩

/-- One message at a merge. The same entry is restored in the filtered state and in the
worker, and no other LP needs to change. -/
theorem Part.puts_row (O : Owing R g k) (due : R.table n (HostArm.SackTable.tagged row) q.val = some row) (P : Part n k l)
    (put : put_sack l n q row = ok (.Ok (), l₁)) :
    ∃ k₁, Owing (R.drop n q.val row) g k₁ ∧ Part n k₁ l₁ ∧ ∀ j l', Apart n j → Part j k l' → Part j k₁ l' := by
  obtain ⟨_, _, u, live, insert, rfl⟩ := put_parts put
  obtain ⟨c, read, after⟩ := P.live live
  refine ⟨_, O.receive P.whole due ?_, after u, fun _ _ => (live_write P.whole read u).aside⟩
  unfold HostArm.SackTable.tagged at read
  simp only [put_sack, image.SackReply.is_bitmap, bind_ok]
  rw [read, bind_ok]
  dsimp only [uncurry]
  rw [show alloc.collections.btree.map.BTreeMap.insert _ _ _ _ _ = _ from insert, bind_ok]
  rfl

end LocalProof
