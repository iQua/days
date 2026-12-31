import Proof.Local.RowsPart

/-! # The serial take also succeeds at the worker

A part identifies every occupied entry. Given the worker's seat, it supplies the reverse
lookup as well. No check on the number of rows for the destination is needed. -/

namespace LocalProof
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (ReplyTable)
open scalar.sack.TransitionState (live_sack take_sack)

variable {n : Node} {bit : Bool} {z z₁ l l₁ : State} {t : ReplyTable} {b : ReplyBack}
  {q : event.PayloadId} {row : image.SackReply}

theorem Part.local_live (P : Part n z l) (seated : n.kind = .Host → seats l.hosts 0 ≠ none)
    (placed : n.kind = .Switch → vec l.switch_states 0 ≠ none) (read : live_sack z n bit = ok (.Ok t, b)) :
    ∃ c, live_sack l n bit = ok (.Ok t, c) := by
  have slot : scalar.TransitionState.local_state_slot l n = ok (.Ok 0#usize) := by
    rw [scalar.TransitionState.local_state_slot, P.mine, local_slot_self]
  unfold live_sack
  rw [slot, bind_ok]
  cases live_write P.whole read t with
  | host kind form _ _ here _ =>
    obtain ⟨pair, seat⟩ := Option.ne_none_iff_exists'.mp (seated kind)
    have there := P.hosts _ seat
    unfold seats at there
    rw [here] at there
    obtain ⟨s, atS, rest⟩ := Option.bind_eq_some_iff.mp seat
    obtain ⟨j, atJ, rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp there
    cases eq
    obtain ⟨c, entry⟩ := entry_at (hs := l.hosts) (i := 0#usize) atS atJ
    cases form <;> simp only [kind, entry, bind_ok, uncurry, Bool.false_eq_true, ite_false, ite_true, image.TcpReceivers.sack_mut, image.HostState.falcon_mut] <;> exact ⟨_, rfl⟩
  | port kind _ here first _ _ =>
    obtain ⟨s, seat⟩ := Option.ne_none_iff_exists'.mp (placed kind)
    have there := P.switches _ seat
    unfold vec at there
    rw [here] at there
    cases there
    obtain ⟨c, entry⟩ := mut_of (v := l.switch_states) (i := 0#usize) seat
    obtain ⟨d, loan⟩ := mut_of (i := 0#usize) first
    simp only [kind]
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) _ _ = _ from entry, bind_ok]
    dsimp only [uncurry]
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) _ _ = _ from loan, bind_ok]
    exact ⟨_, rfl⟩

/-- A worker with its LP entry cannot miss a live reply that the serial take found. -/
theorem Part.take_available (P : Part n z l) (seated : n.kind = .Host → seats l.hosts 0 ≠ none)
    (placed : n.kind = .Switch → vec l.switch_states 0 ≠ none)
    (take : take_sack z n q bit = ok (.Ok row, z₁)) :
    ∃ l₁, take_sack l n q bit = ok (.Ok row, l₁) ∧ Part n z₁ l₁ := by
  obtain ⟨_, _, u, read, remove, _⟩ := take_parts take
  obtain ⟨c, localRead⟩ := P.local_live seated placed read
  have run : take_sack l n q bit = ok (.Ok row, c (.Ok u)) := by
    unfold take_sack
    rw [localRead, bind_ok]
    dsimp only [uncurry]
    rw [show alloc.collections.btree.map.BTreeMap.remove _ _ _ _ _ _ = _ from remove, bind_ok]
    simp only [uncurry, core.option.Option.ok_or, bind_ok]
  exact ⟨_, run, (P.takes take run).2⟩

/-- In a returning execution the switch lookup itself supplies placement. The host seat
is the one already required at the start of a round. -/
theorem Part.take_result {r : core.result.Result image.SackReply scalar.ExecutionError}
    (P : Part n z l) (seated : n.kind = .Host → seats l.hosts 0 ≠ none)
    (take : take_sack z n q bit = ok (.Ok row, z₁)) (run : take_sack l n q bit = ok (r, l₁)) :
    r = .Ok row ∧ Part n z₁ l₁ := by
  have placed : n.kind = .Switch → vec l.switch_states 0 ≠ none := by
    intro kind
    have slot : scalar.TransitionState.local_state_slot l n = ok (.Ok 0#usize) := by
      rw [scalar.TransitionState.local_state_slot, P.mine, local_slot_self]
    unfold take_sack at run
    obtain ⟨_, access, _⟩ := bound run
    unfold live_sack at access
    rw [slot, bind_ok, kind] at access
    opens at access
    obtain ⟨⟨s, _⟩, entry, _⟩ := bound access
    exact Option.ne_none_iff_exists'.mpr ⟨s, (mut_get entry).1⟩
  obtain ⟨_, run', part⟩ := P.take_available seated placed take
  cases same (run'.symm.trans run)
  exact ⟨rfl, part⟩

end LocalProof
