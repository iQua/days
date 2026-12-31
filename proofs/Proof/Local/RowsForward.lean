import Proof.Local.RowsState

/-! # The serial handover with other replies already in flight

Both calls here use the whole-state dispatcher. Each one takes the same reply and puts it at the
same destination. A put which succeeds on the full table cannot collide with a hidden key. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.HostArm (states entered)
open DispatchProof.SwitchArm (ReplyTable)
open scalar.sack.TransitionState (live_sack put_sack take_sack forward_sack)

variable {R : Owed} {bit : Bool} {g k : State} {n : Node} {q : event.PayloadId} {row : image.SackReply}
  {t : ReplyTable} {b : ReplyBack}

theorem Owing.live (O : Owing R g k) (read : live_sack g n bit = ok (.Ok t, b)) :
    Holding (R.table n bit) t ∧ ∃ c, live_sack k n bit = ok (.Ok (lessRows (R.table n bit) t), c) ∧
      ∀ u, Holding (R.table n bit) u → Owing R (b (.Ok u)) (c (.Ok (lessRows (R.table n bit) u))) := by
  have whole : scalar.TransitionState.local_state_slot g n = ok (.Ok (home n)) := by
    simp only [scalar.TransitionState.local_state_slot, O.whole, scalar.state_slot, lift, bind_ok]
  have other : scalar.TransitionState.local_state_slot k n = ok (.Ok (home n)) := by rw [O.rest]; exact whole
  unfold live_sack at read ⊢
  rw [whole, bind_ok] at read
  rw [other, bind_ok]
  cases kind : n.kind with
  | Host =>
    rw [kind] at read
    simp only [Owed.table, kind]
    opens at read
    obtain ⟨⟨o, back⟩, loan, read⟩ := bound read
    cases o with
    | none => obtain ⟨_, _, read⟩ := bound read; cases same read
    | some a =>
    obtain ⟨s, i⟩ := a
    have E := entered loan
    obtain ⟨c, entry⟩ := entry_at (hs := k.hosts) (i := home n) (s := lessHost (R.host (home n).val) s) (j := i)
      (O.hostAt E.state) (by rw [HostArm.layout_indices O.laid]; exact E.index)
    rw [entry, bind_ok]
    opens at read
    cases bit with
    | true =>
      simp only [ite_true] at read ⊢
      obtain ⟨⟨o, set⟩, get, read⟩ := bound read
      cases o with
      | none => obtain ⟨_, _, read⟩ := bound read; cases same read
      | some p =>
      cases same read
      unfold image.HostState.falcon_mut at get ⊢
      rcases port : s.swift_receivers with _ | ⟨rows, _ | fh⟩ <;> rw [port] at get <;> cases same get
      have held := O.hostHas _ _ E.state true
      unfold hostRows at held
      rw [port] at held
      simp only [lessHost, port, lessEnds, Option.map_some, lessSwift, lessFalcon, bind_ok, uncurry]
      refine ⟨held, _, rfl, fun u H => .of_filters O.whole ?_ ?_ O.filterSwitches⟩
      · dsimp only; rw [O.rest]
      · exact Rows.store O.filterHosts ⟨E, _, entered entry⟩ rfl (O.hostHas _ _ E.state false) H
    | false =>
      simp only [Bool.false_eq_true, ite_false] at read ⊢
      obtain ⟨⟨o, set⟩, get, read⟩ := bound read
      cases o with
      | none => obtain ⟨_, _, read⟩ := bound read; cases same read
      | some p =>
      cases same read
      change image.TcpReceivers.sack_mut s.tcp_receivers = _ at get
      cases h : s.tcp_receivers <;> rw [h] at get <;> cases same get
      have held := O.hostHas _ _ E.state false
      unfold hostRows at held
      rw [h] at held
      simp only [lessHost, h, lessReceivers, image.TcpReceivers.sack_mut, bind_ok]
      refine ⟨held, _, rfl, fun u H => .of_filters O.whole ?_ ?_ O.filterSwitches⟩
      · dsimp only; rw [O.rest]
      · exact Rows.store O.filterHosts ⟨E, _, entered entry⟩ rfl H (O.hostHas _ _ E.state true)
  | Switch =>
    rw [kind] at read
    simp only [Owed.table, kind]
    opens at read
    obtain ⟨⟨s, back⟩, loan, read⟩ := bound read
    obtain ⟨_, entry, _, v, _, c, eq, rfl, site, S, Q⟩ := Rows.switch_mut O.filterSwitches _ loan trivial
    cases eq
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) k.switch_states (home n) = _ from entry, bind_ok]
    opens at read
    obtain ⟨⟨a, backQ⟩, first, read⟩ := bound read
    obtain ⟨_, next, _, _, cQ, eq, rfl, bay, _⟩ := Rows.queue_mut Q _ first trivial
    cases eq
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) v 0#usize = _ from next, bind_ok]
    opens at read
    cases h : a.pfc with
    | none => rw [h] at read; obtain ⟨_, _, read⟩ := bound read; cases same read
    | some control =>
    rw [h] at read
    cases control with
    | Sack p =>
      cases same read
      have held := Q.has _ bay.here
      unfold portRows at held
      rw [h] at held
      simp only [filterLink, show (0#usize).val = 0 from rfl, ite_true, lessControl]
      refine ⟨held, _, rfl, fun u H => .of_filters O.whole ?_ O.filterHosts ?_⟩
      · dsimp only; rw [O.rest]
      · exact Rows.store_switch S site rfl (Rows.give_queue Q bay rfl (fun _ => H))
    | _ => obtain ⟨_, _, read⟩ := bound read; cases same read

namespace Rows

@[agree] theorem take (O : Owing R g k) (own : R.at n q.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (take_sack g n q bit) (take_sack k n q bit) := by
  rintro ⟨_, x⟩ run ⟨a, rfl⟩
  obtain ⟨_, _, u, live, remove, rfl⟩ := take_parts run
  obtain ⟨held, c, read, write⟩ := O.live live
  obtain ⟨⟨o, v⟩, remove', eq, next, has⟩ := held.remove (Owed.clear own bit) _ remove trivial
  dsimp only at eq next has
  subst o v
  refine ⟨(.Ok a, _), ?_, a, a, rfl, rfl, rfl, write u has⟩
  unfold take_sack
  rw [read, bind_ok]
  dsimp only [uncurry]
  rw [show alloc.collections.btree.map.BTreeMap.remove _ _ _ _ _ _ = _ from remove', bind_ok]
  simp only [uncurry, core.option.Option.ok_or, bind_ok]

@[agree] theorem put (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (put_sack g n q row) (put_sack k n q row) := by
  rintro ⟨_, x⟩ run ⟨⟨⟩, rfl⟩
  obtain ⟨_, _, u, live, insert, rfl⟩ := put_parts run
  obtain ⟨held, c, read, write⟩ := O.live live
  obtain ⟨insert', has⟩ := held.insert insert
  refine ⟨(.Ok (), _), ?_, (), (), rfl, rfl, rfl, write u has⟩
  unfold HostArm.SackTable.tagged at read insert'
  simp only [put_sack, image.SackReply.is_bitmap, bind_ok]
  rw [read, bind_ok]
  dsimp only [uncurry]
  rw [show alloc.collections.btree.map.BTreeMap.insert _ _ _ _ _ = _ from insert', bind_ok]
  rfl

@[agree] theorem node {id : event.NodeId} (O : Owing R g k) :
    Follow (Calls Eq) (scalar.TransitionState.node g id) (scalar.TransitionState.node k id) := by
  rw [O.rest]
  exact fun a x _ => ⟨a, x, rfl⟩

@[agree] theorem forward {target} {p : Packet} (O : Owing R g k) (own : R.at n p.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (forward_sack g n target p) (forward_sack k n target p) := by
  unfold forward_sack
  walk

end Rows
end LocalProof
