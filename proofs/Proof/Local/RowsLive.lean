import Proof.Local.RowsJoin

/-! # A successful write through the live reply table

A write touches a host or the first queue of a switch. Its description is symmetric, so the same
fact can be used when undoing the serial put and when installing the reply at a barrier. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.HostArm (states layout entered)
open DispatchProof.SwitchArm (ReplyTable)
open scalar.sack.TransitionState (live_sack put_sack take_sack)

abbrev ReplyBack := core.result.Result ReplyTable scalar.ExecutionError → State

/-- The family of host states obtained by changing just this table. -/
inductive HostLive : Bool → (ReplyTable → image.HostState) → Prop
  | sack (s : image.HostState) (p : image.SackHost) :
      HostLive false fun u => { s with tcp_receivers := .WithSack { p with live := u } }
  | bitmap (s : image.HostState) (rows : Slice image.SwiftReceiverState) (e : image.FalconHost) :
      HostLive true fun u => { s with swift_receivers := some ⟨rows, some { e with live := u }⟩ }

theorem HostLive.read {bit mk} (H : HostLive bit mk) (t : ReplyTable) : hostRows (mk t) bit = t := by
  cases H <;> rfl

/-- Only the live table at the home slot changes. -/
inductive LiveWrite (n : Node) (bit : Bool) (x y : State) (t u : ReplyTable) : Prop
  | host {mk : ReplyTable → image.HostState} (kind : n.kind = .Host) (form : HostLive bit mk)
      (rest : y = { x with hosts := y.hosts }) (laid : layout y.hosts = layout x.hosts)
      (here : (states x.hosts)[(home n).val]? = some (mk t))
      (write : states y.hosts = (states x.hosts).set (home n).val (mk u))
  | port {s : image.SwitchState} {v w : alloc.vec.Vec image.SwitchQueueState} {a : image.SwitchQueueState} {p : image.SackPort}
      (kind : n.kind = .Switch) (rest : y = { x with switch_states := y.switch_states })
      (here : x.switch_states.val[(home n).val]? = some { s with queues := v })
      (first : v.val[0]? = some { a with pfc := some (.Sack { p with live := t }) })
      (put : w.val = v.val.set 0 { a with pfc := some (.Sack { p with live := u }) })
      (write : y.switch_states.val = x.switch_states.val.set (home n).val { s with queues := w })

variable {n j : Node} {bit : Bool} {x y l : State} {t u : ReplyTable} {b : ReplyBack}
  {q : event.PayloadId} {row : image.SackReply}

private theorem reverse_set {α : Type} {xs ys : List α} {i : Nat} {a c : α}
    (h : xs[i]? = some a) (e : ys = xs.set i c) : ys[i]? = some c ∧ xs = ys.set i a := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [e, List.getElem?_set_self inside, List.set_set, ← eq, List.set_getElem_self]
  exact ⟨rfl, rfl⟩

theorem LiveWrite.symm (W : LiveWrite n bit x y t u) : LiveWrite n bit y x u t := by
  cases W with
  | host kind form rest laid here write =>
    obtain ⟨at', back⟩ := reverse_set here write
    exact .host kind form (by rw [rest]) laid.symm at' back
  | port kind rest here first put write =>
    obtain ⟨at', back⟩ := reverse_set here write
    obtain ⟨atQ, backQ⟩ := reverse_set first put
    exact .port kind (by rw [rest]) at' atQ backQ back

/-- A successful borrow and its write, for a serial state. -/
theorem live_write (whole : x.local_node = none) (read : live_sack x n bit = ok (.Ok t, b)) (u : ReplyTable) :
    LiveWrite n bit x (b (.Ok u)) t u := by
  unfold live_sack at read
  have slot : scalar.TransitionState.local_state_slot x n = ok (.Ok (home n)) := by
    simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok]
  rw [slot, bind_ok] at read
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
    opens at read
    cases bit with
    | true =>
      simp only [ite_true] at read
      obtain ⟨⟨o, set⟩, get, read⟩ := bound read
      cases o with
      | none => obtain ⟨_, _, read⟩ := bound read; cases same read
      | some p =>
      cases same read
      unfold image.HostState.falcon_mut at get
      rcases port : s.swift_receivers with _ | ⟨rows, _ | fh⟩ <;> rw [port] at get <;> cases same get
      exact .host kind (.bitmap s rows p) rfl (E.kept _) (by rw [← port]; exact E.state) (E.stored _ _)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at read
      obtain ⟨⟨o, set⟩, get, read⟩ := bound read
      cases o with
      | none => obtain ⟨_, _, read⟩ := bound read; cases same read
      | some p =>
      cases same read
      change image.TcpReceivers.sack_mut s.tcp_receivers = _ at get
      cases h : s.tcp_receivers <;> rw [h] at get <;> cases same get
      exact .host kind (.sack s p) rfl (E.kept _) (by rw [← h]; exact E.state) (E.stored _ _)
  | Switch =>
    rw [kind] at read
    opens at read
    obtain ⟨⟨s, back⟩, loan, read⟩ := bound read
    obtain ⟨here, write⟩ := SwitchArm.taken loan
    opens at read
    obtain ⟨⟨a, backQ⟩, get, read⟩ := bound read
    obtain ⟨first, put⟩ := SwitchArm.taken get
    opens at read
    cases h : a.pfc with
    | none => rw [h] at read; obtain ⟨_, _, read⟩ := bound read; cases same read
    | some c =>
    rw [h] at read
    cases c with
    | Sack p =>
      cases same read
      exact .port (s := s) (a := a) (p := p) (w := backQ _) kind rfl here (by rw [← h]; exact first) (put _) (write _)
    | _ => obtain ⟨_, _, read⟩ := bound read; cases same read

theorem put_parts (run : put_sack x n q row = ok (.Ok (), y)) :
    ∃ t b u, live_sack x n (HostArm.SackTable.tagged row) = ok (.Ok t, b) ∧ putReply t q row = ok (none, u) ∧ y = b (.Ok u) := by
  simp only [put_sack, image.SackReply.is_bitmap, bind_ok] at run
  obtain ⟨⟨r, b⟩, live, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok t =>
    obtain ⟨⟨o, u⟩, put, run⟩ := bound run
    cases o <;> cases same run
    exact ⟨t, b, u, live, put, rfl⟩

theorem take_parts (run : take_sack x n q bit = ok (.Ok row, y)) :
    ∃ t b u, live_sack x n bit = ok (.Ok t, b) ∧ takeReply t q = ok (some row, u) ∧ y = b (.Ok u) := by
  unfold take_sack at run
  obtain ⟨⟨r, b⟩, live, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok t =>
    obtain ⟨⟨o, u⟩, take, run⟩ := bound run
    obtain ⟨_, get, run⟩ := bound run
    cases same run
    cases o <;> cases same get
    exact ⟨t, b, u, live, take, rfl⟩

/-- A different LP keeps all its fields. Its kind may differ even if the slot is the same. -/
theorem LiveWrite.aside (W : LiveWrite n bit x y t u) (apart : Apart n j) (P : Part j x l) : Part j y l := by
  cases W with
  | host kind form rest laid here write =>
    have scales : swifts y.hosts = swifts x.hosts := by
      unfold swifts
      rw [show HostArm.swiftTables y.hosts = HostArm.swiftTables x.hosts from congrArg Prod.snd (congrArg Prod.snd laid)]
    rw [rest]
    refine { P with hosts := fun a h => ?_, scales := fun host => by rw [scales]; exact P.scales host }
    cases k : j.kind with
    | Host =>
      have ne := apart.2 (kind.trans k.symm)
      dsimp only
      rw [seats, write, List.getElem?_set, ite_eq_right ne, HostArm.layout_indices laid]
      exact P.hosts _ h
    | Switch =>
      have role := P.role
      rw [Role, k] at role
      cases role.symm.trans h
  | port kind rest here first put write =>
    rw [rest]
    refine { P with switches := fun a h => ?_ }
    cases k : j.kind with
    | Switch =>
      have ne := apart.2 (kind.trans k.symm)
      dsimp only
      rw [vec, write, List.getElem?_set, ite_eq_right ne]
      exact P.switches _ h
    | Host =>
      have role := P.role
      rw [Role, k] at role
      cases role.1.symm.trans h

theorem Part.take_aside {z z₁ : State} (apart : Apart n j) (P : Part j z l)
    (take : take_sack z n q bit = ok (.Ok row, z₁)) : Part j z₁ l := by
  obtain ⟨_, _, u, live, _, rfl⟩ := take_parts take
  exact (live_write P.whole live u).aside apart P

end LocalProof
