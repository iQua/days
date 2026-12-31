import Proof.Local.RowsOps

/-! # Several replies in flight, including replies addressed to the same LP -/

namespace LocalProof

open Aeneas Aeneas.Std RustTime DispatchProof
open DispatchProof.HostArm (states)
open DispatchProof.SwitchArm (ReplyTable replyIn)

theorem hostRows_less (F : ReplyDebts) (s : image.HostState) (b : Bool) :
    hostRows (lessHost F s) b = lessRows (F b) (hostRows s b) := by
  unfold hostRows lessHost
  cases b
  · cases s.tcp_receivers <;> rfl
  · rcases s.swift_receivers with _ | ⟨_, _ | _⟩ <;> rfl

theorem portRows_less (F : Rows) (q : image.SwitchQueueState) :
    portRows { q with pfc := lessControl F q.pfc } = lessRows F (portRows q) := by
  unfold portRows
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem lessHost_join (F G : ReplyDebts) (s : image.HostState) :
    lessHost G (lessHost F s) = lessHost (fun b => Rows.join (F b) (G b)) s := by
  unfold lessHost
  cases s.tcp_receivers <;> rcases s.swift_receivers with _ | ⟨_, _ | _⟩ <;>
    simp only [lessReceivers, lessEnds, Option.map_some, Option.map_none, lessSwift, lessFalcon, less_join]

theorem lessControl_join (F G : Rows) (c : Option image.SwitchLinkControl) :
    lessControl G (lessControl F c) = lessControl (Rows.join F G) c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [lessControl, less_join]

def Owed.join (R S : Owed) : Owed :=
  ⟨fun i b => Rows.join (R.host i b) (S.host i b), fun i => Rows.join (R.port i) (S.port i)⟩

variable {R S : Owed} {g y z : State} {t : Node} {q : Nat} {row : image.SackReply}

theorem Owed.at_set (R : Owed) (t : Node) (b : Bool) (q : Nat) (v : Option image.SackReply) (p : Nat) :
    (R.set t b q v).table t b p = if p = q then v else R.table t b p := by
  cases h : t.kind <;> simp [Owed.table, Owed.set, h]

theorem Owed.join_one (R : Owed) (t : Node) (q : Nat) (r : image.SackReply) :
    R.join (Owed.none.add t q r) = R.add t q r := by
  cases h : t.kind <;> simp only [Owed.join, Owed.add, Owed.set, Owed.none, h]
  all_goals
    congr 1
    funext
    unfold Rows.join
    dsimp only
    split <;> rfl

/-- The second set is hidden in the state left by the first filter. -/
theorem Owing.join (O : Owing R g y) (P : Owing S y z) : Owing (R.join S) g z where
  whole := O.whole
  rest := by rw [P.rest, O.rest]
  hosts := by rw [P.hosts, O.hosts, List.mapIdx_mapIdx]; simp only [Function.comp_def, lessHost_join, Owed.join]
  laid := P.laid.trans O.laid
  size := P.size.trans O.size
  ports := fun i s s' here there => by
    obtain ⟨v, mid, eq⟩ := O.switchAt here
    obtain ⟨w, rfl, other⟩ := P.ports i _ _ mid there
    refine ⟨w, rfl, ?_⟩
    dsimp only at other
    rw [other, eq, List.mapIdx_mapIdx]
    congr 1
    funext c u
    dsimp only [Owed.join, Function.comp_def]
    split
    · rw [lessControl_join]
    · rfl
  hostHas := fun i s h b => (O.hostHas i s h b).join (by rw [← hostRows_less]; exact P.hostHas i _ (O.hostAt h) b)
  portHas := fun i s u h e => by
    obtain ⟨v, mid, eq⟩ := O.switchAt h
    apply (O.portHas i s u h e).join
    rw [← portRows_less]
    exact P.portHas i _ _ mid (by dsimp only; rw [eq, List.getElem?_mapIdx, e]; rfl)

/-- Add the reply just sent, leaving the other entries in flight. -/
theorem Owing.add (O : Owing R g y) (P : Owing (Owed.none.add t q row) y z) :
    Owing (R.add t q row) g z := by
  rw [← Owed.join_one]
  exact O.join P

end LocalProof
