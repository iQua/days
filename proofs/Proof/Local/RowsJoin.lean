import Proof.Local.RowsOps

/-! # Several replies in flight, including replies addressed to the same LP -/

namespace LocalProof

open Aeneas Aeneas.Std RustTime DispatchProof
open DispatchProof.HostArm (states)
open DispatchProof.SwitchArm (ReplyTable replyIn)

theorem hostRows_less (F : Rows) (s : image.HostState) :
    hostRows (lessHost F s) = lessRows F (hostRows s) := by
  unfold hostRows lessHost
  cases s.tcp_receivers <;> rfl

theorem portRows_less (F : Rows) (q : image.SwitchQueueState) :
    portRows { q with pfc := lessControl F q.pfc } = lessRows F (portRows q) := by
  unfold portRows
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

theorem lessHost_join (F G : Rows) (s : image.HostState) :
    lessHost G (lessHost F s) = lessHost (Rows.join F G) s := by
  unfold lessHost
  cases s.tcp_receivers <;> simp only [lessReceivers, less_join]

theorem lessControl_join (F G : Rows) (c : Option image.SwitchLinkControl) :
    lessControl G (lessControl F c) = lessControl (Rows.join F G) c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [lessControl, less_join]

def Owed.join (R S : Owed) : Owed :=
  ⟨fun i => Rows.join (R.host i) (S.host i), fun i => Rows.join (R.port i) (S.port i)⟩

variable {R S : Owed} {g y z : State} {t : Node} {q : Nat} {row : image.SackReply}

theorem Owed.at_set (R : Owed) (t : Node) (q : Nat) (v : Option image.SackReply) (p : Nat) :
    (R.set t q v).at t p = if p = q then v else R.at t p := by
  cases h : t.kind <;> simp [Owed.at, Owed.set, h]

theorem Owed.join_one (R : Owed) (t : Node) (q : Nat) (r : image.SackReply) :
    R.join (Owed.none.add t q r) = R.add t q r := by
  cases h : t.kind <;> simp only [Owed.join, Owed.add, Owed.set, Owed.none, h]
  all_goals
    congr 1
    funext i p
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
  hostHas := fun i s h => (O.hostHas i s h).join (by rw [← hostRows_less]; exact P.hostHas i _ (O.hostAt h))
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
