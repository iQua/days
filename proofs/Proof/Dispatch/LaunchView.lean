import Proof.Dispatch.ServicePort

/-! # Reading a launch snapshot at its occupied port -/

namespace DispatchProof.Model.Private

theorem before_le {T : Type} (p : Private T) (j : Nat) : p.before j ≤ p.occupied.length := by
  cases h : p.layout with
  | none => simp [before, occupied, h]
  | some ps =>
    simp only [before, occupied, h, Option.map_some, Option.getD_some]
    exact (List.take_sublist j ps |>.filterMap PortRow.busy).length_le

theorem engage_at {T : Type} (p : Private T) (j id : Nat) :
    (p.engage j id)[p.before j]? = some id := by
  cases h : p.layout with
  | none => simp [engage, before, h]
  | some ps => simp only [engage, h, List.getElem?_insertIdx_self, ite_eq_left (p.before_le j)]

theorem launch_at {T : Type} (p : Private T) (r' : T) (j i id seq : Nat) (mark : Bool) (v : Seen)
    (len : p.serving.length = p.occupied.length) :
    (p.launch r' j i id seq mark [v]).serving[p.before j]? = some v := by
  cases h : p.layout with
  | none => simp [launch, before, h]
  | some ps =>
    have bound : p.before j ≤ p.serving.length := by rw [len]; exact p.before_le j
    have at' : (p.serving.take (p.before j)).length = p.before j := by simp [List.length_take, bound]
    simp only [launch, h, List.append_assoc]
    rw [List.getElem?_append_right (le_of_eq at'), at', Nat.sub_self]
    rfl

theorem launch_waiting {T : Type} (p : Private T) (r' : T) (j i id seq : Nat) (mark : Bool)
    (v : List Seen) : (p.launch r' j i id seq mark v).waiting = p.waiting.eraseIdx i := by
  cases h : p.layout <;> simp only [launch, started, h]

theorem spend_waiting {T : Type} (p : Private T) (j : Nat) :
    (p.spend j).waiting = p.waiting := by
  cases h : p.layout <;> simp only [spend, spent, h]

end DispatchProof.Model.Private
