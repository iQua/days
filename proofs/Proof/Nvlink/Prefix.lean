import Proof.Nvlink.Spec

/-! Facts about the specification over a growing prefix of the flows: one flow at a time adds
its count, its loads and its lane. -/

namespace NvlinkProof

open NvlinkSpec

variable (R : Rail)

theorem messages_snoc (fs : List (Option Message)) (f : Option Message) :
    R.messages (fs ++ [f]) = R.messages fs ++ (R.carried f).toList := by
  simp only [Rail.messages, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases R.carried f <;> rfl

theorem peers_snoc (fs : List (Option Message)) (f : Option Message) (c r : Nat) :
    R.peers (fs ++ [f]) c r = R.peers fs c r +
      (match R.carried f with
       | some m => if m.allToAll && m.collective == c && m.rank == r then 1 else 0
       | none => 0) := by
  simp only [Rail.peers, messages_snoc, List.countP_append]
  cases R.carried f <;> simp [List.countP_cons]

theorem outgoing_snoc (fs : List (Option Message)) (f : Option Message) (c h : Nat) :
    R.outgoing (fs ++ [f]) c h = R.outgoing fs c h +
      (match R.carried f with
       | some m => if m.allToAll && m.collective == c && m.source == h then m.bytes else 0
       | none => 0) := by
  simp only [Rail.outgoing, messages_snoc, List.filter_append, List.map_append, List.sum_append]
  cases R.carried f with
  | none => simp
  | some m => by_cases e : (m.allToAll && m.collective == c && m.source == h) = true <;> simp [e]

theorem incoming_snoc (fs : List (Option Message)) (f : Option Message) (c h : Nat) :
    R.incoming (fs ++ [f]) c h = R.incoming fs c h +
      (match R.carried f with
       | some m => if m.allToAll && m.collective == c && m.target == h then m.bytes else 0
       | none => 0) := by
  simp only [Rail.incoming, messages_snoc, List.filter_append, List.map_append, List.sum_append]
  cases R.carried f with
  | none => simp
  | some m => by_cases e : (m.allToAll && m.collective == c && m.target == h) = true <;> simp [e]

theorem take_succ_eq (fs : List (Option Message)) (i : Nat) (hi : i < fs.length) :
    fs.take (i + 1) = fs.take i ++ [fs[i]!] := by
  rw [List.take_add_one, getElem!_pos fs i hi]
  simp [List.getElem?_eq_getElem hi]

/-- A flow NVLink carries counts itself among its rank's sends. -/
theorem peers_pos (fs : List (Option Message)) (i : Nat) (hi : i < fs.length) (m : Message)
    (hm : R.carried fs[i]! = some m) (ha : m.allToAll = true) :
    0 < R.peers fs m.collective m.rank := by
  have mem : m ∈ R.messages fs := by
    simp only [Rail.messages, List.mem_filterMap]
    exact ⟨fs[i]!, by rw [getElem!_pos fs i hi]; exact List.getElem_mem hi, hm⟩
  simp only [Rail.peers]
  exact List.countP_pos_iff.mpr ⟨m, mem, by simp [ha]⟩

/-- `min?` of a list grown by one element. -/
theorem min?_snoc (l : List Nat) (a : Nat) :
    (l ++ [a]).min? = some (match l.min? with | none => a | some m => min m a) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [List.cons_append, List.min?_cons', List.foldl_append, List.foldl_cons,
      List.foldl_nil]

/-- The lane of a pair over a prefix grown by one flow and its delay. -/
theorem lane_snoc (fs : List (Option Message)) (ds : List (Option Nat)) (hl : fs.length = ds.length)
    (f : Option Message) (d : Option Nat) (pair : Nat × Nat) :
    lane (fs ++ [f]) (ds ++ [d]) pair =
      match f, d with
      | some m, some d =>
        if (m.source, m.target) = pair then
          some (match lane fs ds pair with | none => d - 1 | some l => min l (d - 1))
        else lane fs ds pair
      | _, _ => lane fs ds pair := by
  simp only [lane, List.zip_append hl, List.filterMap_append]
  cases f with
  | none => simp
  | some m =>
    cases d with
    | none => simp
    | some d =>
      by_cases e : (m.source, m.target) = pair
      · have step : ((some m : Option Message) >>= fun m => (some d : Option Nat) >>= fun d =>
            if (m.source, m.target) = pair then some (d - 1) else none) = some (d - 1) := by
          simp [e]
        simp only [List.zip_cons_cons, List.zip_nil_left, List.filterMap_cons,
          List.filterMap_nil, step, e, ↓reduceIte]
        exact min?_snoc _ _
      · simp [e]

end NvlinkProof
