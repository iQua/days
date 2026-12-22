import Proof.Nvls.Laws

/-! Every interval receives the full reduction. Its head waits for its
own entry and all the other contributions. The other ranks obtain the
result from that same reduction, over distinct point-to-point lanes. -/

namespace NvlsSpec

variable {p : Profile} {a : Rail} {e f : Action} {i j r b t : Nat}

def Profile.up (p : Profile) (j : Nat) : List Action :=
  (List.range p.ranks).map (p.gather j)

theorem mem_up : e ∈ p.up j ↔
    (e = .reduce j ∧ p.head j < p.ranks) ∨
    ∃ r < p.ranks, r ≠ p.head j ∧ e = .send j r := by
  rw [Profile.up,List.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    have rlt := List.mem_range.mp hr
    by_cases eq : r = p.head j
    · exact .inl ⟨by simp [Profile.gather,eq],eq ▸ rlt⟩
    · exact .inr ⟨r,rlt,eq,by simp [Profile.gather,eq]⟩
  · rintro (⟨rfl,hr⟩ | ⟨r,hr,ne,rfl⟩)
    · exact ⟨_,List.mem_range.mpr hr,by simp [Profile.gather]⟩
    · exact ⟨_,List.mem_range.mpr hr,by simp [Profile.gather,ne]⟩

theorem mem_inputs : e ∈ p.inputs j ↔
    ∃ r < p.ranks, r ≠ p.head j ∧ e = .send j r := by
  simp only [Profile.inputs,List.mem_map,mem_peers,and_assoc,eq_comm]

theorem mem_returns : e ∈ p.returns j ↔
    ∃ r < p.ranks, r ≠ p.head j ∧ e = .deliver j r := by
  simp only [Profile.returns,List.mem_map,mem_peers,and_assoc,eq_comm]

theorem input_iff : Action.send i r ∈ p.inputs j ↔
    i = j ∧ r < p.ranks ∧ r ≠ p.head j := by
  rw [mem_inputs]
  constructor
  · rintro ⟨k,hk,ne,eq⟩
    cases eq
    exact ⟨rfl,hk,ne⟩
  · rintro ⟨rfl,hr,ne⟩
    exact ⟨r,hr,ne,rfl⟩

theorem return_iff : Action.deliver i r ∈ p.returns j ↔
    i = j ∧ r < p.ranks ∧ r ≠ p.head j := by
  rw [mem_returns]
  constructor
  · rintro ⟨k,hk,ne,eq⟩
    cases eq
    exact ⟨rfl,hk,ne⟩
  · rintro ⟨rfl,hr,ne⟩
    exact ⟨r,hr,ne,rfl⟩

theorem input_length (h : p.valid = true) (j : Nat) : (p.inputs j).length = p.ranks - 1 := by
  rw [Profile.inputs,List.length_map,peers_length (head_lt h _)]

theorem return_length (h : p.valid = true) (j : Nat) : (p.returns j).length = p.ranks - 1 := by
  rw [Profile.returns,List.length_map,peers_length (head_lt h _)]

def Action.Valid (p : Profile) : Action → Prop
  | .send j r | .deliver j r => j < p.stripes ∧ r < p.ranks ∧ r ≠ p.head j
  | .reduce j => j < p.stripes

theorem mem_actions (h : p.valid = true) : e ∈ p.actions ↔ e.Valid p := by
  change e ∈ (List.range p.stripes).flatMap p.up ++ (List.range p.stripes).flatMap p.returns ↔ _
  cases e <;> simp [List.mem_flatMap,mem_up,mem_returns,Action.Valid,head_lt h]
  all_goals
    constructor
    · rintro ⟨_,hj,_,hr,ne,rfl,rfl⟩
      exact ⟨hj,hr,ne⟩
    · rintro ⟨hj,hr,ne⟩
      exact ⟨_,hj,_,hr,ne,rfl,rfl⟩

theorem action_index_lt (h : p.valid = true) (he : e ∈ p.actions) :
    e.index < p.stripes := by
  cases e <;> simp only [mem_actions h,Action.Valid,Action.index] at he ⊢ <;> grind

theorem action_bounds (h : p.valid = true) (he : e ∈ p.actions) :
    e.source p < p.ranks ∧ e.target p < p.ranks := by
  cases e <;> simp only [mem_actions h,Action.Valid,Action.source,Action.target,head_lt h]
    at he ⊢ <;> grind

theorem local_iff (h : p.valid = true) (he : e ∈ p.actions) :
    e.source p = e.target p ↔ e = .reduce e.index := by
  cases e <;> simp only [mem_actions h,Action.Valid,Action.source,Action.target,Action.index]
    at he ⊢ <;> grind

theorem send_exit (h : p.valid = true) (he : e ∈ p.actions) :
    e ∈ p.sends r ↔ e.source p = r ∧ ∃ i, e = .deliver e.index i := by
  simp only [Profile.sends,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨j,_,hj⟩
    split at hj
    · next eq =>
        obtain ⟨i,_,_,rfl⟩ := mem_returns.mp hj
        exact ⟨eq.symm,i,rfl⟩
    · simp at hj
  · rintro ⟨src,i,eq⟩
    cases e with
    | deliver j r =>
      have val := (mem_actions h).mp he
      rw [Action.source] at src
      exact ⟨j,val.1,by rw [ite_eq_left src.symm]; exact return_iff.mpr ⟨rfl,val.2⟩⟩
    | _ => contradiction

theorem receipt_iff (h : p.valid = true) (hr : r < p.ranks) :
    e ∈ p.receipts r ↔ e ∈ p.actions ∧ e = .deliver e.index r := by
  simp only [Profile.receipts,List.mem_filterMap,List.mem_range,mem_actions h]
  constructor
  · rintro ⟨j,hj,eq⟩
    split at eq
    · contradiction
    · next ne =>
      cases eq
      exact ⟨⟨hj,hr,ne⟩,rfl⟩
  · rintro ⟨he,eq⟩
    cases e with
    | deliver j s =>
      have same : s = r := (Action.deliver.inj eq).2
      subst s
      exact ⟨j,he.1,ite_eq_right he.2.2⟩
    | _ => contradiction

/-- Internal waits strictly descend through return, head timer and input. -/
def Action.depth : Action → Nat
  | .send .. => 0
  | .reduce .. => 1
  | .deliver .. => 2

theorem wait_decreases (h : p.valid = true) (he : e ∈ p.actions)
    (hw : f ∈ e.localWaits ++ e.inbound p) :
    f ∈ p.actions ∧ f.index = e.index ∧ f.depth < e.depth := by
  cases e with
  | send => simp [Action.localWaits,Action.inbound] at hw
  | reduce j =>
    change f ∈ [] ++ p.inputs j at hw
    rw [List.nil_append] at hw
    obtain ⟨r,hr,hne,rfl⟩ := mem_inputs.mp hw
    exact ⟨(mem_actions h).mpr ⟨(mem_actions h).mp he,hr,hne⟩,rfl,by simp [Action.depth]⟩
  | deliver j r =>
    simp only [Action.localWaits,Action.inbound,List.append_nil,List.mem_singleton] at hw
    subst f
    exact ⟨(mem_actions h).mpr ((mem_actions h).mp he).1,rfl,by simp [Action.depth]⟩

theorem contributors_perm (h : p.valid = true) (j : Nat) :
    (p.contributors j).Perm (List.range p.ranks) := by
  simp only [Profile.contributors,Profile.inputs,List.map_map]
  have src : (Action.source p ∘ Action.send j) = id := rfl
  rw [src,List.map_id]
  exact peers_perm (head_lt h j)

theorem result_perm (h : p.valid = true) (j : Nat) (hr : r < p.ranks) :
    (p.result j r).Perm (List.range p.ranks) := by
  have haveResult : r = p.head j ∨ Action.deliver j r ∈ p.returns j :=
    if eq : r = p.head j then .inl eq else .inr (return_iff.mpr ⟨rfl,hr,eq⟩)
  rw [Profile.result,ite_eq_left haveResult]
  exact contributors_perm h j


/-! ## Every byte is assigned once -/

def containsByte (p : Profile) (j b : Nat) : Prop :=
  j < p.stripes ∧ (p.range j).1 ≤ b ∧ b < (p.range j).1 + (p.range j).2

theorem range_order (h : p.valid = true) (lt : i < j) (hj : j < p.stripes) :
    (p.range i).1 + (p.range i).2 ≤ (p.range j).1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [← range_next h hj]
    by_cases eq : i = j
    · exact eq ▸ Nat.le_refl _
    · have := ih (by omega) (by omega)
      omega

theorem byte_unique (h : p.valid = true) (left : containsByte p i b)
    (right : containsByte p j b) : i = j := by
  rcases Nat.lt_trichotomy i j with lo | eq | hi
  · have := range_order h lo right.1
    unfold containsByte at *
    omega
  · exact eq
  · have := range_order h hi left.1
    unfold containsByte at *
    omega

private theorem byte_prefix (h : p.valid = true) (hj : j < p.stripes)
    (hb : b < (p.range j).1 + (p.range j).2) : ∃ i, containsByte p i b := by
  induction j with
  | zero =>
    have base : (p.range 0).1 = 0 := stripe_zero _ _ _
    exact ⟨0,hj,by omega,hb⟩
  | succ j ih =>
    by_cases low : (p.range (j+1)).1 ≤ b
    · exact ⟨_,hj,low,hb⟩
    · exact ih (by omega) (by rw [range_next h hj]; omega)

theorem byte_exists (h : p.valid = true) (hb : b < p.total) : ∃ j, containsByte p j b := by
  have pos := stripes_pos h
  apply byte_prefix h (show p.stripes - 1 < p.stripes by omega)
  rw [range_last h (by omega)]
  exact hb

/-- Each byte at each participant comes from precisely one stripe, and
there each input rank contributes exactly once. -/
theorem all_bytes (h : p.valid = true) (hr : r < p.ranks) (hb : b < p.total) :
    ∃ j, containsByte p j b ∧ (∀ i, containsByte p i b → i = j) ∧
      (p.result j r).Perm (List.range p.ranks) := by
  obtain ⟨j,hj⟩ := byte_exists h hb
  exact ⟨j,hj,fun _ hi => byte_unique h hi hj,result_perm h j hr⟩

end NvlsSpec
