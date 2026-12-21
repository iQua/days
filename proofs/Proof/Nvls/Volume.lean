import Proof.Nvls.Data

/-! Canonical order, duplicates, and traffic. The timer uses the one
position in the gather row that would otherwise be a self-message. It
consumes no wire bytes. Only the two sets of remote legs carry bytes. -/

namespace NvlsSpec

variable {p : Profile} {e : Action} {n i j r : Nat}

theorem gather_index (p : Profile) (j r : Nat) : (p.gather j r).index = j := by
  unfold Profile.gather
  split <;> rfl

theorem gather_source (p : Profile) (j r : Nat) : (p.gather j r).source p = r := by
  unfold Profile.gather
  split
  · next eq => exact eq.symm
  · rfl

theorem gather_member (h : p.valid = true) (hj : j < p.stripes) (hr : r < p.ranks) :
    p.gather j r ∈ p.actions := by
  rw [mem_actions h,Profile.gather]
  split
  · exact hj
  · next ne => exact ⟨hj,hr,ne⟩

theorem up_index (he : e ∈ p.up j) : e.index = j ∧ e.entry = true := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  refine ⟨gather_index _ _ _,?_⟩
  unfold Profile.gather
  split <;> rfl

theorem returns_index (he : e ∈ p.returns j) : e.index = j ∧ e.entry = false := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  exact ⟨rfl,rfl⟩

theorem up_length (p : Profile) (i : Nat) :
    ((List.range i).flatMap p.up).length = i * p.ranks := by
  simp only [List.length_flatMap,Profile.up,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat]

theorem returns_length (h : p.valid = true) (i : Nat) :
    ((List.range i).flatMap p.returns).length = i * (p.ranks-1) := by
  simp only [List.length_flatMap,return_length h,List.map_const',List.length_range,
    List.sum_replicate_nat]

theorem actions_length (h : p.valid = true) :
    p.actions.length = p.stripes * (2*p.ranks - 1) := by
  have hr := ranks_two h
  change ((List.range p.stripes).flatMap p.up ++
    (List.range p.stripes).flatMap p.returns).length = _
  rw [List.length_append,up_length,returns_length h,← Nat.mul_add]
  congr 1
  omega

theorem actions_bound (h : p.valid = true) : p.actions.length < 2^32 := by
  rw [actions_length h]
  exact (limits h).2.2.2.2.2.2.2.2.2.2

theorem actions_nodup (_ : p.valid = true) : p.actions.Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_flatMap.mpr ⟨?_,?_⟩,List.pairwise_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro j _
    apply List.nodup_range.map
    intro i k lt eq
    have same := congrArg (Action.source p) eq
    rw [gather_source,gather_source] at same
    exact lt same
  · apply List.nodup_range.imp
    rintro i j ne x hx y hy rfl
    exact ne ((up_index hx).1.symm.trans (up_index hy).1)
  · intro j _
    apply (List.nodup_range.filter _).map
    intro i k ne eq
    exact ne (Action.deliver.inj eq).2
  · apply List.nodup_range.imp
    rintro i j ne x hx y hy rfl
    exact ne ((returns_index hx).1.symm.trans (returns_index hy).1)
  · rintro x hx y hy rfl
    obtain ⟨_,_,left⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,right⟩ := List.mem_flatMap.mp hy
    exact Bool.noConfusion ((up_index left).2.symm.trans (returns_index right).2)

/-- Ordinal relative to the group's first flow. -/
def ordinal (p : Profile) : Action → Nat
  | .send j r => j * p.ranks + r
  | .reduce j => j * p.ranks + p.head j
  | .deliver j r => p.stripes * p.ranks + j * (p.ranks-1) + (step (p.head j) r - 1)

private theorem split_range (hi : i < n) :
    List.range n = List.range i ++ i :: ((List.range (n - (i+1))).map (i+1 + ·)) := by
  calc
    List.range n = List.range ((i+1) + (n - (i+1))) := congrArg List.range (by omega)
    _ = _ := by rw [List.range_add,List.range_succ,List.append_assoc,List.singleton_append]

private theorem row_index {f : Nat → List Action} (hj : j < n) (here : e ∈ f j)
    (key : ∀ k, ∀ x ∈ f k, x.index = k) :
    ((List.range n).flatMap f).idxOf e =
      ((List.range j).flatMap f).length + (f j).idxOf e := by
  have earlier : e ∉ (List.range j).flatMap f := by
    intro mem
    obtain ⟨k,hk,hk'⟩ := List.mem_flatMap.mp mem
    have same := (key k e hk').symm.trans (key j e here)
    exact (Nat.ne_of_lt (List.mem_range.mp hk)) same
  rw [split_range hj,List.flatMap_append,List.idxOf_append,ite_eq_right earlier,List.flatMap_cons,
    List.idxOf_append,ite_eq_left here,Nat.add_comm]

theorem gather_ordinal (p : Profile) (hj : j < p.stripes) (hr : r < p.ranks) :
    p.actions.idxOf (p.gather j r) = j * p.ranks + r := by
  have here : p.gather j r ∈ p.up j := List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩
  have earlier : p.gather j r ∉ (List.range r).map (p.gather j) := by
    intro mem
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    have same := congrArg (Action.source p) eq
    rw [gather_source,gather_source] at same
    exact (Nat.ne_of_lt (List.mem_range.mp hi)) same
  change ((List.range p.stripes).flatMap p.up ++ _).idxOf _ = _
  rw [List.idxOf_append,ite_eq_left (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hj,here⟩),
    row_index hj here (fun _ _ hx => (up_index hx).1),up_length,Profile.up,split_range hr,
    List.map_append,List.idxOf_append,ite_eq_right earlier,List.map_cons,List.idxOf_cons_self,
    List.length_map,List.length_range,Nat.zero_add]

theorem return_ordinal (h : p.valid = true) (hj : j < p.stripes) (hr : r < p.ranks)
    (ne : r ≠ p.head j) :
    p.actions.idxOf (.deliver j r) =
      p.stripes * p.ranks + j * (p.ranks-1) + (step (p.head j) r - 1) := by
  have prior : Action.deliver j r ∉ (List.range p.stripes).flatMap p.up := by
    intro mem
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp mem
    simp [mem_up] at hk
  have earlier : Action.deliver j r ∉ (peers r (p.head j)).map (Action.deliver j) := by
    intro mem
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    exact (Nat.ne_of_lt (mem_peers.mp hi).1) (Action.deliver.inj eq).2
  have len : (peers r (p.head j)).length = step (p.head j) r - 1 := by
    by_cases high : p.head j < r
    · rw [peers_length high,step,ite_eq_right (by omega)]
    · have keep : ∀ x ∈ List.range r, (x != p.head j) = true := by
        intro x hx
        have := List.mem_range.mp hx
        exact bne_iff_ne.mpr (by omega)
      rw [peers,List.filter_eq_self.mpr keep,List.length_range,step,ite_eq_left (by omega)]
      omega
  unfold peers at earlier len
  have here := return_iff.mpr (show j = j ∧ r < p.ranks ∧ r ≠ p.head j from ⟨rfl,hr,ne⟩)
  change ((List.range p.stripes).flatMap p.up ++ (List.range p.stripes).flatMap p.returns).idxOf _ = _
  rw [List.idxOf_append,ite_eq_right prior,up_length,row_index hj here (fun _ _ hx => (returns_index hx).1),
    returns_length h,Profile.returns,peers,split_range hr,List.filter_append,
    List.filter_cons_of_pos (p := fun x => x != p.head j) (a := r) (bne_iff_ne.mpr ne),List.map_append,List.idxOf_append,ite_eq_right earlier,
    List.map_cons,List.idxOf_cons_self,Nat.zero_add,List.length_map,len]
  omega

theorem action_index (h : p.valid = true) (he : e ∈ p.actions) :
    p.actions.idxOf e = ordinal p e := by
  have val := (mem_actions h).mp he
  cases e with
  | send j r =>
    simpa only [Profile.gather,ite_eq_right val.2.2,ordinal] using gather_ordinal p val.1 val.2.1
  | reduce j =>
    simpa only [Profile.gather,↓reduceIte,ordinal] using gather_ordinal p val (head_lt h j)
  | deliver j r => exact return_ordinal h val.1 val.2.1 val.2.2


/-! ## Message counts and whole-payload volume -/

theorem up_perm (h : p.valid = true) (j : Nat) :
    (p.up j).Perm (.reduce j :: p.inputs j) := by
  have reorder := (peers_perm (head_lt h j)).symm.map (p.gather j)
  have eq : (peers p.ranks (p.head j)).map (p.gather j) = p.inputs j :=
    List.map_congr_left fun _ hr => ite_eq_right (mem_peers.mp hr).2
  rw [List.map_cons,eq,show p.gather j (p.head j) = .reduce j by simp [Profile.gather]] at reorder
  exact reorder

def Action.isTimer : Action → Bool
  | .reduce .. => true
  | _ => false

theorem timer_count (h : p.valid = true) : p.actions.countP Action.isTimer = p.stripes := by
  have up (j) : (p.up j).countP Action.isTimer = 1 := by
    rw [(up_perm h j).countP_eq Action.isTimer,List.countP_cons]
    simp [Action.isTimer, Profile.inputs,List.countP_map,Function.comp_def]
  have down (j) : (p.returns j).countP Action.isTimer = 0 := by
    simp [Profile.returns,Action.isTimer,List.countP_map,Function.comp_def]
  change ((List.range p.stripes).flatMap p.up ++
    (List.range p.stripes).flatMap p.returns).countP Action.isTimer = _
  simp only [List.countP_append,List.countP_flatMap,Function.comp_def,up,down,List.map_const',
    List.sum_replicate_nat,List.length_range,Nat.mul_zero,Nat.add_zero,Nat.mul_one]

theorem notify_count (h : p.valid = true) :
    p.actions.countP (fun x => !x.isTimer) = 2 * p.stripes * (p.ranks-1) := by
  have split := List.length_eq_countP_add_countP Action.isTimer (l := p.actions)
  rw [actions_length h,Nat.mul_sub,Nat.mul_one,timer_count h,Nat.mul_left_comm p.stripes 2] at split
  have neg : (fun x : Action => !x.isTimer) = (fun x => decide (¬ x.isTimer = true)) := by
    funext x
    cases x <;> rfl
  rw [neg,Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]
  omega

def Action.bytes (p : Profile) (e : Action) :=
  if e.isTimer then 0 else (p.range e.index).2

def payload (p : Profile) (xs : List Action) := (xs.map (Action.bytes p)).sum

theorem input_payload (h : p.valid = true) (j : Nat) :
    payload p (p.inputs j) = (p.ranks-1) * (p.range j).2 := by
  have same : (p.inputs j).map (Action.bytes p) =
      List.replicate (p.inputs j).length (p.range j).2 := by
    apply List.map_eq_replicate_iff.mpr
    intro e he
    obtain ⟨_,_,_,rfl⟩ := mem_inputs.mp he
    rfl
  rw [payload,same,List.sum_replicate_nat,input_length h j]

theorem return_payload (h : p.valid = true) (j : Nat) :
    payload p (p.returns j) = (p.ranks-1) * (p.range j).2 := by
  have same : (p.returns j).map (Action.bytes p) =
      List.replicate (p.returns j).length (p.range j).2 := by
    apply List.map_eq_replicate_iff.mpr
    intro e he
    obtain ⟨_,_,_,rfl⟩ := mem_returns.mp he
    rfl
  rw [payload,same,List.sum_replicate_nat,return_length h j]

theorem up_payload (h : p.valid = true) (j : Nat) :
    payload p (p.up j) = (p.ranks-1) * (p.range j).2 := by
  rw [payload,((up_perm h j).map (Action.bytes p)).sum_nat,List.map_cons,List.sum_cons]
  exact (Nat.zero_add _).trans (input_payload h j)

theorem prefix_bytes (h : p.valid = true) (hi : i < p.stripes) :
    ((List.range i).map fun j => (p.range j).2).sum = (p.range i).1 := by
  induction i with
  | zero => exact (stripe_zero _ _ _).symm
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append_nat,ih (by omega)]
    simpa using range_next h hi

theorem stripe_sum (h : p.valid = true) :
    ((List.range p.stripes).map fun j => (p.range j).2).sum = p.total := by
  have pos := stripes_pos h
  have last : p.stripes - 1 + 1 = p.stripes := by omega
  rw [← last,List.range_succ,List.map_append,List.sum_append_nat,prefix_bytes h (by omega)]
  simpa using range_last h last

private theorem per_phase (h : p.valid = true) (f : Nat → List Action)
    (size : ∀ j, payload p (f j) = (p.ranks-1) * (p.range j).2) :
    payload p ((List.range p.stripes).flatMap f) = (p.ranks-1) * p.total := by
  have all (i : Nat) :
      payload p ((List.range i).flatMap f) =
        (p.ranks-1) * ((List.range i).map fun j => (p.range j).2).sum := by
    induction i with
    | zero => simp [payload]
    | succ i ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append,
        List.sum_append_nat,Nat.mul_add,← ih]
      simp only [payload,List.map_append,List.sum_append_nat,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero]
      rw [show ((f i).map (Action.bytes p)).sum = _ from size i]
  rw [all,stripe_sum h]

theorem wire_volume (h : p.valid = true) :
    payload p p.actions = 2 * ((p.ranks-1) * p.total) := by
  change payload p ((List.range p.stripes).flatMap p.up ++
    (List.range p.stripes).flatMap p.returns) = _
  rw [payload,List.map_append,List.sum_append_nat,Nat.two_mul]
  congr 1
  · exact per_phase h p.up (up_payload h)
  · exact per_phase h p.returns (return_payload h)

end NvlsSpec
