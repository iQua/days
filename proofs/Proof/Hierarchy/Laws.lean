import Proof.Hierarchy.Spec

/-! Basic facts about the rectangle, mixed-radix ranks and contiguous
intervals. The dimensions need not be powers of two or equal. -/

namespace HierarchySpec

variable {p : Profile} {e f : Edge} {r i j : Nat}

theorem fits_iff (p : Profile) :
    p.fits = true ↔ 0 < p.localRanks ∧ 0 < p.servers ∧ p.ranks < 2^32 ∧
      0 < p.total ∧ p.total < 2^64 ∧ p.ranks ∣ p.total ∧ p.count < 2^32 := by
  simp only [Profile.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Nat.dvd_iff_mod_eq_zero, and_assoc]

theorem ranks_pos (h : p.fits = true) : 0 < p.ranks :=
  Nat.mul_pos ((fits_iff p).mp h).1 ((fits_iff p).mp h).2.1

theorem singleton (h : p.fits = true) :
    p.steps = 0 ↔ p.localRanks = 1 ∧ p.servers = 1 := by
  obtain ⟨g,s,_⟩ := (fits_iff p).mp h
  unfold Profile.steps
  omega

theorem rank_limit (h : p.fits = true) : p.ranks ≤ 2^31 := by
  by_cases zero : p.steps = 0
  · obtain ⟨g,s⟩ := (singleton h).mp zero
    simp [Profile.ranks,g,s]
  have bound := ((fits_iff p).mp h).2.2.2.2.2.2
  have := Nat.le_mul_of_pos_right (2 * p.ranks) (Nat.pos_of_ne_zero zero)
  unfold Profile.count at bound
  omega

private theorem dim_bound (h : p.fits = true) (le : i ≤ p.ranks)
    (steps : i - 1 ≤ p.steps) : i < 65536 := by
  apply Nat.lt_of_not_ge
  intro bad
  have big := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_trans
    bad le)) (show 65535 ≤ p.steps by omega)
  have small := ((fits_iff p).mp h).2.2.2.2.2.2
  unfold Profile.count at small
  omega

theorem local_bound (h : p.fits = true) : p.localRanks < 65536 :=
  dim_bound h (Nat.le_mul_of_pos_right _ ((fits_iff p).mp h).2.1)
    (Nat.le_add_right _ _)

theorem server_bound (h : p.fits = true) : p.servers < 65536 :=
  dim_bound h (Nat.le_mul_of_pos_left _ ((fits_iff p).mp h).1)
    (Nat.le_add_left _ _)

theorem step_bound (h : p.fits = true) : p.steps ≤ 131068 := by
  have := local_bound h
  have := server_bound h
  unfold Profile.steps
  omega

theorem block_bytes (h : p.fits = true) :
    0 < p.total / p.ranks ∧ p.ranks * (p.total / p.ranks) = p.total := by
  obtain ⟨_,_,_,ht,_,divides,_⟩ := (fits_iff p).mp h
  have size := Nat.mul_div_cancel' divides
  refine ⟨Nat.pos_of_ne_zero ?_,size⟩
  intro hz
  rw [hz, Nat.mul_zero] at size
  omega

theorem slice_width (h : p.fits = true) :
    p.total / p.localRanks = p.servers * (p.total / p.ranks) := by
  have hy := (block_bytes h).2
  rw [Profile.ranks, Nat.mul_assoc] at hy
  exact (congrArg (· / p.localRanks) hy.symm).trans
    (Nat.mul_div_cancel_left _ ((fits_iff p).mp h).1)

theorem slice_bytes (h : p.fits = true) :
    0 < p.total / p.localRanks ∧ p.localRanks * (p.total / p.localRanks) = p.total := by
  rw [slice_width h, ← Nat.mul_assoc]
  exact ⟨Nat.mul_pos ((fits_iff p).mp h).2.1 (block_bytes h).1,(block_bytes h).2⟩

theorem mem_edges : e ∈ edges p ↔ e.rank < p.ranks ∧ 1 ≤ e.step ∧ e.step ≤ p.steps := by
  cases e with
  | mk g r j =>
    simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, Edge.mk.injEq]
    constructor
    · rintro ⟨_,_,_,hr,t,ht,rfl,rfl,rfl⟩
      exact ⟨hr,by omega,by omega⟩
    · rintro ⟨hr,hj,hk⟩
      exact ⟨g,by cases g <;> simp,r,hr,j-1,by omega,rfl,rfl,by omega⟩

theorem index_bounds (he : e ∈ edges p) :
    1 ≤ e.index p ∧ e.index p < e.width p := by
  obtain ⟨_,lo,hi⟩ := mem_edges.mp he
  unfold Profile.steps at hi
  cases g : e.gather <;>
    simp only [Edge.index,Edge.width,Edge.rail,g,Bool.false_eq_true,decide_eq_true_eq,↓reduceIte] <;>
    split <;> omega

theorem width_pos (he : e ∈ edges p) : 1 < e.width p :=
  Nat.lt_of_le_of_lt (index_bounds he).1 (index_bounds he).2

theorem coord_bounds (h : p.fits = true) (hr : r < p.ranks) :
    r / p.localRanks < p.servers ∧ r % p.localRanks < p.localRanks :=
  ⟨Nat.div_lt_of_lt_mul hr,Nat.mod_lt _ ((fits_iff p).mp h).1⟩

theorem coord_lt (h : p.fits = true) (he : e ∈ edges p) :
    e.coord p < e.width p := by
  obtain ⟨s,l⟩ := coord_bounds h (mem_edges.mp he).1
  unfold Edge.coord Edge.width
  split <;> assumption

theorem flatten_lt {m n : Nat} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right n hi

theorem atCoord_lt (h : p.fits = true) (he : e ∈ edges p) (hi : i < e.width p) :
    e.atCoord p i < p.ranks := by
  obtain ⟨s,l⟩ := coord_bounds h (mem_edges.mp he).1
  rw [Profile.ranks,Nat.mul_comm]
  cases rail : e.rail p <;> simp [Edge.atCoord, Edge.width, rail] at hi ⊢
  · exact flatten_lt s hi
  · exact flatten_lt hi l

theorem atCoord_self (e : Edge) (p : Profile) : e.atCoord p (e.coord p) = e.rank := by
  unfold Edge.atCoord Edge.coord
  split <;> exact Nat.div_add_mod' _ _

/-- Changing just one coordinate preserves the ring and its rank decoder. -/
theorem atCoord_inverse (h : p.fits = true) (hi : i < e.width p) :
    let other := { e with rank := e.atCoord p i }
    other.coord p = i ∧ ∀ j, other.atCoord p j = e.atCoord p j := by
  have pos := ((fits_iff p).mp h).1
  have low := Nat.mod_lt e.rank pos
  have same (n : Nat) : ({ e with rank := n }).rail p = e.rail p := rfl
  have div (a b : Nat) (lt : b < p.localRanks) :
      (a * p.localRanks + b) / p.localRanks = a := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]
  cases rail : e.rail p <;> simp [Edge.width,rail] at hi
  · simp [Edge.coord,Edge.atCoord,same,rail,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,
      div _ _ hi]
  · simp [Edge.coord,Edge.atCoord,same,rail,Nat.mul_add_mod_self_right,div _ _ low]

theorem target_lt (h : p.fits = true) (he : e ∈ edges p) : e.target p < p.ranks :=
  atCoord_lt h he (Nat.mod_lt _ (Nat.lt_trans (by decide) (width_pos he)))

theorem incoming_mem (h : p.fits = true) (he : e ∈ edges p) : e.incoming p ∈ edges p :=
  mem_edges.mpr ⟨atCoord_lt h he (Nat.mod_lt _ (Nat.lt_trans (by decide) (width_pos he))),
    (mem_edges.mp he).2⟩

theorem incoming_coord (h : p.fits = true) (he : e ∈ edges p) :
    (e.incoming p).coord p = (e.coord p + e.width p - 1) % e.width p :=
  (atCoord_inverse h (Nat.mod_lt _ (Nat.lt_trans (by decide) (width_pos he)))).1

theorem incoming_target (h : p.fits = true) (he : e ∈ edges p) :
    (e.incoming p).target p = e.rank := by
  have w := width_pos he
  have co := coord_lt h he
  have hi : (e.coord p + e.width p - 1) % e.width p < e.width p :=
    Nat.mod_lt _ (by omega)
  rw [Edge.target,incoming_coord h he,show (e.incoming p).width p = e.width p from rfl,
    Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
    Nat.mod_eq_of_lt co, Edge.incoming,(atCoord_inverse h hi).2,atCoord_self]

theorem next_ne {m : Nat} (hw : 1 < m) (hr : r < m) : (r+1) % m ≠ r := by
  by_cases lt : r+1 < m
  · rw [Nat.mod_eq_of_lt lt]; omega
  rw [show r+1=m by omega,Nat.mod_self]; omega

theorem target_ne (h : p.fits = true) (he : e ∈ edges p) : e.target p ≠ e.rank := by
  have hi := Nat.mod_lt (e.coord p + 1) (Nat.lt_trans (by decide : 0 < 1) (width_pos he))
  have eq := (atCoord_inverse h hi).1
  change ({ e with rank := e.target p }).coord p = _ at eq
  intro ne
  rw [ne] at eq
  exact next_ne (width_pos he) (coord_lt h he) eq.symm

theorem incoming_ne (h : p.fits = true) (he : e ∈ edges p) :
    (e.incoming p).rank ≠ e.rank := by
  rw [← incoming_target h he]
  exact Ne.symm (target_ne h (incoming_mem h he))

theorem incoming_bytes (p : Profile) (e : Edge) : ((e.incoming p).chunk p).2 = (e.chunk p).2 := by
  simp only [Edge.chunk,show (e.incoming p).rail p = e.rail p from rfl]
  split <;> rfl

theorem owner_lt (he : e ∈ edges p) : e.owner p < e.width p :=
  Nat.mod_lt _ (Nat.lt_trans (by decide) (width_pos he))

theorem chunk_bounds (h : p.fits = true) (he : e ∈ edges p) :
    0 < (e.chunk p).2 ∧ (e.chunk p).1 + (e.chunk p).2 ≤ p.total := by
  have own := owner_lt he
  cases rail : e.rail p <;> simp only [Edge.chunk, Edge.width,rail,
    Bool.false_eq_true,↓reduceIte,← Nat.succ_mul] at own ⊢
  · exact ⟨(slice_bytes h).1, Nat.le_trans (Nat.mul_le_mul_right _ own) (Nat.le_of_eq (slice_bytes h).2)⟩
  · have small := flatten_lt (coord_bounds h (mem_edges.mp he).1).2 own
    exact ⟨(block_bytes h).1, Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_of_eq (block_bytes h).2)⟩

/-- The transfer is inside its lane's slice, including the last byte. -/
theorem rail_inside (h : p.fits = true) (he : e ∈ edges p) (rail : e.rail p = true) :
    let start := e.rank % p.localRanks * (p.total / p.localRanks)
    start ≤ (e.chunk p).1 ∧ (e.chunk p).1 + (e.chunk p).2 ≤ start + p.total / p.localRanks := by
  have small := owner_lt he
  rw [Edge.width,rail] at small
  simp only [Edge.chunk,rail,↓reduceIte,slice_width h,Nat.add_mul,Nat.mul_assoc]
  exact ⟨Nat.le_add_right _ _, by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ small) _⟩

/-! ## Wire order -/

theorem edges_length (p : Profile) : (edges p).length = p.count := by
  simp only [edges,Profile.count,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat,Nat.mul_assoc]
  rfl

def Earlier (e f : Edge) : Prop :=
  (e.gather = false ∧ f.gather = true) ∨ e.gather = f.gather ∧
    (e.rank < f.rank ∨ e.rank = f.rank ∧ e.step < f.step)

theorem edges_sorted (p : Profile) : (edges p).Pairwise Earlier := by
  have phases : [false,true].Pairwise fun x y => x = false ∧ y = true := by simp
  apply List.pairwise_flatMap.mpr
  constructor
  · intro g _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r _
      exact List.pairwise_lt_range.map _ fun _ _ lt => .inr ⟨rfl,.inr ⟨rfl,Nat.succ_lt_succ lt⟩⟩
    · apply List.pairwise_lt_range.imp
      intro i j lt x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact .inr ⟨rfl,.inl lt⟩
  · apply phases.imp
    intro g h ph x hx y hy
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact .inl ph

theorem edges_nodup (p : Profile) : (edges p).Nodup := by
  apply (edges_sorted p).imp
  rintro x y before rfl
  simp [Earlier] at before

private def row (p : Profile) (g : Bool) (r : Nat) :=
  (List.range p.steps).map fun j => Edge.mk g r (j+1)

private theorem row_index (he : e ∈ edges p) :
    ((List.range p.ranks).flatMap (row p e.gather)).idxOf e = e.rank * p.steps + (e.step-1) := by
  obtain ⟨hr,lo,hi⟩ := mem_edges.mp he
  have len (n) : ((List.range n).flatMap (row p e.gather)).length = n * p.steps := by
    simp only [row,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,List.length_range]
  have eq : (row p e.gather e.rank).idxOf e = e.step-1 := by
    have nd : (row p e.gather e.rank).Nodup :=
      List.pairwise_lt_range.map _ fun _ _ lt h => Nat.ne_of_lt (Nat.succ_lt_succ lt)
        (Edge.mk.inj h).2.2
    have inside : e.step-1 < (row p e.gather e.rank).length := by simp [row]; omega
    have x := nd.idxOf_getElem _ inside
    simpa [row, Nat.sub_add_cancel lo] using x
  suffices ∀ n, e.rank < n →
      ((List.range n).flatMap (row p e.gather)).idxOf e = e.rank * p.steps + (e.step-1)
      from this _ hr
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro lt
    rw [List.range_succ,List.flatMap_append,List.idxOf_append,List.flatMap_singleton]
    by_cases inRange : e.rank < n
    · have mem : e ∈ (List.range n).flatMap (row p e.gather) :=
        List.mem_flatMap.mpr ⟨_,List.mem_range.mpr inRange,
          List.mem_map.mpr ⟨e.step-1, List.mem_range.mpr (by omega),
            by simp [Nat.sub_add_cancel lo]⟩⟩
      rw [ite_eq_left mem,ih inRange]
    · have absent : e ∉ (List.range n).flatMap (row p e.gather) := by
        intro mem
        obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp mem
        obtain ⟨_,_,hz⟩ := List.mem_map.mp hy
        exact inRange ((congrArg Edge.rank hz) ▸ List.mem_range.mp hx)
      rw [ite_eq_right absent,len,show n = e.rank by omega,eq,Nat.add_comm]

/-- Offset in the declared vector. The gather's first row starts immediately
after all rank rows of scatter, independent of which axis is first active. -/
theorem edge_index (he : e ∈ edges p) :
    (edges p).idxOf e =
      ((if e.gather then p.ranks else 0) + e.rank) * p.steps + (e.step-1) := by
  let phase := fun g => (List.range p.ranks).flatMap (row p g)
  have split : edges p = phase false ++ phase true := by simp [edges,phase]; rfl
  have first : e ∈ phase false ↔ e.gather = false := by
    obtain ⟨hr,lo,hi⟩ := mem_edges.mp he
    constructor
    · intro mem
      obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp mem
      obtain ⟨_,_,hz⟩ := List.mem_map.mp hy
      exact (congrArg Edge.gather hz).symm
    · intro g
      exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hr,
        List.mem_map.mpr ⟨e.step-1,List.mem_range.mpr (by omega),
          by simp [← g,Nat.sub_add_cancel lo]⟩⟩
  have ix := row_index he
  change (phase e.gather).idxOf e = _ at ix
  rw [split,List.idxOf_append]
  simp only [first]
  cases g : e.gather <;> rw [g] at ix
  · simp [ix]
  · have len : (phase false).length = p.ranks * p.steps := by
      simp only [phase,row,List.length_flatMap,List.length_map,List.map_const',
        List.sum_replicate_nat,List.length_range]
    simp [ix,len,Nat.add_mul]; omega

end HierarchySpec
