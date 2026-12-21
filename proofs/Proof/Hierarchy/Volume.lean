import Proof.Hierarchy.Laws

/-! Count the two dimensions together. A rank needs precisely two signals
from the previous round, even at a change of dimension. This is an order
on dependencies, independent of rank-major declaration order. -/

namespace HierarchySpec

variable {p : Profile} {e f a b : Edge} {r : Nat}

def Edge.round (e : Edge) (p : Profile) :=
  (if e.gather then p.steps else 0) + e.step

def rounds (p : Profile) := 2 * p.steps

theorem round_bounds (he : e ∈ edges p) :
    1 ≤ e.round p ∧ e.round p ≤ rounds p := by
  obtain ⟨_,lo,hi⟩ := mem_edges.mp he
  unfold Edge.round rounds
  split <;> omega

theorem round_injective (he : e ∈ edges p) (hf : f ∈ edges p)
    (rank : e.rank = f.rank) (same : e.round p = f.round p) : e = f := by
  obtain ⟨_,el,eu⟩ := mem_edges.mp he
  obtain ⟨_,fl,fu⟩ := mem_edges.mp hf
  suffices e.gather = f.gather ∧ e.step = f.step by
    cases e; cases f; simp_all
  cases x : e.gather <;> cases y : f.gather <;> simp [Edge.round,x,y] at same ⊢ <;> omega

theorem previous_none (he : e ∈ edges p) :
    e.previous p = none ↔ e.round p = 1 := by
  obtain ⟨_,lo,hi⟩ := mem_edges.mp he
  unfold Edge.previous Edge.round
  split <;> split <;> simp <;> omega

theorem previous_mem (he : e ∈ edges p) (prev : e.previous p = some a) :
    a ∈ edges p ∧ a.rank = e.rank ∧ a.round p + 1 = e.round p := by
  obtain ⟨hr,lo,hi⟩ := mem_edges.mp he
  unfold Edge.previous at prev
  split at prev
  · cases prev
    simp [mem_edges,Edge.round,hr]
    omega
  · split at prev
    · rename_i which
      cases prev
      simp [mem_edges,Edge.round,which,hr]
      omega
    · contradiction

theorem waits_none (he : e ∈ edges p) : e.waits p = none ↔ e.round p = 1 := by
  rw [Edge.waits,Option.map_eq_none_iff,previous_none he]

/-- The previous receiver's coordinate has a unique sender. -/
theorem incoming_from_target (h : p.fits = true) (he : e ∈ edges p) :
    ({e with rank := e.target p}).incoming p = e := by
  have w := width_pos he
  have co := coord_lt h he
  have hi : (e.coord p + 1) % e.width p < e.width p := Nat.mod_lt _ (by omega)
  let rx := {e with rank := e.target p}
  have eq : rx.coord p = (e.coord p + 1) % e.width p := (atCoord_inverse h hi).1
  have base : ∀ i, rx.atCoord p i = e.atCoord p i := (atCoord_inverse h hi).2
  change rx.incoming p = e
  rw [Edge.incoming,base,eq,show rx.width p = e.width p from rfl,
    Nat.add_sub_assoc (by omega : 1 ≤ e.width p),Nat.mod_add_mod,
    show e.coord p + 1 + (e.width p - 1) = e.coord p + e.width p by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt co,atCoord_self]

theorem waits_decrease (h : p.fits = true) (he : e ∈ edges p)
    (hw : e.waits p = some (a,b)) :
    a ∈ edges p ∧ b ∈ edges p ∧ a.rank = e.rank ∧ b.target p = e.rank ∧
      a.round p + 1 = e.round p ∧ b.round p + 1 = e.round p := by
  obtain ⟨prev, hp, same⟩ := Option.map_eq_some_iff.mp hw
  cases same
  obtain ⟨ha,rank,step⟩ := previous_mem he hp
  exact ⟨ha,incoming_mem h ha,rank,(incoming_target h ha).trans rank,step,step⟩

theorem waits_iff (h : p.fits = true) (he : e ∈ edges p) :
    e.waits p = some (a,b) ↔
      a ∈ edges p ∧ b ∈ edges p ∧ a.rank = e.rank ∧ b.target p = e.rank ∧
      a.round p + 1 = e.round p ∧ b.round p + 1 = e.round p := by
  refine ⟨waits_decrease h he, ?_⟩
  rintro ⟨ha,hb,ar,br,ax,bx⟩
  have pos := (round_bounds ha).1
  cases hp : e.previous p with
  | none => have := (previous_none he).mp hp; omega
  | some prev =>
    obtain ⟨mem,rank,step⟩ := previous_mem he hp
    have ack : prev = a := round_injective mem ha (rank.trans ar.symm) (by omega)
    have target : {b with rank := b.target p} ∈ edges p :=
      mem_edges.mpr ⟨target_lt h hb,(mem_edges.mp hb).2⟩
    have src : prev = {b with rank := b.target p} :=
      round_injective mem target (rank.trans br.symm)
        (show prev.round p = b.round p by omega)
    rw [Edge.waits,hp,Option.map_some,src,incoming_from_target h hb,← src,ack]

inductive Before (p : Profile) : Edge → Edge → Prop
  | wait {e a b f : Edge} : e ∈ edges p → e.waits p = some (a,b) → (f = a ∨ f = b) → Before p f e
  | trans {e f g : Edge} : Before p e f → Before p f g → Before p e g

theorem before_lt (h : p.fits = true) (hb : Before p f e) : f.round p < e.round p := by
  induction hb with
  | wait he hw side =>
    obtain ⟨_,_,_,_,l,r⟩ := waits_decrease h he hw
    rcases side with rfl | rfl <;> omega
  | trans _ _ earlier later => exact Nat.lt_trans earlier later

theorem waits_acyclic (h : p.fits = true) (e : Edge) : ¬ Before p e e :=
  fun cycle => Nat.lt_irrefl _ (before_lt h cycle)

theorem join_eq (h : p.fits = true) (he : e ∈ edges p) (entry : Nat) :
    e.join p entry = if e.round p = 1 ∧ 2^64 ≤ entry then none
      else some (((e.waits p).map fun x => (x.2.chunk p).2).getD entry) := by
  unfold Edge.join
  cases hw : e.waits p with
  | none =>
    have first := (waits_none he).mp hw
    by_cases lt : entry < 2^64 <;> simp [first,lt,Nat.not_le]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have nonfirst : e.round p ≠ 1 := fun first => by
      rw [(waits_none he).mpr first] at hw; contradiction
    have bound := (chunk_bounds h (waits_decrease h he hw).2.1).2
    have total := ((fits_iff p).mp h).2.2.2.2.1
    have small : (b.chunk p).2 < 2^64 := by omega
    simp [small,nonfirst]

theorem no_sends (zero : p.steps = 0) (r : Nat) : edges p = [] ∧ last p r = none := by
  simp [zero,last,List.eq_nil_iff_length_eq_zero,edges_length,Profile.count]

theorem last_pair (h : p.fits = true) (hr : r < p.ranks) (positive : 0 < p.steps) :
    ∃ a b, last p r = some (a,b) ∧ a ∈ edges p ∧ b ∈ edges p ∧
      a.rank = r ∧ b.target p = r ∧ a.round p = rounds p ∧ b.round p = rounds p := by
  let e : Edge := ⟨true,r,p.steps⟩
  have mem : e ∈ edges p := mem_edges.mpr ⟨hr,positive,Nat.le_refl _⟩
  have final : e.round p = rounds p := by simp [e,Edge.round,rounds,Nat.two_mul]
  exact ⟨e,e.incoming p,by rw [last,ite_eq_right (Nat.ne_of_gt positive)],
    mem,incoming_mem h mem,rfl,incoming_target h mem,final,final⟩

/-! ## Split each rank row into its two active pieces -/

def axisSize (p : Profile) (rail : Bool) := if rail then p.servers else p.localRanks

def segment (p : Profile) (gather rail : Bool) (r j : Nat) : Edge :=
  let skip := if gather == rail then 0 else axisSize p gather - 1
  ⟨gather,r,skip+j⟩

def segmentEdges (p : Profile) (gather rail : Bool) (r : Nat) :=
  (List.range (axisSize p rail - 1)).map fun j => segment p gather rail r (j+1)

theorem segment_eq (he : e ∈ edges p) :
    segment p e.gather (e.rail p) e.rank (e.index p) = e := by
  obtain ⟨_,lo,_⟩ := mem_edges.mp he
  cases e with
  | mk g r j =>
    cases g <;> simp [segment,axisSize,Edge.rail,Edge.index] at lo ⊢ <;>
      split <;> (try split) <;> omega

theorem segment_axis {g a : Bool} {j : Nat} (lo : 1 ≤ j) (hi : j < axisSize p a) :
    (segment p g a r j).rail p = a ∧ (segment p g a r j).index p = j := by
  cases g <;> cases a <;>
    simp [segment,axisSize,Edge.rail,Edge.index] at hi ⊢ <;> omega

theorem segment_mem {g a : Bool} {j : Nat} (hr : r < p.ranks) (lo : 1 ≤ j)
    (hi : j < axisSize p a) : segment p g a r j ∈ edges p := by
  cases g <;> cases a <;>
    simp [mem_edges,segment,axisSize,Profile.steps,hr] at hi ⊢ <;> omega

theorem rank_split (p : Profile) (g : Bool) (r : Nat) :
    ((List.range p.steps).map fun j => Edge.mk g r (j+1)) =
      segmentEdges p g g r ++ segmentEdges p g (!g) r := by
  have size : p.steps = (axisSize p g - 1) + (axisSize p (!g) - 1) := by
    cases g <;> simp [Profile.steps,axisSize,Nat.add_comm]
  rw [size,List.range_add,List.map_append,List.map_map]
  cases g <;> simp [segmentEdges,segment,Function.comp_def,Nat.add_assoc]

private theorem filter_segment (p : Profile) (g a b : Bool) (r : Nat) :
    (segmentEdges p g a r).filter (fun e => e.rail p == b) =
      if a = b then segmentEdges p g a r else [] := by
  have eq (e) (he : e ∈ segmentEdges p g a r) : e.rail p = a := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have lt := List.mem_range.mp hj
    exact (segment_axis (Nat.succ_pos j) (show j+1 < axisSize p a by omega)).1
  split
  · apply List.filter_eq_self.mpr
    intro e he
    simp [eq e he]; assumption
  · apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [eq e he]; assumption

theorem axis_edges (p : Profile) (g a : Bool) (r : Nat) :
    (((List.range p.steps).map fun j => Edge.mk g r (j+1)).filter
      fun e => e.rail p == a) = segmentEdges p g a r := by
  rw [rank_split,List.filter_append,filter_segment,filter_segment]
  cases g <;> cases a <;> simp

theorem axis_count (p : Profile) (a : Bool) :
    ((edges p).filter fun e => e.rail p == a).length =
      2 * p.ranks * (axisSize p a - 1) := by
  simp only [edges,List.filter_flatMap,axis_edges,segmentEdges,List.length_flatMap,
    List.length_map,List.length_range,List.map_const',List.sum_replicate_nat,Nat.mul_assoc]
  rfl

def traffic (p : Profile) (a : Bool) :=
  (((edges p).filter fun e => e.rail p == a).map fun e => (e.chunk p).2).sum

theorem axis_bytes (p : Profile) (a : Bool) :
    traffic p a = 2 * p.ranks * (axisSize p a - 1) *
      (if a then p.total / p.ranks else p.total / p.localRanks) := by
  let xs := (edges p).filter fun e => e.rail p == a
  let bytes := if a then p.total / p.ranks else p.total / p.localRanks
  have same : xs.map (fun e => (e.chunk p).2) = xs.map (fun _ => bytes) := by
    apply List.map_congr_left
    intro e he
    have rail := beq_iff_eq.mp (List.mem_filter.mp he).2
    cases a <;> simp [Edge.chunk,rail,bytes]
  unfold traffic
  rw [same,List.map_const',List.sum_replicate_nat]
  exact congrArg (· * bytes) (axis_count p a)

theorem axis_empty (p : Profile) (a : Bool) (singleton : axisSize p a = 1) :
    ((edges p).filter fun e => e.rail p == a) = [] := by
  rw [List.eq_nil_iff_length_eq_zero,axis_count,singleton]; simp

/-- One complete rail AllReduce per local coordinate. Counting both
phases across all rails cancels the factor g in each slice's size. -/
theorem traffic_rail (h : p.fits = true) :
    traffic p true = 2 * (p.servers - 1) * p.total := by
  rw [axis_bytes,axisSize,ite_eq_left rfl,ite_eq_left rfl, Nat.mul_assoc 2 p.ranks,
    Nat.mul_comm p.ranks,← Nat.mul_assoc 2 _ p.ranks,Nat.mul_assoc _ p.ranks,(block_bytes h).2]

theorem traffic_local (h : p.fits = true) :
    traffic p false = 2 * p.servers * (p.localRanks - 1) * p.total := by
  simp only [axis_bytes,axisSize,Bool.false_eq_true,↓reduceIte,Profile.ranks]
  rw [Nat.mul_comm p.localRanks,← Nat.mul_assoc 2 p.servers,
    Nat.mul_assoc _ p.localRanks,Nat.mul_comm p.localRanks (p.localRanks - 1),
    ← Nat.mul_assoc _ _ p.localRanks,Nat.mul_assoc _ p.localRanks,(slice_bytes h).2]

theorem schedule_cost (h : p.fits = true) :
    (edges p).length = 2 * p.ranks * (p.localRanks - 1 + (p.servers - 1)) ∧
      traffic p false = 2 * p.servers * (p.localRanks - 1) * p.total ∧
      traffic p true = 2 * (p.servers - 1) * p.total :=
  ⟨edges_length p,traffic_local h,traffic_rail h⟩

end HierarchySpec
